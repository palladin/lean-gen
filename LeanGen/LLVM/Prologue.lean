import LeanGen.LLVM.Eval

/-! The hoisted allocation instructions and their effect at entry to an IR function. -/

set_option autoImplicit false

namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId FnBody)

/-- A lexical allocation recorded while the native builder visits the body. The pointer
register is initialized at function entry even when its binder occurs in a branch or loop. -/
structure StackSlot where
  var : VarId
  operator : Nat
  element : NativeType
  count : Nat

def StackSlot.instruction (slot : StackSlot) (owner : Lean.Name) : FnBody → FnBody :=
  .vdecl slot.var .object (.fap (primName owner slot.operator) #[])

/-- The order of the allocation instructions accumulated by the actual IR builder. -/
def allocationCode (owner : Lean.Name) (slots : List StackSlot) (body : FnBody) : FnBody :=
  slots.foldr (fun slot k => slot.instruction owner k) body

/-- The ordinary allocation operation appends one entry instruction and reserves exactly
one register and one primitive-table entry. It leaves the in-body continuation unchanged. -/
theorem build_stack_slot (s : BuildState) (element : NativeType) (count : Nat) :
    let slot : StackSlot := ⟨⟨s.nextVar⟩, s.primitives.size, element, count⟩
    (Build.primitive (.alloc element count) #[]).run s = .ok (slot.var,
      { s with nextVar := s.nextVar + 1, primitives := s.primitives.push (.alloc element count),
               allocations := s.allocations ∘ slot.instruction s.owner }) := by rfl'

theorem allocationCode_append (owner : Lean.Name) (before after : List StackSlot) (k : FnBody) :
    allocationCode owner (before ++ after) k = allocationCode owner before (allocationCode owner after k) :=
  List.foldr_append ..

/-- Newly reserved writable storage, before the lexical initializer runs. -/
def StackSlot.block (slot : StackSlot) : Eval.Allocation :=
  ⟨slot.element, Array.replicate slot.count none, true⟩

/-- Install the addresses of the reserved blocks at their assigned SSA registers. -/
def reservedRegisters (regs : Eval.Registers) (base : Nat) : List StackSlot → Eval.Registers
  | [] => regs
  | s :: ss => reservedRegisters (regs.set! s.var.idx (some (.ptr base 0))) (base + 1) ss

/-- Installing hoisted addresses preserves the size of the register file. -/
theorem reservedRegisters_size (slots : List StackSlot) (regs : Eval.Registers) (base : Nat) :
    (reservedRegisters regs base slots).size = regs.size := by
  induction slots generalizing regs base with
  | nil => rfl
  | cons s ss ih => simp [reservedRegisters, ih, Array.set!]

/-- Every register outside the allocation list keeps its original value. -/
theorem reservedRegisters_other (slots : List StackSlot) (regs : Eval.Registers) (base i : Nat)
    (other : ∀ s ∈ slots, i ≠ s.var.idx) : (reservedRegisters regs base slots)[i]? = regs[i]? := by
  induction slots generalizing regs base with
  | nil => rfl
  | cons s ss ih =>
    rw [reservedRegisters, ih _ _ (fun x hx => other x (List.mem_cons_of_mem _ hx))]
    simp [Array.set!, Ne.symm (other s (List.mem_cons_self ..))]

/-- The SSA variable for each slot points to the block allocated for that ordinal. -/
theorem reservedRegisters_slot (slots : List StackSlot) (regs : Eval.Registers) (base : Nat)
    (sorted : slots.Pairwise (fun a b => a.var.idx < b.var.idx))
    (room : ∀ slot ∈ slots, slot.var.idx < regs.size) (i : Nat) (hi : i < slots.length) :
    (reservedRegisters regs base slots)[slots[i].var.idx]? = some (some (.ptr (base+i) 0)) := by
  induction slots generalizing regs base i with
  | nil => simp at hi
  | cons s ss ih =>
    have ordered := List.pairwise_cons.mp sorted
    cases i with
    | zero =>
      change (reservedRegisters (regs.set! s.var.idx _) (base+1) ss)[s.var.idx]? = _
      rw [reservedRegisters_other ss _ _ _ (fun x hx => Nat.ne_of_lt (ordered.1 x hx))]
      simp [Array.set!, room s (List.mem_cons_self ..)]
    | succ i =>
      have hi' : i < ss.length := by simpa using hi
      have tail := ih (regs.set! s.var.idx (some (.ptr base 0))) (base+1) ordered.2
        (fun x hx => by simpa [Array.set!] using room x (List.mem_cons_of_mem _ hx)) i hi'
      simpa only [reservedRegisters, List.getElem_cons_succ, Nat.add_right_comm, Nat.add_assoc,
        Nat.add_comm 1 i] using tail

private theorem allocates (w : SizeWidth) (mem : Eval.Memory) (s : StackSlot)
    (fits : s.element.allocationFits w s.count = true) :
    (Eval.primitive w (.alloc s.element s.count) []).run mem = .ok (.ptr mem.size 0, mem.push s.block) := by
  simp [Eval.primitive, fits]
  rfl

/-- Execute all hoisted allocations. This determines the exact register file, the order
and initial contents of every new object, and the complete unmodified caller prefix. -/
theorem run_allocationCode (w : SizeWidth) (p : Program) (slots : List StackSlot)
    (frame : Eval.Frame) (stack : Eval.Stack) (mem : Eval.Memory) (k : FnBody) (fuel : Nat)
    (room : ∀ s ∈ slots, s.var.idx < frame.regs.size)
    (ops : ∀ s ∈ slots, frame.function.primitives[s.operator]? = some (.alloc s.element s.count))
    (sizes : ∀ s ∈ slots, s.element.allocationFits w s.count = true) :
    Eval.run w p (fuel + slots.length) { frame with body := allocationCode frame.function.decl.name slots k } stack mem =
      Eval.run w p fuel { frame with body := k, regs := reservedRegisters frame.regs mem.size slots } stack
        (mem ++ (slots.map StackSlot.block).toArray) := by
  induction slots generalizing frame mem with
  | nil => simp [allocationCode, reservedRegisters]
  | cons s ss ih =>
    have idOk := room s (List.mem_cons_self ..)
    have operation := ops s (List.mem_cons_self ..)
    have valid := sizes s (List.mem_cons_self ..)
    change Eval.run w p (fuel + ss.length + 1) _ stack mem = _
    apply Eq.trans (Eval.run_primitive (f := { frame with body := allocationCode frame.function.decl.name (s :: ss) k })
      (k := allocationCode frame.function.decl.name ss k) (i := s.operator) (v := .ptr mem.size 0) (mem' := mem.push s.block)
      (by rfl') operation (by rfl') (allocates w mem s valid) idOk)
    let next : Eval.Frame := { frame with regs := frame.regs.set s.var.idx (some (.ptr mem.size 0)) idOk }
    have remaining := ih next (mem.push s.block)
      (fun v hv => by simpa [next] using room v (List.mem_cons_of_mem _ hv))
      (fun v hv => ops v (List.mem_cons_of_mem _ hv)) (fun v hv => sizes v (List.mem_cons_of_mem _ hv))
    have heap : mem.push s.block ++ (ss.map StackSlot.block).toArray = mem ++ ((s :: ss).map StackSlot.block).toArray := by
      apply Array.toList_inj.mp
      simp
    rw [heap, Array.size_push] at remaining
    simpa only [next, reservedRegisters, Array.set!, Array.setIfInBounds, dite_eq_left idOk] using remaining
end LeanGen.LLVM.Preservation
