import LeanGen.LLVM.Bindings
import LeanGen.LLVM.ControlFlow

/-! Calling convention shared by top-level exports and calls from a running kernel. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Scalar)
open CdeTop (Param)

/-- A read-only scalar slice may start inside any caller allocation. Two arguments can
refer to the same storage. Every cell is related by its decoded value. -/
def BufferView (w : SizeWidth) (mem : Eval.Memory) (k : Scalar) (xs : Array k.denote)
    (raw : Eval.Value) : Prop :=
  ∃ (a : CellAddress) (b : Eval.Allocation), raw = a.pointer w (.scalar k) ∧
    mem[a.allocation]? = some b ∧ b.element = .scalar k ∧ a.index + xs.size ≤ b.cells.size ∧
    b.element.allocationFits w b.cells.size = true ∧
    ∀ (i : Nat) (hi : i < xs.size), ∃ v, b.cells[a.index+i]? = some (some v) ∧ v.decodeScalar k = some xs[i]

theorem bufferView_iff_captured {env : Dim.Env} {w : SizeWidth} {m : Eval.Memory} {slots : Nat → Nat}
    {n : Dim} {k : Scalar} {xs : Vector k.denote (n.eval env)} {raw : Eval.Value} :
    BufferView w m k xs.toArray raw ↔ Captured env w m slots (.array n (.scalar k)) xs raw := by
  constructor
  · rintro ⟨a,b,ptr,found,elem,capacity,fit,cells⟩
    refine ⟨a, ptr, ⟨b, found, elem, ?_, fit⟩, b, found, ?_⟩
    · simpa [cellCount] using capacity
    · intro i
      simpa [Stored, LeafRep, cellCount] using cells i.val (by simp)
  · rintro ⟨a,ptr,⟨b,found,elem,capacity,fit⟩,other,found',cells⟩
    rw [found] at found'
    cases found'
    refine ⟨a,b,ptr,found,elem,by simpa [cellCount] using capacity,fit,?_⟩
    intro i hi
    simpa [Stored, LeafRep, cellCount] using cells ⟨i, by simpa using hi⟩

/-- Paired source values and actual ABI operands, in declaration order. -/
inductive Actuals (w : SizeWidth) (m : Eval.Memory) : List Param → Type where
  | nil : Actuals w m []
  | base {ps : List Param} {k : Scalar} (x : k.denote) (raw : Eval.Value)
      (value : raw.decodeScalar k = some x) (rest : Actuals w m ps) : Actuals w m (.base k :: ps)
  | array {ps : List Param} {k : Scalar} (xs : Array k.denote) (raw : Eval.Value)
      (value : BufferView w m k xs raw) (rest : Actuals w m ps) : Actuals w m (.array k :: ps)

variable {w : SizeWidth} {m : Eval.Memory} {r : Scalar} {ps : List Param}

def Actuals.raw : {qs : List Param} → Actuals w m qs → Array Eval.Value → Array Eval.Value
  | _, .nil, acc => acc
  | _, .base _ v _ rest, acc => rest.raw (acc.push v)
  | _, .array xs v _ rest, acc => rest.raw ((acc.push (.word xs.size)).push v)

def Actuals.apply : {qs : List Param} → Actuals w m qs → Semantics.Proc r qs → Except Semantics.Fault r.denote
  | _, .nil, f => f
  | _, .base x _ _ rest, f => rest.apply (f x)
  | _, .array xs _ _ rest, f => rest.apply (f xs)

def Actuals.inputs : {qs : List Param} → Actuals w m qs → CdeTop.ProcArgs qs
  | _, .nil => ()
  | _, .base x _ _ rest => CdeTop.ProcArgs.cons _ _ x rest.inputs
  | _, .array xs _ _ rest => CdeTop.ProcArgs.cons _ _ xs rest.inputs

theorem Actuals.apply_eq (xs : Actuals w m ps) (f : Semantics.Proc r ps) :
    xs.apply f = Semantics.applyBody ps f xs.inputs := by
  induction xs with
  | nil => rfl
  | base x _ _ rest ih | array x _ _ rest ih =>
    rw [Semantics.applyBody_cons, Actuals.inputs, CdeTop.ProcArgs.uncons_cons]
    exact ih (f x)

def Actuals.sizes : {qs : List Param} → Actuals w m qs → Array Nat → Array Nat
  | _, .nil, acc => acc
  | _, .base _ _ _ rest, acc => rest.sizes acc
  | _, .array xs _ _ rest, acc => rest.sizes (acc.push xs.size)

theorem Actuals.sizes_eq (xs : Actuals w m ps) (acc : Array Nat) :
    xs.sizes acc = CdeTop.ProcArgs.sizes ps xs.inputs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | base x _ _ rest ih | array x _ _ rest ih =>
    rw [CdeTop.ProcArgs.sizes, CdeTop.ProcArgs.foldl_cons, Actuals.inputs, CdeTop.ProcArgs.uncons_cons]
    exact ih _

theorem BufferView.length_fits {k : Scalar} {xs : Array k.denote} {raw : Eval.Value}
    (h : BufferView w m k xs raw) : xs.size < 2 ^ w.bits := by
  obtain ⟨a,b,_,_,_,cap,fit,_⟩ := h
  simp only [NativeType.allocationFits, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at fit
  have room := Nat.le_mul_of_pos_right b.cells.size (Nat.pos_of_ne_zero fit.1)
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w.bits 1)
  omega

theorem BufferView.pointer {k : Scalar} {xs : Array k.denote} {raw : Eval.Value}
    (h : BufferView w m k xs raw) : Eval.fits w .ptr raw = true := by
  obtain ⟨_,_,rfl, _⟩ := h
  rfl

/-- Marshalling public Lean inputs gives represented arguments in their actual ABI positions. -/
theorem actuals_of_inputs (ps : List Param) (xs : CdeTop.ProcArgs ps) (initial : Invocation)
    (fit : (Invocation.ofInputs ps xs initial).Fits w) :
    ∃ a : Actuals w (Invocation.ofInputs ps xs initial).memory ps,
      a.raw initial.args = (Invocation.ofInputs ps xs initial).args ∧ a.inputs = xs := by
  induction ps generalizing initial with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons p ps ih =>
    let pair := CdeTop.ProcArgs.uncons p ps xs
    let now := initial.push p pair.1
    have eq : Invocation.ofInputs (p :: ps) xs initial = Invocation.ofInputs ps pair.2 now := CdeTop.ProcArgs.foldl_cons ..
    rw [eq] at fit ⊢
    obtain ⟨rest,raw,values⟩ := ih pair.2 now fit
    have rebuild := CdeTop.ProcArgs.cons_uncons p ps xs
    cases p with
    | base k =>
      refine ⟨.base pair.1 (.word (k.toBits pair.1)) (Eval.Value.decodeScalar_toBits ..) rest,raw,?_⟩
      simpa only [Actuals.inputs, values] using rebuild
    | array k =>
      let data := pair.1
      let block := Eval.Allocation.input (.scalar k) (data.map fun x => .word (k.toBits x))
      have here : now.memory[initial.memory.size]? = some block := by simp [now, Invocation.push, block, data]
      have stored := Invocation.keeps_allocation ps pair.2 now here
      obtain ⟨idx,atIndex⟩ := Array.getElem?_eq_some_iff.mp stored
      have size := Array.all_eq_true.mp fit _ idx
      rw [atIndex] at size
      have view : BufferView w (Invocation.ofInputs ps pair.2 now).memory k data (.ptr initial.memory.size 0) := by
        refine ⟨⟨initial.memory.size,0⟩,block,by simp [CellAddress.pointer],stored,rfl,
          by simp [block,Eval.Allocation.input],size,?_⟩
        intro i hi
        exact ⟨.word (k.toBits data[i]),by simp [block, Eval.Allocation.input, Array.getElem?_eq_getElem hi],
          Eval.Value.decodeScalar_toBits ..⟩
      refine ⟨.array data _ view rest,raw,?_⟩
      simpa only [Actuals.inputs, values, data] using rebuild

/-- Immediately before a return, the result operand denotes the source value and
unwinding the current frame restores the entire incoming heap. -/
def AtReturn (r : Scalar) (caller : Eval.Memory) (x : r.denote) (out : Configuration) : Prop :=
  ∃ arg raw, out.frame.body = .ret arg ∧ Eval.lookup out.frame.regs arg = .ok raw ∧
    raw.decodeScalar r = some x ∧ out.memory.shrink out.frame.base = caller

/-- The same declaration simulates a source invocation with any pending caller stack. -/
structure ProcedureExecution (w : SizeWidth) (ir : Program) (fn : Function) (args : Array Eval.Value)
    (mem : Eval.Memory) (r : Scalar) (source : Except Semantics.Fault r.denote) : Prop where
  valid : (fn.signature.args.zip args).all (fun (t, v) => Eval.fits w t v) = true
  body : ∃ frame, Eval.enter fn args mem.size = .ok frame ∧
    ∀ stack, RunsTo w ir stack ⟨frame,mem⟩ source (AtReturn r mem)

/-- A procedure reference names a declaration in this module and implements its direct
Lean meaning on all represented inputs, including slices of live local arrays. -/
structure Callee (w : SizeWidth) (ir : Program) (ps : List Param) (r : Scalar)
    (source : Semantics.Function ps r) (fn : Function) : Prop where
  named (owner : Lean.Name) : primIndex? owner fn.decl.name = none
  found : ir.find? (·.decl.name == fn.decl.name) = some fn
  invoke (mem : Eval.Memory) (xs : Actuals w mem ps) :
    ProcedureExecution w ir fn (xs.raw #[]) mem r (xs.apply (Semantics.enter ps source))

theorem ProcedureExecution.agrees {ir : Program} {fn : Function} {input : Invocation}
    {name : Lean.Name} {source : Except Semantics.Fault r.denote}
    (exec : ProcedureExecution w ir fn input.args input.memory r source)
    (found : ir.find? (·.decl.name == name) = some fn) : Agrees r source ir name input w := by
  obtain ⟨frame,entered,allStacks⟩ := exec.body
  have ran := allStacks []
  have start := Eval.execute_of_enter (w := w) found exec.valid entered
  cases source with
  | ok x =>
    obtain ⟨cost,out,_,steps,arg,raw,pc,read,decode,heap⟩ := ran
    have finish := Eval.run_return (w := w) (p := ir) (f := out.frame) out.memory 0 read
    rw [heap] at finish
    rw [show {out.frame with body := .ret arg} = out.frame from by rw [← pc]] at finish
    exact ⟨1+cost,raw,(start _).trans ((steps 1).trans finish),decode⟩
  | error fault => cases fault with
    | outOfBounds => obtain ⟨fuel,abort⟩ := ran; exact ⟨fuel,(start _).trans abort⟩
    | diverged => exact fun fuel => (start _).trans (ran fuel)
    | timeout | invalidProcedure => exact ran

end LeanGen.LLVM.Preservation
