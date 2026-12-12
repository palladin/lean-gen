import LeanGenX64.Frame

/-! Procedure entry and return for any function built by the System V stack
builder. Its body runs at a fixed stack address with the argument words in
registers. The general proof in `Preservation.Regular` combines this layout
with the simulation of the body. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace LeanGen.X64.Frame
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Std.ExtHashMap

/-- All stack-based functions use this layout. -/
def procedure (name : String) (arity bytes : Nat) (body : Program) : Program :=
  .label name :: (lowerStep 0 (.enter arity) ++ (allocation bytes ++
    (body ++ (lowerStep 0 .leave ++ lowerStep 0 .ret))))

def frameBytes (s : Native.BuildState Step) : Nat := ((s.size + 15) / 16) * 16

/-- The body starts after the label and entry, and after the instruction
allocating local slots if it is needed. -/
def bodyIndex (s : Native.BuildState Step) (i : Nat) := (if frameBytes s = 0 then 2 else 3) + i

/-- Recover the generated instructions for an arbitrary body at any module
offset. The final load puts its result in the register read by the epilogue. -/
theorem function_layout {name : String} {ty : Native.NativeType} {act : Build Native.Slot} {f : Function}
    (built : Build.function name ty act = .ok f) :
    ∃ s, (do Build.load .arg0 (← act) : Build Unit).run {name} = .ok ((),s) ∧
      ∀ i, segment f.code i = procedure name s.params.size (frameBytes s)
        (segment s.code.toList (bodyIndex s i)) := by
  unfold Build.function at built
  obtain ⟨⟨_, s⟩, run, out⟩ := CdeTop.exists_of_bind_eq_ok built
  cases out
  refine ⟨s,run,?_⟩
  intro i
  change segment (([.label name, .enter s.params.size] ++
    (if frameBytes s == 0 then [] else [.offset .stack .stack (-Int.ofNat (frameBytes s))])) ++
    s.code.toList ++ [.leave, .ret]) i = _
  rw [segment_append, segment_append]
  by_cases zero : frameBytes s = 0
  · simp only [procedure, bodyIndex, allocation, zero, beq_self_eq_true, ite_true,
      List.append_nil, List.nil_append, List.append_assoc, List.length_cons, List.length_nil]
    simp only [segment, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
    rfl
  · have ne := beq_eq_false_iff_ne.mpr zero
    simp only [procedure, bodyIndex, allocation, ne, Bool.false_eq_true, zero, ite_false,
      List.append_assoc, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    simp only [segment, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
    rfl

/-- The standalone case has no earlier steps. -/
def standalone (name : String) (s : Native.BuildState Step) : Program :=
  procedure name s.params.size (frameBytes s) (segment s.code.toList (bodyIndex s 0))

/-- Reduce every successful compilation outside the single-register selector
to the generated body surrounded by the standard frame instructions. -/
theorem kernel_body {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {kernel : CdeTop.Kernel ps r} {p : Program}
    (compiled : X64Cde.kernelProgram name kernel = .ok p)
    (stack : leaf? ⟨name, ps, r, (kernel X64Cde.top).describe {}⟩ = none) :
    ∃ s, (do Build.load .arg0 (← (kernel generator.target).run) : Build Unit).run {name} = .ok ((),s) ∧
      p = standalone name s := by
  obtain ⟨_,f,rfl,selected | ⟨_,built⟩⟩ := X64Cde.kernelProgram_source compiled
  · rw [stack] at selected
    contradiction
  · obtain ⟨s,run,layout⟩ := function_layout built
    refine ⟨s,run,?_⟩
    simpa [lower, segment, standalone] using layout 0

/-- Start of the body after executing the generated label, pushes and allocation. -/
def bodyPC (k arity bytes : Nat) :=
  k + 1 + (lowerStep 0 (.enter arity)).length + (allocation bytes).length

def ready (n d : Nat) (t : MachineData) (x y : UInt64) (m : DataMem) : MachineData :=
  let u := incoming n t x y m
  {u with regs.rsp := u.regs.rsp - d.toUInt64}

theorem ready_sp (n d : Nat) (t : MachineData) (x y : UInt64) (m : DataMem) :
    (ready n d t x y m).regs.rsp.toBitVec = base t - .ofNat 64 d := by
  unfold ready incoming
  split
  · rfl
  · split <;> rfl

/-- Compose a proof for the instructions between entry and exit with the ABI.
The memory outside the frame can change from R to S, for example when the
body updates a caller-owned array. -/
theorem invoke {p : Program} [WellFormedLayout p] {k n d : Nat} {body tail : Program}
    {name : String} {x y : UInt64} {t : MachineData} {ra : Int64}
    {R S : DataMem → Prop} {result : UInt64 → Prop} {post : MachineState → Prop}
    (placed : p.drop k = procedure name n d body ++ tail)
    (fits : d + 40 ≤ 2^64) (call : SysV.Call (d+40) (Arguments n t x y R) ra t)
    (work : ∀ m : DataMem, (m =⋆ Reserve d (base t) ⋆ Saved t ra (Arguments n t x y R)) →
      p.drop (bodyPC k n d) = body ++ (lowerStep 0 .leave ++ lowerStep 0 .ret ++ tail) →
      (∀ u : MachineData, u.regs.rbp = t.regs.rsp - 8 → u.regs.rbx = t.regs.rbx →
        u.df = false → result u.regs.rdi →
        (u.dmem =⋆ Reserve d (base t) ⋆ Saved t ra (Arguments n t x y S)) →
        Runs p (bodyPC k n d + body.length) u post) →
      Runs p (bodyPC k n d) (ready n d t x y m) post)
    (cont : ∀ s, SysV.Ret (d+40) (Arguments n t x y S) ra t s →
        result s.regs.rax → post ⟨s,ra⟩) :
    Runs p k t post := by
  simp only [procedure, List.cons_append, List.append_assoc] at placed
  apply step_at (head placed)
  have alloc := next placed
  refine enter alloc fits call ?_
  intro m mem
  have rest : p.drop (k + 1 + (lowerStep 0 (.enter n)).length) =
      allocation d ++ (body ++ (lowerStep 0 .leave ++ lowerStep 0 .ret ++ tail)) := by
    rw [← List.drop_drop, alloc, List.drop_left]
    simp only [List.append_assoc]
  refine allocate rest ?_
  have located : p.drop (bodyPC k n d) = body ++ (lowerStep 0 .leave ++ lowerStep 0 .ret ++ tail) := by
    rw [bodyPC, ← List.drop_drop, rest, List.drop_left]
  refine work m mem located ?_
  intro u fp saved df value stack
  refine finish (tail := tail) ?_ fits fp saved df stack ?_
  · rw [← List.drop_drop, located, List.drop_left]
  · intro s restored eq
    exact cont s restored (eq.symm ▸ value)

end LeanGen.X64.Frame
