import LeanGen.Kraken.Steps
import LeanGen.Kraken.RuntimeCorrectness

/-! Composition with linked procedures. A BL is justified only by a contract
at a label in this very program, including the real return address. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken (WellFormedLayout)

variable {p : Program} [WellFormedLayout p] {name : String} {ra : Int64}
  {entry : name ∈ Kraken.Program.labels p} {pre : MachineData → Prop}
  {result : MachineData → MachineData → Prop}

/-- Kraken executes the branch instruction. The linked or hosted call
semantics takes over at the resulting entry address. -/
theorem Reaches.bl_then {step : Executable → MachineState → (MachineState → Prop) → Prop}
    {f : Frame} {w : Words} {k : Nat} {r : Reg64s}
    {flags : StatusFlags} {post : MachineState → Prop}
    (hd : p[k]? = some (instr (.BL (.label name))))
    (callee : Kraken.CallSpec step p name (p.toExecutable.addrOf (k+1)) pre result entry)
    (before : ∀ m, f.holds w m →
      pre ⟨{r with X30 := (p.toExecutable.addrOf (k+1)).toUInt64}, flags, m⟩)
    (after : ∀ m, f.holds w m → ∀ out,
      result ⟨{r with X30 := (p.toExecutable.addrOf (k+1)).toUInt64}, flags, m⟩ out →
      Eventually (step p.toExecutable) post ⟨out, p.toExecutable.addrOf (k+1)⟩) :
    Reaches p f (Eventually (step p.toExecutable) post) k r flags w := by
  intro m hm
  apply eventually_of_interp hd
  letI := p.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Option.eq_some_of_isSome
    (Kraken.label?_isSome_of_mem (p := p) entry))
  simp only [instr, Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, lab, MachineData.setRegOrZr, Int64.toInt, BitVec.ofInt_toInt,
    Kraken.Effects.All]
  refine eventually_trans _ _ _ _ (callee _ (before m hm)) ?_
  rintro ⟨out, pc⟩ ⟨hpc, hr⟩
  change pc = _ at hpc
  subst pc
  exact after m hm out hr

/-- Move from the caller to the callee and back. The two premises verify the
callee's precondition and use its postcondition at the fall-through address. -/
theorem Reaches.bl {f : Frame} {w : Words} {k : Nat} {r : Reg64s}
    {flags : StatusFlags} {post : MachineState → Prop}
    (hd : p[k]? = some (instr (.BL (.label name))))
    (callee : CallSpec p name (p.toExecutable.addrOf (k+1)) pre result entry)
    (before : ∀ m, f.holds w m →
      pre ⟨{r with X30 := (p.toExecutable.addrOf (k+1)).toUInt64}, flags, m⟩)
    (after : ∀ m, f.holds w m → ∀ out,
      result ⟨{r with X30 := (p.toExecutable.addrOf (k+1)).toUInt64}, flags, m⟩ out →
      Eventually (step1 p.toExecutable) post ⟨out, p.toExecutable.addrOf (k+1)⟩) :
    Reaches p f post k r flags w := by
  intro m hm
  exact eventually_trans _ _ _ _ (bl_then hd callee before after m hm) fun _ => id

/-- Raw register result of an external helper. The caller also needs its
ordinary preservation guarantees, expressed independently by `saved`. -/
def helperResult (fn : UInt64 → UInt64 → UInt64 → UInt64)
    (saved : MachineData → MachineData → Prop) (s t : MachineData) : Prop :=
  saved s t ∧ t.regs.X0 = fn s.regs.X0 s.regs.X1 s.regs.X2

/-- Convert a helper contract into a semantic one, retaining the caller's
memory and register guarantees. -/
theorem helper_spec {fn : UInt64 → UInt64 → UInt64 → UInt64}
    (raw : CallSpec p name ra pre (helperResult fn result) entry)
    {matchesResult : UInt64 → UInt64 → UInt64 → UInt64 → Prop}
    (correct : ∀ a b x, matchesResult a b x (fn a b x)) :
    CallSpec p name ra pre (fun s t => result s t ∧
      matchesResult s.regs.X0 s.regs.X1 s.regs.X2 t.regs.X0) entry := by
  intro s hs
  refine eventually_weaken _ _ _ _ ?_ (raw s hs)
  rintro t ⟨pc, saved, value⟩
  refine ⟨pc, saved, ?_⟩
  rw [value]
  exact correct _ _ _

/-- The compiler passes an operation tag followed by two operand words. -/
def floatResult (k : Cde.Scalar) (a b c out : UInt64) : Prop :=
  ∀ op : Runtime.FloatOp, a = op.tag.toUInt64 → op.matches k b c out

theorem f32_spec {label : "lean_gen_f32" ∈ Kraken.Program.labels p}
    (raw : CallSpec p "lean_gen_f32" ra pre (helperResult Runtime.f32 result) label) :
    CallSpec p "lean_gen_f32" ra pre (fun s t => result s t ∧
      floatResult .f32 s.regs.X0 s.regs.X1 s.regs.X2 t.regs.X0) label := by
  refine helper_spec raw (matchesResult := floatResult .f32) ?_
  rintro _ x y op rfl
  exact Runtime.f32_correct op x y

theorem f64_spec {label : "lean_gen_f64" ∈ Kraken.Program.labels p}
    (raw : CallSpec p "lean_gen_f64" ra pre (helperResult Runtime.f64 result) label) :
    CallSpec p "lean_gen_f64" ra pre (fun s t => result s t ∧
      floatResult .f64 s.regs.X0 s.regs.X1 s.regs.X2 t.regs.X0) label := by
  refine helper_spec raw (matchesResult := floatResult .f64) ?_
  rintro _ x y op rfl
  exact Runtime.f64_correct op x y

def castResult (src dst x out : UInt64) : Prop :=
  ∀ a b : Cde.Scalar, src = (Runtime.scalarTag a).toUInt64 → dst = (Runtime.scalarTag b).toUInt64 →
    Runtime.decode b out = a.convert b (Runtime.decode a x)

theorem cast_spec {label : "lean_gen_cast" ∈ Kraken.Program.labels p}
    (raw : CallSpec p "lean_gen_cast" ra pre (helperResult Runtime.cast result) label) :
    CallSpec p "lean_gen_cast" ra pre (fun s t => result s t ∧
      castResult s.regs.X0 s.regs.X1 s.regs.X2 t.regs.X0) label := by
  refine helper_spec raw (matchesResult := castResult) ?_
  rintro _ _ x a b rfl rfl
  exact Runtime.cast_correct a b x

end LeanGen.AArch64
