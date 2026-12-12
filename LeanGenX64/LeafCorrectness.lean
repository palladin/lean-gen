import LeanGenX64.Link
import LeanGenX64.SysV
import LeanGen.Kraken.LeafSource

/-! The x86-64 single-register compiler preserves the direct interpretation of
unary UInt64 expressions, including named calls inlined at the call site.
The execution proof uses Kraken's unbounded semantics and the System V ABI. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace LeanGen.X64.Leaf
open CdeTop CdeTop.Link Native.Leaf
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack

deriving instance LawfulBEq for Cde.Scalar
deriving instance LawfulBEq for Term

/-- At every placement, a unary fragment transforms rdi and may clobber status
flags. All other state, including the return address on the stack, is preserved. -/
private def Computes (code : List Step) (x y : UInt64) : Prop :=
  ∀ (i : Nat) {p : Program} [WellFormedLayout p] {k : Nat} {tail : Program}
    (t : MachineData) {post : MachineState → Prop},
    p.drop k = segment code i ++ tail →
    (∀ flags, Eventually (step1 p.toExecutable) post
      ⟨{t with regs.rdi := y, status := flags}, p.toExecutable.addrOf (k + (segment code i).length)⟩) →
    Eventually (step1 p.toExecutable) post ⟨{t with regs.rdi := x}, p.toExecutable.addrOf k⟩

private theorem Computes.append {a b : List Step} {x y z : UInt64}
    (first : Computes a x y) (second : Computes b y z) : Computes (a ++ b) x z := by
  intro i p layout k tail t post atCode after
  rw [segment_append, List.append_assoc] at atCode
  refine first i t atCode fun flags => second (a.length + i) (tail := tail) {t with status := flags} ?_ ?_
  · rw [← List.drop_drop, atCode, List.drop_left]
  · rwa [segment_append, List.length_append, ← Nat.add_assoc] at after

private theorem atHead {p : Program} {k : Nat} {d : Directive} {tail : Program}
    (h : p.drop k = d :: tail) : p[k]? = some d := by
  change p[k + 0]? = _
  rw [← List.getElem?_drop, h]
  rfl

private theorem square (x : UInt64) : Computes [.mul .arg0 .arg0] x (x * x) := by
  intro i p layout k tail t post atCode after
  change p.drop k = .instr (.regular .W64 .W64 (.imul none (.reg .rdi) (.reg .rdi))) :: tail at atCode
  apply step_at (atHead atCode)
  intro sf zf af pf
  simp only [Kraken.Effects.All, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get,
    Reg64s.get64, Reg.base, Reg.offset, Reg.rdi, Width.bits, BitVec.drop, BitVec.take]
  simp [BitVec.extractLsb']
  apply after

private theorem increment (x : UInt64) (n : Nat) :
    Computes [.offset .arg0 .arg0 n] x (x + n.toUInt64) := by
  intro i p layout k tail t post atCode after
  change p.drop k = .instr (.regular .W64 .W64
    (.lea .rdi ⟨some (.reg .rdi), none, .int64 (.ofInt n)⟩)) :: tail at atCode
  apply step_at (atHead atCode)
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg, Reg64s.set,
    Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
    BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
  simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.setWidth_eq, Int.add_zero]
  have lo : x.toBitVec.take 64 = x.toBitVec := by simp [BitVec.take, BitVec.extractLsb']
  have off : BitVec.ofInt 64 (Int64.ofInt n).toInt = n.toUInt64.toBitVec := by
    change BitVec.ofInt 64 (BitVec.ofInt 64 n).toInt = _
    rw [BitVec.ofInt_toInt]
    rfl
  rw [lo, off]
  exact after t.status

private theorem unary_correct {e : Term} {code : List Step} (compiled : unary e = some code)
    (x : UInt64) : ∃ v, Evaluates e x v ∧ Computes code x v := by
  induction e using unary.induct generalizing x code with
  | case1 =>
    have : [] = code := Option.some.inj compiled
    subst code
    refine ⟨x, .var, ?_⟩
    intro i p layout k tail t post atCode after
    exact after t.status
  | case2 a b same ih =>
    obtain rfl := eq_of_beq same
    rw [unary, ite_eq_left same] at compiled
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp compiled
    obtain rfl := Option.some.inj h
    obtain ⟨v, hv, run⟩ := ih hc x
    exact ⟨v*v, .mul hv hv, run.append (square v)⟩
  | case3 _ _ h _ =>
    rw [unary, ite_eq_right h] at compiled
    contradiction
  | case4 a n small ih =>
    rw [unary, ite_eq_left small] at compiled
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp compiled
    obtain rfl := Option.some.inj h
    obtain ⟨v, hv, run⟩ := ih hc x
    exact ⟨v + n.toUInt64, .add hv .lit, run.append (increment v n)⟩
  | case5 _ _ h _ =>
    rw [unary, ite_eq_right h] at compiled
    contradiction
  | case6 name e a argIH bodyIH =>
    rw [unary] at compiled
    obtain ⟨arg, ha, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨callee, he, result⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj result
    obtain ⟨v, hv, arun⟩ := argIH ha x
    obtain ⟨u, hu, brun⟩ := bodyIH he v
    exact ⟨u, .call hv hu, arun.append brun⟩
  | case7 => rw [unary] at compiled <;> first | assumption | contradiction

private def closing : Program :=
  [.instr (.regular .W64 .W64 (.mov (.reg .rax) (.reg .rdi))),
   .instr (.regular .W64 .W64 .ret)]

private def packaged (name : String) (code : List Step) : Program :=
  .label name :: (segment code 1 ++ closing)

private theorem lowered (name : String) (code : List Step) :
    lower (.label name :: (code ++ [.ret])).toArray = packaged name code := by
  unfold lower
  simp only [Array.toList_mapIdx, List.mapIdx_cons, List.mapIdx_append,
    List.mapIdx_nil, List.flatten_cons, List.flatten_append, List.flatten_nil]
  rfl

/-- Returning from a leaf restores the stack, preserves the caller's frame,
and exposes the accumulator in the System V result register. -/
private theorem finish {p : Program} [WellFormedLayout p] {k : Nat}
    {tail : Program} (placed : p.drop k = closing ++ tail) (t : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (entry : SysV.Call 0 R ra t) (v : UInt64) (flags : StatusFlags) :
    Eventually (step1 p.toExecutable)
      (fun s => s.pc = ra ∧ SysV.Ret 0 R ra t s.data ∧ Except.ok (ε := Semantics.Fault) v = .ok s.data.regs.rax)
      ⟨{t with regs.rdi := v, status := flags}, p.toExecutable.addrOf k⟩ := by
  obtain ⟨_,df,mem⟩ := entry
  unfold closing at placed
  have rest : p.drop (k+1) = .instr (.regular .W64 .W64 .ret) :: tail := by
    rw [← List.drop_drop, placed]
    rfl
  apply step_at (atHead placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get, Reg64s.get64,
    Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take, Kraken.Effects.All]
  apply step_at (atHead rest)
  simp only [Directive.interp, Instr.interp, Operation.interp, Reg64s.get64]
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ mem (Int.toBytes_length _ _) (by decide)
  simp only [MachineData.load, load, Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  apply Eventually.done
  refine ⟨?_, ⟨?_, df, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · rfl
  · exact Owned.intro mem (Int.toBytes_length _ _)
  · simp [Reg64s.set64, BitVec.extractLsb']

/-- Agreement at a System V entry for a kernel requiring no local stack.
The argument and result are decoded as Lean UInt64 values. -/
def Agrees (p : Program) (name : String) (source : UInt64 → Except Semantics.Fault UInt64) : Prop :=
  ∃ h : name ∈ Kraken.Program.labels p, ∀ [WellFormedLayout p]
    (x : UInt64) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p name ra
      (fun t => SysV.Call 0 R ra t ∧ SysV.ArgU64 t x.toBitVec)
      (fun t s => SysV.Ret 0 R ra t s ∧ source x = .ok s.regs.rax) h

private theorem find_label {p : Program} {j : Nat} {name : String} (hd : p[j]? = some (.label name))
    (unique : (Kraken.Program.labels p).Nodup) :
    p.findIdx? (·.isLabel name) = some j := by
  induction p generalizing j with
  | nil => simp at hd
  | cons a p ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst a
      simp [List.findIdx?_cons, Kraken.Directive.isLabel]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hd
      have inside : name ∈ Kraken.Program.labels p := by
        apply List.mem_filterMap.mpr
        exact ⟨_, List.mem_of_getElem? hd, rfl⟩
      have previous : (Kraken.Program.labels p).Nodup := by
        cases a with
        | label l => exact (List.nodup_cons.mp (show (l :: Kraken.Program.labels p).Nodup from unique)).2
        | _ => exact unique
      rw [List.findIdx?_cons, ih hd previous]
      have miss : a.isLabel name = false := by
        cases a with
        | label l =>
          change (l :: Kraken.Program.labels p).Nodup at unique
          have ne : l ≠ name := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ inside)
          simp [Kraken.Directive.isLabel, ne]
        | _ => rfl
      rw [miss]
      rfl

private theorem correct_at {p : Program} {name : String} {e : Term} {code : List Step}
    (fn : UInt64 → Except Semantics.Fault UInt64)
    (source : ∀ {x v}, Evaluates e x v → fn x = .ok v)
    (compiled : unary e = some code) {k i : Nat} {tail : Program}
    (placed : p.drop k = .label name :: (segment code i ++ closing ++ tail)) :
    Agrees p name fn := by
  have hd := atHead placed
  have member : name ∈ Kraken.Program.labels p := List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hd, rfl⟩
  refine ⟨member, ?_⟩
  intro layout x R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (find_label hd layout.unique_labels)]
  rintro t ⟨entry,arg⟩
  obtain rfl := UInt64.eq_of_toBitVec_eq arg
  obtain ⟨v,hv,run⟩ := unary_correct compiled t.regs.rdi
  rw [source hv]
  apply step_at hd
  refine run i (k := k+1) (tail := closing ++ tail) t ?_ ?_
  · rw [← List.drop_drop, placed, List.append_assoc]
    rfl
  intro flags
  refine finish (tail := tail) ?_ t ra R entry v flags
  rw [← List.drop_drop, ← List.drop_drop, placed, List.append_assoc]
  simp

private theorem correct_entry {p : Kernel [.base .u64] .u64} {e : Term} {code : List Step}
    (name : String) (recorded : (p X64Cde.top).describe {} = Native.Leaf.argument e)
    (compiled : unary e = some code) :
    Agrees (packaged name code) name (Semantics.evalKernel p) := by
  apply correct_at _ (fun h => source_correct generator p recorded h) compiled
    (k := 0) (i := 1) (tail := [])
  simp [packaged]

private theorem selected_shape {name : String} {t : Term} {f : Function}
    (h : leaf? ⟨name, [.base .u64], .u64, t⟩ = some f) :
    ∃ e code, t = Native.Leaf.argument e ∧ unary e = some code ∧
      f.code = .label name :: (code ++ [.ret]) := by
  have chosen := (Option.filter_eq_some_iff.mp h).1
  unfold candidate? at chosen
  split at chosen
  · rename_i name' e eq
    obtain ⟨rfl, _, _, rfl⟩ := Definition.mk.inj eq
    obtain ⟨code, compiled, built⟩ := Option.bind_eq_some_iff.mp chosen
    obtain rfl := Option.some.inj built
    exact ⟨_, code, rfl, compiled, rfl⟩
  · contradiction

theorem signature {name : String} {ps : List Param} {r : Cde.Scalar} {term : Term} {f : Function}
    (h : leaf? ⟨name,ps,r,term⟩ = some f) : ps = [.base .u64] ∧ r = .u64 := by
  have chosen := (Option.filter_eq_some_iff.mp h).1
  unfold candidate? at chosen
  split at chosen
  · rename_i _ _ eq
    obtain ⟨_,ps,r,_⟩ := Definition.mk.inj eq
    exact ⟨ps,r⟩
  · contradiction

/-- The selected code remains correct at arbitrary offsets in a larger image. -/
theorem placed_correct {p : Program} {name : String} {term : Term} {f : Function}
    {fn : UInt64 → Except Semantics.Fault UInt64}
    (valid : ∀ {e x v}, term = Native.Leaf.argument e → Evaluates e x v → fn x = .ok v)
    (selected : leaf? ⟨name,[.base .u64],.u64,term⟩ = some f)
    {k i : Nat} {tail : Program} (placed : p.drop k = segment f.code i ++ tail) :
    p[k]? = some (.label name) ∧ Agrees p name fn := by
  obtain ⟨e,code,recorded,built,shape⟩ := selected_shape selected
  have h : p.drop k = .label name :: (segment code (1+i) ++ closing ++ tail) := by
    rw [placed,shape]
    simp only [segment, List.mapIdx_cons, List.mapIdx_append, List.mapIdx_nil,
      List.flatten_cons, List.flatten_append, List.flatten_nil, Nat.add_assoc]
    simp only [List.append_assoc]
    rfl
  exact ⟨atHead h,correct_at fn (valid recorded) built h⟩

/-- A selected definition may sit between arbitrary procedures. Division
labels elsewhere in the module do not affect its instruction semantics. -/
theorem inline_correct {name : String} {term : Term} {f : Function} {fs : Module}
    {fn : Semantics.Function [.base .u64] .u64} (valid : Native.Leaf.Inline fn term)
    (selected : leaf? ⟨name, [.base .u64], .u64, term⟩ = some f) (member : f ∈ fs) :
    Agrees (lower (Module.plan fs)) name fn := by
  obtain ⟨e, code, recorded, built, shape⟩ := selected_shape selected
  obtain ⟨l,r,eq⟩ := List.append_of_mem (show f ∈ fs.toList by simpa)
  let a := l.flatMap (·.code)
  let b := r.flatMap (·.code)
  have link : lower (Module.plan fs) = segment (a ++ f.code ++ b) 0 := by
    simp [lower, Module.plan, Native.Module.directives, segment, a, b, eq, List.append_assoc]
  rw [link, segment_append, segment_append]
  refine correct_at fn (valid rfl rfl recorded) built
    (k := (segment a 0).length) (i := 1 + (a.length + 0)) (tail := segment b ((a ++ f.code).length + 0)) ?_
  rw [List.append_assoc, List.drop_left, shape]
  simp only [segment, List.mapIdx_cons, List.mapIdx_append, List.mapIdx_nil,
    List.flatten_cons, List.flatten_append, List.flatten_nil, Nat.add_assoc]
  simp only [List.append_assoc]
  rfl

private theorem accepted {d : Definition} {f : Function} (h : leaf? d = some f) :
    Module.verify id #[f] = .ok #[f] := by
  have checked := (Option.filter_eq_some_iff.mp h).2
  unfold Module.verify
  cases h : Module.check #[f] with
  | error msg => rw [h] at checked; contradiction
  | ok u => rw [id_eq, h]; rfl

/-- A successful compilation selecting the unary path has the same behavior
as the source evaluator. No per-kernel execution proof is needed. -/
theorem compileKernel_correct (p : Kernel [.base .u64] .u64) {name : String} {program : Program}
    (compiled : X64Cde.kernelProgram name p = .ok program)
    (selected : (leaf? ⟨name, [.base .u64], .u64, (p X64Cde.top).describe {}⟩).isSome) :
    Agrees program name (Semantics.evalKernel p) := by
  obtain ⟨_, f, rfl, result⟩ := X64Cde.kernelProgram_source compiled
  rcases result with chosen | ⟨none, _⟩
  · obtain ⟨e, code, recorded, built, shape⟩ := selected_shape chosen
    rw [shape, lowered]
    exact correct_entry name recorded built
  · rw [none] at selected
    contradiction

/-- Syntactic checks for the single-register path, including the final size
and label checks after inlining. -/
def Selected (name : String) (p : Kernel [.base .u64] .u64) : Prop :=
  let describe := Semantics.describeKernel p (fun _ => 0)
  validate (fun _ => false) name [.base .u64] .u64 describe = .ok () ∧
    ∃ f, leaf? ⟨name, [.base .u64], .u64, describe {}⟩ = some f ∧
      CodeLayout.check (lower f.code.toArray) = .ok ()

/-- Every selected unary kernel compiles through the normal linker. For every
argument, placement and caller frame the resulting Kraken program agrees
with the direct semantic interpreter. -/
theorem kernel_correct (p : Kernel [.base .u64] .u64) (name : String) (fast : Selected name p) :
    ∃ program, X64Cde.kernelProgram name p = .ok program ∧
      Semantics.runKernel name p = .ok (Semantics.kernelFunction p) ∧
      Agrees program name (Semantics.evalKernel p) := by
  have same : Semantics.describeKernel p (fun _ => 0) = (p X64Cde.top).describe :=
    funext (Semantics.describeKernel_eq p (fun _ => 0))
  have valid := Semantics.runKernel_of_validate (p := p) (name := name) fast.1
  unfold Selected at fast
  rw [same] at fast
  obtain ⟨check, f, selected, layout⟩ := fast
  obtain ⟨e, code, recorded, built, shape⟩ := selected_shape selected
  have compiled : X64Cde.compileKernel name p = .ok #[f] :=
    generator.compileKernel_of_leaf (p := p) check selected (accepted selected)
  refine ⟨packaged name code, ?_, valid, correct_entry name recorded built⟩
  change (X64Cde.compileKernel name p).bind (fun fs => prepare (Module.plan fs)) = _
  rw [compiled]
  change prepare (Module.plan #[f]) = _
  rw [show Module.plan #[f] = f.code.toArray by simp [Module.plan, Native.Module.directives],
    prepare_ok]
  rw [shape, lowered] at layout ⊢
  exact ⟨rfl, CodeLayout.check_ok.mp layout⟩

theorem Agrees.implements {p : Program} {name : String} {fn : UInt64 → Except Semantics.Fault UInt64}
    (proof : Agrees p name fn) {spec : UInt64 → UInt64} (correct : ∀ x, fn x = .ok (spec x)) :
    Implements p name spec := by
  obtain ⟨label, run⟩ := proof
  refine ⟨label, ?_⟩
  intro layout x R ra
  have post : (fun t s => SysV.Ret 0 R ra t s ∧ fn x = .ok s.regs.rax) =
      (fun t s => SysV.Ret 0 R ra t s ∧ SysV.RetU64 s (spec x).toBitVec) := by
    funext t s
    simp [correct, SysV.RetU64, UInt64.toBitVec_inj, eq_comm]
  rw [CallSpec, ← post]
  exact run x R ra

/-- Compose a proof about the Lean source with the System V theorem. -/
theorem compileKernel_spec (p : Kernel [.base .u64] .u64) (name : String) (fast : Selected name p)
    (spec : UInt64 → UInt64) (correct : ∀ x, Semantics.evalKernel p x = .ok (spec x)) :
    ∃ program, X64Cde.kernelProgram name p = .ok program ∧ Implements program name spec := by
  obtain ⟨program, compiled, _, proof⟩ := kernel_correct p name fast
  exact ⟨program, compiled, proof.implements correct⟩

end LeanGen.X64.Leaf
