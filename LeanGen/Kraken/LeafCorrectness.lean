import LeanGen.Kraken.LeafSource

/-! Correctness of the compiler's unary UInt64 instruction selector, including
composition and the inliner. Execution is in the caller's whole Kraken program. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace LeanGen.AArch64.Leaf
open CdeTop CdeTop.Link
open Kraken (WellFormedLayout)

deriving instance LawfulBEq for Cde.Scalar
deriving instance LawfulBEq for Term

/-- Only X0 changes. The continuation can observe every register, the flags,
memory and the actual address of the next instruction. -/
private def Computes (code : Program) (x y : UInt64) : Prop :=
  ∀ {p : Program} [WellFormedLayout p] {k : Nat} {tail : Program}
    (r : Reg64s) {flags : StatusFlags} {f : Frame} {w : Words} {post : MachineState → Prop},
    p.drop k = code ++ tail →
    Reaches p f post (k + code.length) { r with X0 := y } flags w →
    Reaches p f post k { r with X0 := x } flags w

private theorem Computes.append {a b : Program} {x y z : UInt64}
    (first : Computes a x y) (second : Computes b y z) : Computes (a ++ b) x z := by
  intro p layout k tail r flags f w post atCode after
  rw [List.append_assoc] at atCode
  refine first r atCode (second (tail := tail) r ?_ ?_)
  · rw [← List.drop_drop, atCode, List.drop_left]
  · rwa [List.length_append, ← Nat.add_assoc] at after

private theorem atHead {p : Program} {k : Nat} {d : Directive} {tail : Program}
    (h : p.drop k = d :: tail) : p[k]? = some d := by
  change p[k + 0]? = _
  rw [← List.getElem?_drop, h]
  rfl

private theorem square (x : UInt64) :
    Computes [instr (.MADD .X0 .X0 .X0 .XZR)] x (x * x) := by
  intro p layout k tail r flags f w post atCode after
  exact Reaches.mul .X0 .X0 .X0 (atHead atCode) after

private theorem increment (x : UInt64) (n : Nat) :
    Computes [instr (.ADD_e .X0 .X0 (Int64.ofNat n))] x (x + n.toUInt64) := by
  intro p layout k tail r flags f w post atCode after
  exact Reaches.add .X0 .X0 n (atHead atCode) after

private theorem unary_correct {e : Term} {code : Program} (compiled : unary e = some code)
    (x : UInt64) : ∃ v, Evaluates e x v ∧ Computes code x v := by
  induction e using unary.induct generalizing x code with
  | case1 =>
    have : [] = code := Option.some.inj compiled
    subst code
    refine ⟨x, .var, ?_⟩
    intro p layout k tail r flags f w post atCode after
    exact after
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

private def packaged (name : String) (code : Program) : Program :=
  .label name :: (code ++ [instr (.RET .X30)])

private theorem selected_shape {name : String} {t : Term} {f : AArch64.Function}
    (h : leaf? ⟨name, [.base .u64], .u64, t⟩ = some f) :
    ∃ e code, t = argument e ∧ unary e = some code ∧ f.code = packaged name code := by
  unfold leaf? at h
  split at h
  · rename_i defn name' e eq
    obtain ⟨rfl, _, _, rfl⟩ := Definition.mk.inj eq
    obtain ⟨code, compiled, built⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj built
    exact ⟨_, code, rfl, compiled, rfl⟩
  · contradiction

/-- Recognition by the compiler's own selector is a purely syntactic condition. -/
def Selected (name : String) (p : Kernel [.base .u64] .u64) : Prop :=
  let describe := Semantics.describeKernel p (fun _ => 0)
  validate (fun _ => false) name [.base .u64] .u64 describe = .ok () ∧
    (leaf? ⟨name, [.base .u64], .u64, describe {}⟩).isSome

/-- The caller observes a normal return with exactly the direct evaluator's
value. The selected functions preserve all other registers, flags and memory. -/
def Agrees (p : Program) (name : String) (source : UInt64 → Except Semantics.Fault UInt64) : Prop :=
  ∃ h : name ∈ Kraken.Program.labels p, ∀ [WellFormedLayout p] (ra : Int64),
    CallSpec p name ra (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => source t.regs.X0 = .ok s.regs.X0 ∧
        s = { t with regs := { t.regs with X0 := s.regs.X0 } }) h

private theorem execute_at {fn : UInt64 → Except Semantics.Fault UInt64} {e : Term} {code : Program}
    (name : String) (recorded : ∀ {x v}, Evaluates e x v → fn x = .ok v)
    (compiled : unary e = some code) {image tail : Program} [WellFormedLayout image]
    {idx : Nat} (linked : image.drop idx = packaged name code ++ tail)
    (t : MachineData) (ra : Int64) (lr : t.regs.X30.toBitVec = ra.toBitVec) :
    Eventually (step1 image.toExecutable) (fun s =>
      s.pc = ra ∧ fn t.regs.X0 = .ok s.data.regs.X0 ∧
      s.data = { t with regs := { t.regs with X0 := s.data.regs.X0 } })
      ⟨t, image.toExecutable.addrOf idx⟩ := by
  obtain ⟨v, hv, run⟩ := unary_correct compiled t.regs.X0
  let f : Frame := ⟨0, 0, Eq t.dmem, .empty, by decide⟩
  let post := fun s : MachineState => s.pc = ra ∧ fn t.regs.X0 = .ok s.data.regs.X0 ∧
    s.data = { t with regs := { t.regs with X0 := s.data.regs.X0 } }
  suffices Reaches image f post idx t.regs t.status (fun _ => 0) from
    this t.dmem (by simp [Frame.holds, f, Borrow.attach, Borrow.empty, cells, Std.ExtHashMap.emp_sep])
  refine Reaches.label (name := name) (atHead linked) ?_
  refine run (tail := instr (.RET .X30) :: tail) t.regs ?_ ?_
  · rw [← List.drop_drop,linked]
    simp [packaged, List.append_assoc]
  refine Reaches.ret ra (atHead (tail := tail) ?_) lr ?_
  · rw [← List.drop_drop, ← List.drop_drop,linked]
    simp [packaged, List.append_assoc]
  intro m hm
  have he : t.dmem = m := by simpa [Frame.holds, f, Borrow.attach, Borrow.empty, cells, Std.ExtHashMap.emp_sep] using hm
  subst m
  exact ⟨rfl, recorded hv, rfl⟩

private theorem execute {p : Kernel [.base .u64] .u64} {e : Term} {code : Program}
    (name : String) (recorded : (p KrakenCde.top).describe {} = argument e)
    (compiled : unary e = some code) {image tail : Program} [WellFormedLayout image]
    (linked : image = packaged name code ++ tail)
    (t : MachineData) (ra : Int64) (lr : t.regs.X30.toBitVec = ra.toBitVec) :
    Eventually (step1 image.toExecutable) (fun s =>
      s.pc = ra ∧ Semantics.evalKernel p t.regs.X0 = .ok s.data.regs.X0 ∧
      s.data = { t with regs := { t.regs with X0 := s.data.regs.X0 } })
      ⟨t, image.toExecutable.addrOf 0⟩ := by
  exact execute_at name (fun h => source_correct p recorded h) compiled
    (idx := 0) (tail := tail) (by rwa [List.drop_zero]) t ra lr

/-- An inlined body runs at its own label in a larger module. -/
theorem inline_exec {name : String} {f : AArch64.Function} {term : Term}
    {fn : Semantics.Function [.base .u64] .u64}
    (valid : Inline fn term) (selected : leaf? ⟨name,[.base .u64],.u64,term⟩ = some f)
    {image tail : Program} [WellFormedLayout image] {idx : Nat}
    (linked : image.drop idx = f.code ++ tail) :
    image[idx]? = some (.label name) ∧ ∀ (t : MachineData) (ra : Int64),
    t.regs.X30.toBitVec = ra.toBitVec →
    Eventually (step1 image.toExecutable) (fun s =>
      s.pc = ra ∧ fn t.regs.X0 = .ok s.data.regs.X0 ∧
      s.data = { t with regs := { t.regs with X0 := s.data.regs.X0 } })
      ⟨t, image.toExecutable.addrOf idx⟩ := by
  obtain ⟨e, code, recorded, built, shape⟩ := selected_shape selected
  rw [shape] at linked
  exact ⟨atHead linked,execute_at name (valid rfl rfl recorded) built linked⟩

/-- The register selector remains correct in a larger linked image. -/
theorem selected_exec {p : Kernel [.base .u64] .u64} {name : String} {f : AArch64.Function}
    (selected : leaf? ⟨name, [.base .u64], .u64, (p KrakenCde.top).describe {}⟩ = some f)
    {image tail : Program} [WellFormedLayout image] (linked : image = f.code ++ tail)
    (t : MachineData) (ra : Int64) (lr : t.regs.X30.toBitVec = ra.toBitVec) :
    Eventually (step1 image.toExecutable) (fun s =>
      s.pc = ra ∧ Semantics.evalKernel p t.regs.X0 = .ok s.data.regs.X0 ∧
      s.data = { t with regs := { t.regs with X0 := s.data.regs.X0 } })
      ⟨t, image.toExecutable.addrOf 0⟩ := by
  obtain ⟨e, code, recorded, built, shape⟩ := selected_shape selected
  rw [shape] at linked
  exact execute name recorded built linked t ra lr

private theorem correct_entry {p : Kernel [.base .u64] .u64} {e : Term} {code : Program}
    (name : String) (recorded : (p KrakenCde.top).describe {} = argument e)
    (compiled : unary e = some code) :
    Agrees (packaged name code) name (Semantics.evalKernel p) := by
  have member : name ∈ Kraken.Program.labels (packaged name code) := List.Mem.head _
  have entry : (packaged name code).findIdx? (·.isLabel name) = some 0 := by
    simp [packaged, Kraken.Directive.isLabel, List.findIdx?_cons]
  refine ⟨member, ?_⟩
  intro layout ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? entry]
  intro t lr
  exact execute name recorded compiled (tail := []) (List.append_nil _).symm t ra lr

/-- Every valid source kernel admitted by the unary selector compiles and
links. Its generated instructions agree for every input and every well-formed
Kraken placement. Neither compilation success nor a semantic premise about
the source program is assumed. -/
theorem kernel_correct (p : Kernel [.base .u64] .u64) (name : String) (fast : Selected name p) :
    ∃ fs, KrakenCde.compileKernel name p = .ok fs ∧
      Semantics.runKernel name p = .ok (Semantics.kernelFunction p) ∧
      Agrees fs.program name (Semantics.evalKernel p) := by
  have same : Semantics.describeKernel p (fun _ => 0) = (p KrakenCde.top).describe :=
    funext (Semantics.describeKernel_eq p (fun _ => 0))
  unfold Selected at fast
  rw [same] at fast
  obtain ⟨valid, fast⟩ := fast
  obtain ⟨f, selected⟩ := Option.isSome_iff_exists.mp fast
  obtain ⟨e, code, recorded, built, shape⟩ := selected_shape selected
  have compiled := KrakenCde.compileKernel_of_leaf (p := p) valid selected
  refine ⟨_, compiled, runKernel_of_compileKernel compiled, ?_⟩
  rw [show Module.program #[f] = f.code by simp [Module.program], shape]
  exact correct_entry name recorded built

end LeanGen.AArch64.Leaf
