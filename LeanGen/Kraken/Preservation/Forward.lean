import LeanGen.Kraken.Preservation.Choice

/-! The proof that code and frame allocation grow monotonically is separate
from execution. In particular it applies to code which is never executed. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

namespace Forward

variable {α β : Type}

theorem fail (msg : String) : Forward (throw msg : Build α) := by
  intro _ _ _ h
  contradiction

theorem liftExcept (e : Except String α) : Forward (ofExcept e) := by
  cases e with
  | ok x => exact pure x
  | error msg => exact fail msg

theorem getState : Forward (get : Build BuildState) := by
  intro _ _ _ h
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
  exact .refl _

theorem discard {a : Build α} (ha : Forward a) : Forward (Functor.discard a) := by
  change Forward ((fun _ => PUnit.unit) <$> a)
  rw [← bind_pure_comp]
  exact ha.bind fun _ => pure _

theorem ofFn {n : Nat} {f : Fin n → Build α} (h : ∀ i, Forward (f i)) :
    Forward (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact pure _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    exact (ih (f := fun i => f i.castSucc) fun i => h _).bind fun _ =>
      (h _).bind fun _ => pure _

theorem array {xs : Array α} {b : β} {f : α → β → Build (ForInStep β)}
    (h : ∀ a z, Forward (f a z)) : Forward (forIn xs b f) := by
  rw [← Array.forIn_toList]
  generalize xs.toList = l
  induction l generalizing b with
  | nil => exact pure b
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (h a b).bind
    intro step
    cases step with
    | done => exact pure _
    | yield => exact ih

theorem fold {xs : List α} {b : β} {f : β → α → Build β}
    (h : ∀ a z, Forward (f a z)) : Forward (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact pure _
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact (h b a).bind fun _ => ih

theorem fresh : Forward Build.fresh := by
  intro s x t h
  have eq : freshOne s = t := (Prod.mk.inj (Except.ok.inj h)).2
  rw [← eq]
  exact ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩

theorem reserve (n : Nat) : Forward (Build.reserve n) := by
  intro s off t h
  simp [Build.reserve] at h
  split at h
  · contradiction
  · obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
    exact ⟨List.prefix_refl _, Nat.le_add_right .., rfl, Or.inr (by dsimp; omega)⟩

theorem literal (ty : NativeType) (n : Nat) : Forward (Build.literal ty n) := by
  unfold Build.literal
  split
  · exact pure _
  · exact (fail _).bind (fun _ => pure _)

theorem load (r : XReg) (v : Slot) : Forward (Build.load r v) := by
  cases v with
  | stack => exact push _
  | address off =>
    rw [Build.load]
    apply Forward.bind (push _)
    intro _
    split
    · exact push _
    · exact pure _
  | literal n =>
    rw [Build.load]
    generalize constant r n = ds
    change Forward (forM ds Build.push)
    induction ds with
    | nil => exact pure _
    | cons d _ ih =>
      rw [List.forM_cons]
      exact (push d).bind (fun _ => ih)

theorem save (r : XReg) : Forward (Build.save r) :=
  (reserve 8).bind fun _ => (push _).bind fun _ => pure _

theorem emit (op : Operation .W64) : Forward (Build.emit op) := push _
theorem emit32 (op : Operation .W32) : Forward (Build.emit32 op) := push _

theorem narrow (r : XReg) (n : Nat) : Forward (Build.narrow r n) := by
  unfold Build.narrow
  split
  · exact emit _
  · exact pure _

theorem signExtend (r : XReg) (n : Nat) : Forward (Build.signExtend r n) := by
  unfold Build.signExtend
  split
  · exact emit _
  · exact pure _


local macro "stepForward" : tactic =>
  `(tactic| with_reducible first
    | assumption
    | apply Forward.pure
    | apply Forward.emit
    | apply Forward.emit32
    | apply Forward.push
    | apply Forward.fail
    | apply Forward.load
    | apply Forward.save
    | apply Forward.narrow
    | apply Forward.signExtend
    | apply Forward.reserve
    | apply Forward.fresh
    | apply Forward.literal
    | apply Forward.getState
    | apply Forward.liftExcept
    | apply Forward.discard
    | apply Forward.array
    | apply Forward.bind
    | dsimp only
    | split
    | intro _)

theorem loadArgs (i : Nat) (args : List Slot) : Forward (Build.loadArgs i args) := by
  induction args generalizing i with
  | nil => exact pure _
  | cons a args ih =>
    rw [Build.loadArgs]
    exact (liftExcept _).bind fun x => (load x a).bind fun _ => ih _

theorem invoke (name : String) (args : Array Slot) : Forward (Build.invoke name args) :=
  (loadArgs 0 _).bind fun _ => (emit _).bind fun _ => save _

theorem fp (k : Cde.Scalar) (op : Runtime.FloatOp) (a b : Slot) : Forward (Build.fp k op a b) :=
  invoke ..

theorem convert (src dst : Cde.Scalar) (a : Slot) : Forward (Build.convert src dst a) := by
  unfold Build.convert
  repeat' first | apply invoke | stepForward

theorem wideBin (ty : NativeType) (op : Build.Binary) (a b : Slot) : Forward (Build.wideBin ty op a b) := by
  unfold Build.wideBin Build.binaryCore
  repeat' stepForward

theorem registerBin (ty : NativeType) (op : Build.Binary) (a b : Slot) :
    Forward (Build.registerBin ty op a b) := by
  unfold Build.registerBin
  repeat' first | exact wideBin .. | stepForward

theorem addImmediate (ty : NativeType) (sub : Bool) (n : Nat) :
    Forward (Build.addImmediate ty sub n) := by
  unfold Build.addImmediate
  repeat' stepForward

theorem bin (ty : NativeType) (op : Build.Binary) (a b : Slot) : Forward (Build.bin ty op a b) := by
  unfold Build.bin
  split
  all_goals first | exact registerBin .. | split
  all_goals first | exact registerBin .. | exact (load ..).bind fun _ => (addImmediate ..).bind fun _ => save _

theorem cmp (ty : NativeType) (op : CondCode) (a b : Slot) : Forward (Build.cmp ty op a b) := by
  unfold Build.cmp Build.compareCore
  repeat' stepForward

theorem offset (ty : NativeType) (p i : Slot) : Forward (Build.offset ty p i) := by
  unfold Build.offset
  repeat' stepForward

theorem prepareAddress (p : Slot) (o : Option Nat) : Forward (Build.prepareAddress p o) := by
  cases o
  · exact load ..
  · exact pure _

theorem read (ty : NativeType) (p : Slot) : Forward (Build.read ty p) := by
  unfold Build.read
  repeat' first | apply prepareAddress | stepForward

theorem store (ty : NativeType) (p v : Slot) : Forward (Build.store ty p v) := by
  unfold Build.store
  repeat' first | apply prepareAddress | stepForward

theorem alloc (ty : NativeType) (n : Nat) : Forward (Build.alloc ty n) :=
  (reserve _).bind fun _ => pure _

theorem choose {p : Slot} {yes no : Build Slot} (a : Forward yes) (b : Forward no) :
    Forward (Build.choose p yes no) := by
  unfold Build.choose
  repeat' first | apply Forward.ite | stepForward

theorem counted {lo hi : Slot} {b : Slot → Build Unit} (h : ∀ i, Forward (b i)) :
    Forward (Build.counted lo hi b) := by
  unfold Build.counted
  repeat' first | apply h | stepForward


local macro "opForward" : tactic =>
  `(tactic| with_reducible first
    | assumption
    | apply Forward.bin
    | apply Forward.cmp
    | apply Forward.fp
    | apply Forward.convert
    | apply Forward.offset
    | apply Forward.read
    | apply Forward.store
    | apply Forward.alloc
    | apply Forward.choose
    | apply Forward.check
    | apply Forward.ite
    | apply Forward.counted
    | apply Forward.fold
    | stepForward)

theorem dimension (n : Cde.Dim) : Forward (AArch64Cde.dimension n) := by
  cases n <;> rw [AArch64Cde.dimension, Native.Generator.dimension] <;> repeat' stepForward

theorem bounded (mul : Bool) (x y limit : Slot) (policy : Cde.SizeOverflow) :
    Forward (AArch64Cde.bounded mul x y limit policy) := by
  unfold AArch64Cde.bounded Native.Generator.bounded
  repeat' opForward

theorem element (t : Cde.Ty) (base i : Slot) : Forward (AArch64Cde.element t base i) := by
  unfold AArch64Cde.element Native.Generator.element
  repeat' first | apply dimension | opForward

theorem readAt (t : Cde.Ty) (p : Slot) : Forward (AArch64Cde.read t p) := by
  unfold AArch64Cde.read Native.Generator.readAt
  split <;> first | exact pure _ | exact read ..

theorem write {a b : Build Slot} {t : Cde.Ty} (ha : Forward a) (hb : Forward b) :
    Forward (AArch64Cde.writeValue t a b) := by
  unfold AArch64Cde.writeValue Native.Generator.writeValue
  exact ha.bind fun _ => hb.bind fun _ => (store ..).bind fun _ => pure _

theorem initializeCells (ty : NativeType) (p : Slot) (vs : Array Slot) :
    Forward (AArch64Cde.initializeCells ty p vs) := by
  unfold AArch64Cde.initializeCells Native.Generator.initializeCells
  repeat' opForward

theorem result {a : Build (Option Slot)} (ha : Forward a) : Forward (AArch64Cde.result a) := by
  unfold AArch64Cde.result
  apply ha.bind
  rintro (_|v)
  · exact fail _
  · exact pure _

theorem whileLoop {guard : Build Slot} {b : Build (Option Slot)}
    (hg : Forward guard) (hb : Forward b) :
    Forward (Build.loop guard (Functor.discard b)) :=
  Forward.loop (hg.bind fun v => load .X9 v) hb.discard


open AArch64Cde (kernelOperations operand expressionAction statementAction)

def stable (env : Cde.Dim.Env) : Relation env where
  exp _ _ _ b := Forward (expressionAction b)
  stm _ _ _ b := Forward (statementAction b)
  proc _ _ _ _ := True
  symbol _ _ _ _ := True

variable {env : Cde.Dim.Env}

theorem flatten {σ : Cde.Region} {t : Cde.Ty} {a b}
    (h : (stable env).toRelation.Initializers σ (t := t) a b) :
    Forward (AArch64Cde.flatten b) := by
  induction h with
  | value v =>
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact Forward.bind v (fun _ => pure _)
  | last _ ih =>
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact ih
  | cons _ _ ih jh =>
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact ih.bind fun _ => jh.bind fun _ => pure _
  | array _ ih =>
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact Forward.bind (ofFn ih) (fun _ => pure _)

theorem arithmetic (σ : Cde.Region) (k : Cde.Scalar) :
    Cde.Relation.NumLaws (stable env).toRelation σ k := by
  constructor
  all_goals
    simp only [Cde.RelFun, stable, expressionAction, Cde.lit, Cde.neg, Cde.add, Cde.sub,
      Cde.mul, Cde.div, Cde.equal, Cde.lt, Cde.gt, kernelOperations, Native.Generator.numeric]
    repeat' opForward


theorem sizes (σ : Cde.Region) : Cde.Relation.SizeLaws (stable env).toRelation σ := by
  constructor
  all_goals
    simp only [Cde.RelFun, stable, expressionAction, kernelOperations, Native.Generator.sizes,
      Cde.indexDiv, Cde.indexMod, Cde.indexLt, Cde.indexEq, Cde.byteIndex]
    repeat' first | with_reducible apply bounded | opForward

theorem call (name : String) (sig : Signature) (args : Array Slot) :
    Forward (Build.call name sig args) := by
  intro s v t h
  by_cases eq : (sig.args.size == args.size) = true
  · have step : Extends s {s with callees := s.callees.push (name,sig)} :=
      ⟨List.prefix_refl _,Nat.le_refl _,rfl,.inl rfl⟩
    apply step.trans
    apply invoke name args
    simpa [Build.call,eq] using h
  · simp [Build.call,eq] at h
    contradiction

theorem arguments {σ : Cde.Region} {r : Cde.Scalar} (f : AArch64.Function)
    (ps : List CdeTop.Param) (a : CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r ps)
    (args : Build (Array Slot)) (ok : Forward args) :
    (stable env).calls σ r ps a (AArch64Cde.applyCall f ps args) := by
  induction ps generalizing args with
  | nil => exact ok.bind (call f.name f.signature)
  | cons p ps ih =>
    cases p with
    | base k =>
      intro x y h
      rw [AArch64Cde.applyCall, Native.Generator.applyCall]
      exact ih (a x) _ (ok.bind fun _ => Forward.bind
        (show Forward (AArch64Cde.expressionAction y) from h) (fun _ => pure _))
    | array k =>
      intro n x y h
      rw [AArch64Cde.applyCall, Native.Generator.applyCall]
      exact ih (a x) _ (ok.bind fun _ => (dimension n).bind fun _ => Forward.bind
        (show Forward (AArch64Cde.expressionAction y) from h) (fun _ => pure _))

theorem laws : (stable env).Laws := by
  refine { num := arithmetic _ , sizeOps := sizes _
           procBody := by intro _ _ _ _; exact True.intro
           argBase := by intro _ _ _ _ _ _ _; exact True.intro
           argArray := by intros; trivial
           call := by
             intro σ ps r a b _
             exact arguments (AArch64Cde.callee b) ps _ _ (pure #[])
           convert := ?_
           mod := ?_
           math := ?_
           bitwise := ?_
           and := ?_
           or := ?_
           cond := ?_
           check := ?_
           dim := ?_
           fin := ?_
           checkFin := ?_
           forFin := ?_
           arrayGet' := ?_
           borrow := ?_
           load := ?_
           store := ?_
           fieldAddr := ?_
           elementAddr := ?_
           unit := ?_
           seq := ?_
           if_ := ?_
           letL := ?_
           newRef := ?_
           newStorage := ?_
           weaken := ?_
           for_ := ?_
           while_ := ?_
           ret := ?_ }
  all_goals
    simp only [Cde.RelFun, stable, expressionAction, statementAction, kernelOperations, Native.Generator.countRange]
    repeat' first
      | with_reducible apply Forward.whileLoop
      | with_reducible apply Forward.initializeCells
      | with_reducible apply Forward.write
      | with_reducible apply Forward.dimension
      | with_reducible apply Forward.readAt
      | with_reducible apply Forward.element
      | opForward
  all_goals
    first
    | exact flatten (env := env) (by assumption)
    | apply_assumption
      all_goals first | exact pure _ | exact fun _ => .error .outOfBounds

end Forward


variable {env : Cde.Dim.Env} {R S : Relation env} {s t : BuildState} {args : List Actual}

theorem Formals.forward (h : Formals env R s args S t)
    (start : R.Assumptions (Forward.stable env)) :
    S.Assumptions (Forward.stable env) ∧ s.code.toList <+: t.code.toList ∧
      s.size ≤ t.size ∧ (t.size = s.size ∨ t.size ≤ 32768 ∧ t.size % 8 = s.size % 8) := by
  induction h with
  | nil => exact ⟨start, List.prefix_refl _, Nat.le_refl _, Or.inl rfl⟩
  | @scalar R S s u t k x v rest a _ ih =>
    obtain ⟨rel, code, size, room⟩ := ih (start.bind (Forward.pure v))
    obtain ⟨r, _, fits, _, rfl⟩ := parameter_ok a
    refine ⟨rel, List.IsPrefix.trans ?_ code, ?_, ?_⟩
    · simp only [spill]
      split <;> simp
    · change s.size + 8 ≤ _ at size
      omega
    · simp only [spill] at room
      omega
  | @array R S s u v t k xs len ptr rest _ a b _ ih =>
    obtain ⟨rel, code, size, room⟩ := ih (start.bind (Forward.pure ptr))
    obtain ⟨r, _, _, _, rfl⟩ := parameter_ok a
    obtain ⟨r', _, fits, _, rfl⟩ := parameter_ok b
    refine ⟨rel, List.IsPrefix.trans ?_ code, ?_, ?_⟩
    · simp [spill, LeanGen.Native.NativeType.bytes]
    · simp only [spill] at size
      omega
    · simp only [spill] at room fits
      omega

theorem Entry.forward_of {r : Cde.Scalar} {v : Except Semantics.Fault r.denote} {ret : Slot}
    (h : Entry env r R s args v ret t) (ctx : R.Assumptions (Forward.stable env)) :
    s.code.toList <+: t.code.toList ∧ s.size ≤ t.size ∧
      (t.size = s.size ∨ t.size ≤ 32768 ∧ t.size % 8 = s.size % 8) := by
  obtain ⟨_, _, _, _, args, derived, _, built⟩ := h.opened
  obtain ⟨ctx, prefixCode, space, room⟩ := args.forward ctx
  have b := Forward.result (derived.interpret Forward.laws ctx) built
  have := b.space
  exact ⟨prefixCode.trans b.code, Nat.le_trans space b.size, by omega⟩

theorem Entry.forward {r : Cde.Scalar} {v : Except Semantics.Fault r.denote} {ret : Slot}
    (h : Entry env r (empty env) s args v ret t) :
    s.code.toList <+: t.code.toList ∧ s.size ≤ t.size ∧
      (t.size = s.size ∨ t.size ≤ 32768 ∧ t.size % 8 = s.size % 8) :=
  h.forward_of ⟨fun h => False.elim h, fun _ => trivial⟩

end Preservation
end LeanGen.AArch64
