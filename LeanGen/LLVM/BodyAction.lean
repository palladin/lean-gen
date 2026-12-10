import LeanGen.LLVM.Prologue

set_option autoImplicit false
namespace LeanGen.LLVM
open Lean.IR (VarId FnBody Arg)
open Preservation (StackSlot allocationCode)

/-- A native instruction with its continuing block left open. A join keeps the
continuation in its target and its branch in the declaration body. -/
inductive BindingInstruction where
  | bindVar (x : VarId) (ty : Lean.IR.IRType) (e : Lean.IR.Expr)
  | joinPoint (j : Lean.IR.JoinPointId) (params : Array Lean.IR.Param) (branch : FnBody)

def BindingInstruction.fill : BindingInstruction → FnBody → FnBody
  | .bindVar x ty e, k => .vdecl x ty e k
  | .joinPoint j ps branch, k => .jdecl j ps k branch

def codePrefix (code : List BindingInstruction) (k : FnBody) := code.foldr BindingInstruction.fill k

theorem codePrefix_append (a b : List BindingInstruction) (k : FnBody) :
    codePrefix (a++b) k = codePrefix a (codePrefix b k) := List.foldr_append ..

theorem codePrefix_injective (code : List BindingInstruction) {a b : FnBody}
    (h : codePrefix code a = codePrefix code b) : a = b := by
  induction code with
  | nil => exact h
  | cons instr code ih => cases instr <;> (apply ih; injection h)

/-- Code for expressions and statements preserves the procedure's ABI and only allocates
fresh IDs above the enclosing scope. -/
structure BodyState (before after : BuildState) : Prop where
  owner : after.owner = before.owner
  params : after.params = before.params
  types : after.paramTypes = before.paramTypes
  dims : after.dimensions = before.dimensions
  vars : before.nextVar ≤ after.nextVar
  joins : before.nextJoin ≤ after.nextJoin

  code : ∃ seq, after.instructions = before.instructions ∘ codePrefix seq
  primitive {i : Nat} {op : Prim} : before.primitives[i]? = some op → after.primitives[i]? = some op
  /-- All allocations introduced by this action use distinct fresh registers in emission
  order. Their primitive table entries survive in the finished declaration. -/
  reserved : ∃ slots : List StackSlot,
    after.allocations = before.allocations ∘ allocationCode before.owner slots ∧
    slots.Pairwise (fun a b => a.var.idx < b.var.idx) ∧
    ∀ slot ∈ slots, before.nextVar ≤ slot.var.idx ∧ slot.var.idx < after.nextVar ∧
      after.primitives[slot.operator]? = some (.alloc slot.element slot.count)

namespace BodyState
theorem unchanged {s t : BuildState} (owner : t.owner = s.owner) (params : t.params = s.params)
    (types : t.paramTypes = s.paramTypes) (dims : t.dimensions = s.dimensions)
    (v : s.nextVar ≤ t.nextVar) (j : s.nextJoin ≤ t.nextJoin)
    (table : t.primitives = s.primitives) (slots : t.allocations = s.allocations)
    (code : ∃ seq, t.instructions = s.instructions ∘ codePrefix seq) : BodyState s t :=
  ⟨owner, params, types, dims, v, j, code, fun h => table ▸ h, [], slots, .nil, by simp⟩

theorem refl (s : BuildState) : BodyState s s :=
  unchanged rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl ⟨[], rfl⟩

theorem trans {a b c : BuildState} (first : BodyState a b) (second : BodyState b c) : BodyState a c := by
  obtain ⟨left, ha, sortedA, slotsA⟩ := first.reserved
  obtain ⟨right, hb, sortedB, slotsB⟩ := second.reserved
  refine ⟨second.owner.trans first.owner, second.params.trans first.params, second.types.trans first.types,
    second.dims.trans first.dims, Nat.le_trans first.vars second.vars, Nat.le_trans first.joins second.joins,
    ?_, fun h => second.primitive (first.primitive h), left ++ right, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := first.code
    obtain ⟨y, hy⟩ := second.code
    exact ⟨x ++ y, funext fun k => by rw [hy, hx]; simp [Function.comp_def, codePrefix_append]⟩
  · funext k
    rw [hb, ha, first.owner]
    simp [Function.comp_def, Preservation.allocationCode_append]
  · exact List.pairwise_append.mpr ⟨sortedA, sortedB, fun x hx y hy =>
      Nat.lt_of_lt_of_le (slotsA x hx).2.1 (slotsB y hy).1⟩
  · intro slot h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨lo, hi, op⟩ := slotsA slot h
      exact ⟨lo, Nat.lt_of_lt_of_le hi second.vars, second.primitive op⟩
    · obtain ⟨lo, hi, op⟩ := slotsB slot h
      exact ⟨Nat.le_trans first.vars lo, hi, op⟩

end BodyState

namespace Build
variable {α β : Type}

/-- This predicate concerns the native builder state on successful compilation. -/
def BodyAction (m : Build α) : Prop := ∀ s a t, m.run s = .ok (a,t) → BodyState s t

theorem BodyAction.pure (x : α) : BodyAction (pure x) := by
  intro s a t h
  cases h
  exact .refl _

theorem BodyAction.throw (msg : String) : BodyAction (throw msg : Build α) := by intro s a t h; cases h

theorem BodyAction.bind {m : Build α} {k : α → Build β} (hm : BodyAction m) (hk : ∀ a, BodyAction (k a)) :
    BodyAction (m >>= k) := by
  intro s b t h
  cases ran : m.run s with
  | error e => change (m.run s >>= _) = _ at h; rw [ran] at h; cases h
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    change (m.run s >>= _) = _ at h
    rw [ran] at h
    exact (hm _ _ _ ran).trans (hk _ _ _ _ h)

theorem BodyAction.map {m : Build α} (f : α → β) (hm : BodyAction m) : BodyAction (f <$> m) := by
  intro s b t h
  change (Prod.map f id <$> m.run s) = _ at h
  cases ran : m.run s with
  | error e => rw [ran] at h; cases h
  | ok pair => obtain ⟨a, mid⟩ := pair; rw [ran] at h; cases h; exact hm s a mid ran

theorem BodyAction.get : BodyAction (get : Build BuildState) := by intro s a t h; cases h; exact .refl _

theorem BodyAction.modifyGet (f : BuildState → α × BuildState) (kept : ∀ s, BodyState s (f s).2) :
    BodyAction (modifyGet f) := by
  intro s a t h
  change Except.ok (f s) = Except.ok (a,t) at h
  have state := congrArg Prod.snd (Except.ok.inj h)
  change (f s).2 = t at state
  rw [← state]
  exact kept s

private theorem BodyAction.modify (f : BuildState → BuildState) (kept : ∀ s, BodyState s (f s)) :
    BodyAction (modify f) := BodyAction.modifyGet (fun s => ((), f s)) kept

theorem BodyAction.freshVar : BodyAction freshVar :=
  .modifyGet _ fun _ => .unchanged rfl rfl rfl rfl (Nat.le_succ _) (Nat.le_refl _) rfl rfl ⟨[], rfl⟩

theorem BodyAction.freshJoin : BodyAction freshJoin :=
  .modifyGet _ fun _ => .unchanged rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_succ _) rfl rfl ⟨[], rfl⟩

private theorem BodyAction.append (instr : BindingInstruction) : BodyAction (append instr.fill) :=
  .modify _ fun _ => .unchanged rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl ⟨[instr], rfl⟩

private theorem BodyAction.expression (t : NativeType) (e : Lean.IR.Expr) : BodyAction (expression t e) :=
  .bind .freshVar fun _ => .bind (.append (.bindVar _ _ _)) fun _ => .pure _

theorem BodyAction.literal (t : NativeType) (n : Nat) : BodyAction (literal t n) := .expression _ _

theorem BodyAction.call (name : Lean.Name) (signature : Signature) (args : Array VarId) :
    BodyAction (call name signature args) :=
  .bind (.modify _ fun _ => .unchanged rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl ⟨[], rfl⟩)
    fun _ => .expression _ _

theorem BodyAction.primitive (op : Prim) (args : Array VarId)
    (arity : ∀ t n, op = .alloc t n → args = #[] := by intros _ _ h; first | rfl | cases h) :
    BodyAction (primitive op args) := by
  intro s id t run
  have keep {i : Nat} {old : Prim} (h : s.primitives[i]? = some old) :
      (s.primitives.push op)[i]? = some old := by
    obtain ⟨hi, atIndex⟩ := Array.getElem?_eq_some_iff.mp h
    rw [Array.getElem?_push_lt hi, atIndex]
  cases op <;> (cases run; refine ⟨rfl,rfl,rfl,rfl,Nat.le_succ _,Nat.le_refl _,?_,keep,?_⟩)
  all_goals first
    | exact ⟨[], rfl⟩
    | exact ⟨[.bindVar _ _ _], rfl⟩
    | exact ⟨[], rfl, .nil, by simp⟩
    | (rename_i element count
       have empty := arity element count rfl
       subst args
       refine ⟨[⟨⟨s.nextVar⟩, s.primitives.size, element, count⟩], by rfl', by simp, ?_⟩
       intro v hv
       rw [List.mem_singleton] at hv
       subst v
       exact ⟨Nat.le_refl _, Nat.lt_succ_self _, Array.getElem?_push_size⟩)

private theorem BodyAction.block {m : Build FnBody} (hm : BodyAction m) : BodyAction (block m) := by
  intro s x t run
  let inner := {s with instructions := id}
  change (m.run inner >>= fun (v, finish) => .ok (finish.instructions v, {finish with instructions := s.instructions})) = _ at run
  cases h : m.run inner with
  | error msg => rw [h] at run; cases run
  | ok pair =>
    obtain ⟨term, finish⟩ := pair
    rw [h] at run
    cases run
    have body := hm _ _ _ h
    exact ⟨body.owner,body.params,body.types,body.dims,body.vars,body.joins,⟨[], rfl⟩,
      body.primitive,body.reserved⟩

theorem BodyAction.choose (ty : NativeType) (v : VarId) {left right : Build VarId}
    (yes : BodyAction left) (no : BodyAction right) : BodyAction (choose ty v left right) :=
  .bind .freshJoin fun _ => .bind .freshVar fun _ =>
    .bind (.block (.bind yes fun _ => .pure _)) fun _ =>
    .bind (.block (.bind no fun _ => .pure _)) fun _ => .bind (.append (.joinPoint _ _ _)) fun _ => .pure _

theorem BodyAction.ifThenElse (v : VarId) {left right : Build Unit} (yes : BodyAction left) (no : BodyAction right) :
    BodyAction (ifThenElse v left right) :=
  .bind .freshJoin fun _ => .bind (.block (.bind yes fun _ => .pure _)) fun _ =>
    .bind (.block (.bind no fun _ => .pure _)) fun _ => .append (.joinPoint _ _ _)

theorem BodyAction.check (v : VarId) : BodyAction (check v) :=
  .bind .freshJoin fun _ => .bind (.block (.bind (.primitive _ _) fun _ => .pure _)) fun _ => .append (.joinPoint _ _ _)

theorem BodyAction.loop (initial : Option VarId) {test : Option VarId → Build VarId} {body : Option VarId → Build (Option VarId)}
    (guard : ∀ i, BodyAction (test i)) (step : ∀ i, BodyAction (body i)) : BodyAction (loop initial test body) := by
  unfold Build.loop
  apply BodyAction.bind .freshJoin; intro exitId
  apply BodyAction.bind .freshJoin; intro header
  apply BodyAction.bind
  · cases initial with
    | none => exact .pure _
    | some v => exact .bind .freshVar fun _ => .pure _
  · intro idx
    apply BodyAction.bind _ fun _ => .append (.joinPoint _ _ _)
    apply BodyAction.block
    exact .bind (guard idx) fun _ => .bind (.block (.bind (step idx) fun _ => .pure _)) fun _ => .pure _

theorem BodyAction.foldlM (items : List α) (start : β) {f : β → α → Build β} (item : ∀ b x, BodyAction (f b x)) :
    BodyAction (items.foldlM f start) := by
  induction items generalizing start with
  | nil => exact .pure _
  | cons a rest ih => exact .bind (item start a) ih

theorem BodyAction.vector {n : Nat} {f : Fin n → Build α} (each : ∀ i, BodyAction (f i)) : BodyAction (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact .pure _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    exact .bind (ih (fun i => each i.castSucc)) fun _ => .bind (each _) fun _ => .pure _

theorem BodyAction.forIn (items : Array α) (start : β) {f : α → β → Build (ForInStep β)} (each : ∀ x b, BodyAction (f x b)) :
    BodyAction (ForIn.forIn items start f) := by
  rw [← Array.forIn_toList]
  generalize items.toList = xs
  induction xs generalizing start with
  | nil => exact .pure _
  | cons a rest ih =>
    rw [List.forIn_cons]
    apply BodyAction.bind (each a start)
    intro step
    cases step with
    | done => exact .pure _
    | yield => exact ih _

end Build
end LeanGen.LLVM
