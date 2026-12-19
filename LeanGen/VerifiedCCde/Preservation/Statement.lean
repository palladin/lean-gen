import LeanGen.VerifiedCCde.Preservation.Domain

/-! The statement induction for unit commands and scalar returns. All
cases execute the statements from the actual successful builder run. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Suffix ByValue)
open CdeTop.Operations (Derives)
open VerifiedCC.Spike (AByte)

inductive Output : Ty → Prop
  | unit : Output .unit
  | scalar (k : Cde.Scalar) : Output (.scalar k)

def completion {env : Dim.Env} {ρ : Region} (P : Invariant (ρ.denoteIn env)) :
    (t : Ty) → Post (t.denoteIn env × ρ.denoteIn env)
  | .unit => resume (updated P)
  | .scalar k => returned k P
  | _ => fun _ _ _ _ => False

def Statement {env : Dim.Env} (R : Relation env) {ρ : Region} {t : Ty}
    (a : (Source env).Stm ρ t) (b : Stm ρ t) :=
  ∀ ⦃M Γ s u names P⦄, Domain M Γ ρ R s names P → b.run s = .ok ((),u) →
    Span M names s u → Output t →
    Segment M.world (HoldsState env M Γ ρ P) (emitted s u) a
      (completion (env := env) (ρ := ρ) (HoldsState env M Γ ρ P) t)

variable {env : Dim.Env} {R : Relation env} {ρ r : Region} {t : Ty} {M : Session}
    {Γ : Atlas} {s u : Context} {names : List String} {P : Assertion} {f : Store}

theorem Alias.buffer {p q : Place} {n : Dim} {k : Cde.Scalar} {loc : Ref env r t}
    (alias : Alias env Γ loc p) (unique : Distinct Γ) (root : Γ.roots (CdeTop.ArrayScope k n) = some q)
    (same : p.b = q.b) : t = .array n (.scalar k) ∨ t = .scalar k := by
  induction alias with
  | root found =>
    have eq := unique found root same
    cases eq
    exact .inl rfl
  | outer _ _ ih => exact ih same
  | field sel _ _ _ ih => rcases ih same with eq | eq <;> cases eq <;> cases sel
  | element _ _ _ _ ih =>
    rcases ih same with eq | eq
    · cases eq; exact .inr rfl
    · cases eq

theorem Domain.update (h : Domain M Γ ρ R s names P)
    {p : Place} {loc : Ref env r t} (ref : Alias env Γ loc p) (pre : P f) (bs : List AByte)
    (plain : ByValue t) (numeric : ∀ k, t = .scalar k → NumericBytes bs) :
    P (f.updateAt p bs) := by
  obtain ⟨_,q,_,get,same⟩ := ref.origin
  unfold Store.updateAt
  rw [same]
  apply h.writes f pre get
  intro k n eq
  subst_vars
  rcases ref.buffer h.sites.unique get same with array | scalar
  · cases array; cases plain
  · exact numeric k scalar

theorem Statement.unit :
    Statement R (ρ := ρ) (t := .unit) (Source env).unit backend.unit := by
  intro M Γ s u names P dom code _ _
  cases code
  rw [(Appends.refl _).emitted]
  exact Segment.unit

theorem Statement.seq {a b c d} (l : Derives R (.stm ρ .unit) a b)
    (r : Derives R (.stm ρ t) c d) (first : Statement R a b) (last : Statement R c d) :
    Statement R ((Source env).seq a c) (backend.seq b d) := by
  intro M Γ s u names P dom code space res
  change (b.run >>= fun _ => d.run) s = _ at code
  obtain ⟨_,o,yes,no⟩ := bind_ok code
  have left : Growth s o := static l dom.fixed yes
  have right : Growth o u := static r dom.fixed no
  rw [(left.appended.trans right.appended).emitted]
  exact Segment.seq (first dom yes (space.left right) .unit)
    (last (dom.advance left) no (space.right left) res)

theorem Statement.ret [plain : ByValue t] {x a} (arg : Derives R (.exp ρ t) x a) :
    Statement R ((Source env).ret x) (backend.ret a) := by
  intro M Γ s u names P dom code space res
  cases res with
  | unit => cases plain
  | scalar k =>
    change (do emit (.ret (some (← a.run))) : Build Unit) s = _ at code
    obtain ⟨e,d,first,last⟩ := bind_ok code
    intro st f pre tail cont stk
    have val := dom.expression arg first (space.left (Extends.emit last).growth) st
    rw [(val.appended.trans (emit_ok last)).emitted,List.append_assoc]
    refine val.thenRun (g := fun y => .ok (y,st)) pre ?_
    intro y g _ after _ value
    obtain ⟨n,rep,ev⟩ := ScalarValue.evaluates value
    apply Runs.of_exec
    exact exec_nullSeq (.done (ev.ret (Runs.ok ⟨g,n,rep,after,rfl⟩)))

theorem Statement.store [plain : ByValue t] (path : Suffix r ρ)
    {p a x b} (lhs : Derives R (.exp ρ (.ptr t r)) p a)
    (rhs : Derives R (.exp ρ t) x b) :
    Statement R (@Cde.store (Source env) _ _ _ path _ p x) (@Cde.store backend _ _ _ path _ a b) := by
  intro M Γ s u names P dom code space _
  change (do let d ← ofExcept (deref (← a.run)); storeValue t d (← b.run) : Build Unit) s = _ at code
  obtain ⟨ptr,c,left,last⟩ := bind_ok code
  obtain ⟨d,_,project,last⟩ := bind_ok last
  obtain ⟨rfl,hd⟩ := ofExcept_ok project
  obtain ⟨e,o,right,out⟩ := bind_ok last
  obtain ⟨same,write⟩ := storeValue_ok out
  have before : Growth s c := static lhs dom.fixed left
  have after : Growth c o := static rhs dom.fixed right
  have slots := space.left (Extends.emit write).growth
  intro st f pre tail cont stk
  have l := dom.expression lhs left (slots.left after) st
  have second := (dom.advance before).expression rhs right (slots.right before) st
  have args := l.pair (Z := together (fun g => references env Γ M.world r t g ptr)
    (fun g => MeaningOf env Γ M.world t g e)) second Prod.mk fun _ _ _ a b => ⟨a,b⟩
  rw [(args.appended.trans (emit_ok write)).emitted,List.append_assoc]
  let finish := fun v : Ref env r t × t.denoteIn env =>
    Except.ok (ε := Semantics.Fault) ((),(path.location (types := .ofEnv env) v.1).set v.2 st)
  have run := args.thenRun (g := finish) (tail := assign d e :: tail)
    (k := cont) (stk := stk) (Q := fun y => resume (updated (HoldsState env M Γ ρ P)) y (.seq tail cont) stk)
    pre
  suffices Runs M.world ((do return (← p st, ← x st)) >>= finish)
      (fun y => resume (updated (HoldsState env M Γ ρ P)) y (.seq tail cont) stk)
      (f.atStmt .null (.seq (emitted s o ++ assign d e :: tail) cont) stk) by
    change Runs _ (do let loc ← p st; let y ← x st
                      return ((),(path.location (types := .ofEnv env) loc).set y st)) _ _
    cases hp : p st <;> cases hx : x st <;> rw [hp,hx] at this <;> exact this
  apply run
  rintro ⟨loc,y⟩ g _ post _ ⟨⟨q,h,_,addr⟩,value⟩
  obtain ⟨_,eq,place⟩ := addr.dest
  rw [hd] at eq
  cases eq
  apply Runs.of_exec
  refine exec_nullSeq (.done ?_)
  exact (h.borrow path).assign M.lp dom.sites.unique post.2 place plain value same
    fun bs numeric stack => .done ⟨_,rfl,dom.update h post.1 bs plain numeric,stack⟩

end LeanGen.VerifiedCCde.Preservation
