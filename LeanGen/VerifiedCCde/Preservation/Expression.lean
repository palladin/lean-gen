import LeanGen.VerifiedCCde.Preservation.Statements

/-! Composition below the level of a C expression statement. In particular a
conditional or pointer load can itself be an operand. The semantics can reduce
either operand first and interleave steps inside nested expressions. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

/-- An elementary reduction at any position permitted by the C semantics. -/
def Move (X : Ctx) (m : Mem) (e r : RExpr) (m' : Mem) : Prop :=
  ∃ focus result, Plug e focus result r ∧ Red X focus m result m'

/-- Every evaluated subexpression reads only, and the next redex cannot issue
an external action, fail its side conditions, or escape the ordinary rules. -/
structure Quiet (X : Ctx) (m : Mem) (e : RExpr) : Prop where
  reads : Reads e.touched
  noStore : ∀ st y, e ≠ .pend st y
  safe : ∀ r x t, Plug e r x t → Inert X.L X.act m r

/-- A finite read-only computation, universal over evaluation order. The
terminal predicate records the value or location and can inspect the footprint. -/
inductive Settles (X : Ctx) (m : Mem) (Q : RExpr → Prop) : RExpr → Prop where
  | done {e} : Quiet X m e → e.done.isSome → Q e → Settles X m Q e
  | step {e} : Quiet X m e → e.done = none → (∃ r, Move X m e r m) →
      (∀ r m', Move X m e r m' → m' = m) →
      (∀ r, Move X m e r m → Settles X m Q r) → Settles X m Q e

def isValue (v : Val) (r : RExpr) : Prop := ∃ fp, r = .val v fp
def isLocation (p : Ptr) (r : RExpr) : Prop := ∃ fp, r = .loc p fp

variable {X : Ctx} {m m' : Mem} {e r t x : RExpr} {Q R : RExpr → Prop}

theorem Settles.quiet (h : Settles X m Q e) : Quiet X m e := by
  cases h <;> assumption

theorem Settles.result (h : Settles X m Q e) (done : e.done.isSome) : Q e := by
  cases h with
  | done _ _ h => exact h
  | step _ active => simp [active] at done

theorem Settles.mono (h : Settles X m Q e) (post : ∀ r, Q r → R r) : Settles X m R e := by
  induction h with
  | done quiet val h => exact .done quiet val (post _ h)
  | step quiet active progress stable next ih =>
    exact .step quiet active progress stable ih

private theorem reads_member {kids : List RExpr} (h : Reads (touchedList kids)) (mem : r ∈ kids) :
    Reads r.touched := by
  induction kids with
  | nil => contradiction
  | cons k ks ih =>
    rw [touchedList] at h
    rcases List.mem_cons.mp mem with rfl | sub
    · exact fun t ht => h t (List.mem_append_left _ ht)
    · exact ih (fun t ht => h t (List.mem_append_right _ ht)) sub

theorem reads_focus (h : Reads e.touched) (hp : Plug e r x t) : Reads r.touched := by
  induction hp with
  | here => exact h
  | kid mem _ ih =>
    rw [RExpr.touched] at h
    exact ih (reads_member h (List.mem_of_getElem? mem))
  | seqd _ ih =>
    rw [RExpr.touched] at h
    exact ih (fun t ht => h t (List.mem_append_right _ ht))
  | pend _ ih => rw [RExpr.touched] at h; exact ih h

theorem reads_noConflict (h : Reads e.touched) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, _, _, hp, hc⟩
  have reads := reads_focus h hp
  rw [RExpr.touched] at reads
  obtain ⟨_, _, _, _, _, l, r, conflict⟩ := hc.of_unseq
  exact conflict_reads (reads_member reads (List.mem_of_getElem? l))
    (reads_member reads (List.mem_of_getElem? r)) conflict

theorem plug_of_return (h : PlugRet e r x t) : ∃ t', Plug e r x t' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid mem _ ih => exact ⟨_, .kid mem ih.choose_spec⟩
  | seqd _ ih => exact ⟨_, .seqd ih.choose_spec⟩
  | pend _ ih => exact ⟨_, .pend ih.choose_spec⟩

theorem Quiet.safeRet (h : Quiet X m e) (r x t : RExpr) (hp : PlugRet e r x t) :
    Inert X.L X.act m r :=
  h.safe _ _ _ (plug_of_return hp).choose_spec

theorem Quiet.step {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont} {stk : List Frame}
    (h : Quiet X m e) (mv : Move X m e r m') :
    Step X.L E log (.expr e c k X.act stk m) none (.expr r c k X.act stk m') := by
  obtain ⟨p, y, hp, red⟩ := mv
  refine .exprStep (reads_noConflict h.reads) ?_ red
  unfold PlugRed
  simp only [(h.safe _ _ _ hp).notBuiltin, Bool.false_eq_true, ↓reduceIte]
  exact hp

theorem Settles.exec {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont} {stk : List Frame}
    (h : Settles X m Q e) (hc : NotAsm c) :
    Exec X.L E log (fun s => ∃ r, Q r ∧ s = .expr r c k X.act stk m)
      (.expr e c k X.act stk m) := by
  induction h with
  | done _ _ val => exact .done ⟨_, val, rfl⟩
  | step quiet active progress stable next ih =>
    obtain ⟨_, move⟩ := progress
    refine .step ⟨_, quiet.step move⟩ ?_ ?_
    · intro l s step
      exact (step_inert quiet.safe quiet.safeRet (reads_noConflict quiet.reads) active hc step).1
    · intro s step
      obtain ⟨_, p, y, r, m', hp, red, rfl⟩ :=
        step_inert quiet.safe quiet.safeRet (reads_noConflict quiet.reads) active hc step
      have mv : Move _ _ _ _ _ := ⟨p, y, hp, red⟩
      obtain rfl := stable r m' mv
      exact ih _ mv

theorem Settles.ofPE {a : Expr} (pe : PE X m a e)
    (post : ∀ t, PE X m a t → t.done.isSome → Q t) : Settles X m Q e := by
  revert pe
  induction hw : W e using Nat.strongRecOn generalizing e with
  | ind _ ih =>
    intro pe
    have quiet : Quiet X m e := by
      refine ⟨pe.reads, ?_, ?_⟩
      · intro st y eq; subst e; cases pe
      intro r x t hp
      obtain ⟨e₀, safe, _⟩ := plug_PE hp pe
      exact safe.inert
    cases hd : e.done with
    | some fp =>
      exact .done quiet (by simp [hd]) (post _ pe (by simp [hd]))
    | none =>
      obtain ⟨p, y, r, hp, _, red⟩ := exists_red pe hd
      refine .step quiet hd ⟨r, p, y, hp, red⟩ ?_ ?_
      · rintro r m' ⟨focus, result, plug, move⟩
        obtain ⟨_, good, _⟩ := plug_PE plug pe
        exact (red_PE good move).1
      rintro r ⟨focus, result, plug, move⟩
      obtain ⟨_, good, back⟩ := plug_PE plug pe
      obtain ⟨_, stable, less⟩ := red_PE good move
      exact ih _ (hw ▸ plug_W plug less) (e := r) rfl (back stable)

theorem Settles.pure {a : Expr} {z : Int} (val : pureVal X m a = some z) :
    Settles X m (isValue (.int z)) (.src a) := by
  have some : (pureVal X m a).isSome := by simp [val]
  refine ofPE (.src (.inl some)) ?_
  intro r pe done
  obtain ⟨_, _, eq, _, rfl⟩ := pe.done_val done some
  rw [val] at eq
  cases eq
  exact ⟨_, rfl⟩

theorem Settles.localVar {v : LocalVar} {b : Nat} (bound : X.act.locals v.name = some b) :
    Settles X m (fun r => r = .loc (.blk b 0) []) (.src (varExpr v)) := by
  have ref : refBlock X (.local v.name) = some b := bound
  refine ofPE (a := varExpr v) (.src (.inr ⟨_, _, _, rfl, by simp [ref]⟩)) ?_
  intro r pe done
  obtain ⟨_, eq, rfl⟩ := pe.var_done done
  rw [ref] at eq
  cases eq
  rfl

abbrev Computes (w : World) (f : Store) (a : Expr) (x : Int) :=
  Settles ⟨w.program, f.act⟩ f.mem (isValue (.int x)) (.src a)

theorem Settles.evaluates {w : World} {f : Store} {a : Expr} {x : Int}
    (h : Settles ⟨w.program, f.act⟩ f.mem (isValue (.int x)) (.src a)) :
    Evaluates w f a x := by
  intro c k stk hc
  refine (h.exec hc).mono ?_
  rintro s ⟨_, ⟨fp, rfl⟩, rfl⟩
  exact ⟨fp, rfl⟩

end LeanGen.VerifiedCCde.Preservation
