import LeanGen.VerifiedCCde.Preservation.Pure

/-! Composition rules relating the operations used by both Cde interpreters.
A fragment without declarations in its surrounding block can still use nested
blocks, branch, mutate live variables, run loops or return. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Fragment {σ α : Type} (w : World) (P : Invariant σ) (run : σ → Except Semantics.Fault α)
    (gen : Build Unit) (Q : Post α) : Prop :=
  ∀ c d, gen c = .ok ((), d) → d.block.names = c.block.names ∧
    ∃ code, Appends c d code ∧ Segment w P code run Q

variable {σ α : Type} {w : World} {P R : Invariant σ} {Q : Post α}
    {run : σ → Except Semantics.Fault α} {x y : Build Unit} {act : Action σ}

theorem Fragment.mono {P' : Invariant σ} {Q' : Post α}
    (h : Fragment w P run x Q) (pre : ∀ s f, P' s f → P s f)
    (post : ∀ z k stk c, Q z k stk c → Q' z k stk c) : Fragment w P' run x Q' := by
  intro c d built
  obtain ⟨names, code, app, seg⟩ := h c d built
  exact ⟨names, code, app, seg.mono pre post⟩

theorem Fragment.weaken (h : Fragment w P run x Q) (pre : ∀ s f, R s f → P s f) :
    Fragment w R run x Q :=
  h.mono pre (fun _ _ _ _ h => h)

theorem Fragment.seq (first : Fragment w P act x (resume (updated R)))
    (second : Fragment w R run y Q) :
    Fragment w P (fun s => do let (_, t) ← act s; run t) (x *> y) Q := by
  intro c d h
  change (x >>= fun _ => y) c = _ at h
  obtain ⟨⟨⟩, middle, hx, hy⟩ := bind_ok h
  obtain ⟨names, a, ax, left⟩ := first c middle hx
  obtain ⟨more, b, by', right⟩ := second middle d hy
  exact ⟨more.trans names, _, ax.trans by', left.seq right⟩

theorem Fragment.unit : Fragment w P (fun s => .ok ((), s)) (pure ()) (resume (updated P)) := by
  intro c d h
  obtain ⟨_, rfl⟩ := pure_ok h
  exact ⟨rfl, [], .refl _, Segment.unit⟩

theorem Fragment.block {c d : Context} (h : Fragment w P act x (resume (updated R)))
    (built : x (inner c) = .ok ((), d)) : Command w P d.block.stmt act (resume (updated R)) := by
  obtain ⟨names, code, app, body⟩ := h _ _ built
  have eq : d.block.statements.toList = code := app
  intro s f pre k stk
  have alloc : AllocLocals w.program f.act f.mem d.block.names.toList f.act f.mem [] := by
    rw [names]; exact .nil
  apply Runs.of_exec
  refine exec_block alloc (.done ?_)
  rw [eq]
  have work := body s f pre [] (.endBlock [] k) stk
  rw [List.append_nil] at work
  apply Runs.after work
  rintro z _ ⟨g, rfl, post⟩
  exact Reaches.of_exec (exec_nullSeqEnd (exec_nullEnd (.done ⟨g, rfl, post⟩)))

theorem Fragment.ret {r : Cde.Scalar} {eval : σ → Except Semantics.Fault r.denote} {e : Build Expr}
    (value : PureValue P (fun f a => ScalarValue w f a r) eval e) :
    Fragment w P (fun s => do return (← eval s, s))
      (do emit (.ret (some (← e)))) (returned r P) := by
  intro c d h
  obtain ⟨a, lower, val⟩ := value c
  obtain ⟨_, _, he, out⟩ := bind_ok h
  rw [lower] at he
  cases he
  refine ⟨emit_names out, _, emit_ok out, ?_⟩
  apply Command.singleton
  intro s f pre k stk
  obtain ⟨x, eq, hx⟩ := val s f pre
  obtain ⟨n, rep, ev⟩ := hx.evaluates
  simp only [eq, Semantics.bind_ok, Semantics.pure_eq_ok]
  exact ev.ret (Runs.ok ⟨f, n, rep, pre, rfl⟩)

theorem Fragment.while_ {guard : Build Expr} {test : Test σ}
    (cond : PureValue P (Flag w) test guard)
    (body : Fragment w (fun s f => P s f ∧ test s = .ok true) act x (resume (updated P))) :
    Fragment w P (Semantics.whileLoop test act) (loop guard x) (resume (updated P)) := by
  intro c d h
  obtain ⟨e, lower, val⟩ := cond (inner c)
  obtain ⟨p, g, t, hg, ht, names, out⟩ := loop_ok h
  rw [lower] at hg
  cases hg
  refine ⟨names, _, out, Command.singleton ?_⟩
  change Command w P (.while e t.block.stmt) _ _
  apply Command.whileDirect _ (body.block ht)
  intro s f pre
  obtain ⟨v, eq, eval⟩ := val s f pre
  exact ⟨v, eq, eval.evaluates⟩

theorem Fragment.if_ {guard : Build Expr} {test : Test σ} {other : Action σ}
    (cond : PureValue P (Flag w) test guard)
    (yes : Fragment w (fun s f => P s f ∧ test s = .ok true) act x (resume (updated R)))
    (no : Fragment w (fun s f => P s f ∧ test s = .ok false) other y (resume (updated R))) :
    Fragment w P (fun s => do if ← test s then act s else other s)
      (do branch (← guard) x y) (resume (updated R)) := by
  intro c d h
  obtain ⟨p, lower, val⟩ := cond c
  obtain ⟨_, _, hg, more⟩ := bind_ok h
  rw [lower] at hg
  cases hg
  obtain ⟨u, v, hu, hv, names, out⟩ := branch_ok (yes := x) (no := y) more
  refine ⟨names, _, out, Command.singleton ?_⟩
  intro s f pre k stk
  obtain ⟨b, hb, ev⟩ := val s f pre
  apply ev.evaluates.ite
  simp only [hb, Semantics.bind_ok]
  cases b with
  | true => exact yes.block hu s f ⟨pre, hb⟩ k stk
  | false => exact no.block hv s f ⟨pre, hb⟩ k stk

end LeanGen.VerifiedCCde.Preservation
