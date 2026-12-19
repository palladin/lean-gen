import LeanGen.Cde.ScalarRepresentation
import LeanGen.VerifiedCCde.Preservation.Arguments
import LeanGen.VerifiedCCde.Preservation.Builder

/-! Interface between the compositional statement proofs and C function execution.
The return value is decoded at its Cde width. The postcondition also receives the
final store, so a caller-owned array can be observed independently of the scalar. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Represents (k : Cde.Scalar) (x : k.denote) (n : Nat) : Prop :=
  n < 2 ^ k.width ∧ k.ofBits n = x

theorem Represents.bits {k : Cde.Scalar} (x : k.denote) : Represents k x (k.toBits x) :=
  ⟨k.toBits_lt x, k.ofBits_toBits x⟩

theorem Represents.word (x : UInt64) : Represents .u64 x x.toNat := by
  rw [← Cde.Scalar.toBits_u64]
  exact bits (k := .u64) x

def returned {σ : Type} (r : Cde.Scalar) (R : Invariant σ) : Post (r.denote × σ) :=
  fun result k stk c => ∃ (f : Store) (n : Nat), Represents r result.1 n ∧ R result.2 f ∧
    c = (.ret (.int n) k f.act stk f.mem, f.log)

variable {σ α : Type} {w : World} {r : Cde.Scalar} {P R : Invariant σ} {e : Expr}
    {code : List Stmt} {run : σ → Except Semantics.Fault (r.denote × σ)}

theorem Segment.ret {v : σ → r.denote}
    (eval : ∀ s f, P s f → ∃ n, Represents r (v s) n ∧ Evaluates w f e n) :
    Segment w P [.ret (some e)] (fun s => .ok (v s, s)) (returned r P) := by
  apply Command.singleton
  intro s f pre k stk
  obtain ⟨n, rep, value⟩ := eval s f pre
  exact value.ret (Runs.ok ⟨f, n, rep, pre, rfl⟩)

/-- An effectful expression executes its prelude before the return expression.
If the prelude fails or diverges the return is never reached. -/
theorem Segment.returning {eval : σ → Except Semantics.Fault r.denote}
    {ready : Invariant (r.denote × σ)}
    (prelude : Segment w P code (fun s => (eval s).map fun v => (v, s)) (resume ready))
    (value : ∀ x f, ready x f → R x.2 f ∧ ∃ n, Represents r x.1 n ∧ Evaluates w f e n) :
    Segment w P (code ++ [.ret (some e)]) (fun s => do return (← eval s, s))
      (returned r R) := by
  intro s f pre tail k stk
  rw [List.append_assoc]
  have h := prelude s f pre (.ret (some e) :: tail) k stk
  cases hx : eval s with
  | error err =>
    cases err <;> simp [hx, Except.map, Runs] at h ⊢ <;> exact h
  | ok x =>
    simp only [hx, Except.map, Runs] at h
    refine h.thenRuns ?_
    rintro _ ⟨d, rfl, hd⟩
    obtain ⟨frame, n, rep, ev⟩ := value _ d hd
    apply Runs.of_exec
    refine exec_nullSeq (.done ?_)
    apply ev.ret
    simp only [hx, Semantics.bind_ok, Semantics.pure_eq_ok]
    apply Reaches.done
    exact ⟨d, n, rep, frame, rfl⟩

/-- Postcondition for a whole function. The local scope is still on the
continuation. The C return rule frees it when control transfers to the caller. -/
def finished (r : Cde.Scalar) (data : α → Store → Prop) (result : α → r.denote)
    (k : Cont) (stk : List Frame) (x : α) (c : Config) : Prop :=
  ∃ (f : Store) (n : Nat) (bs : List Nat), Represents r (result x) n ∧ data x f ∧
    c = (.ret (.int n) (.seq [] (.endBlock bs k)) f.act stk f.mem, f.log)

def BodyRuns (w : World) (body : FunctionBody) (f : Store) (out : Except Semantics.Fault α)
    (r : Cde.Scalar) (result : α → r.denote) (data : α → Store → Prop) : Prop :=
  ∀ k stk, Runs w out (finished r data result k stk) (f.atStmt body.body k stk)

theorem Segment.function {c : Context} {s : σ} {f : Store} {bs : List Nat} {a : Act} {m : Mem}
    (alloc : AllocLocals w.program f.act f.mem c.block.names.toList a m bs)
    (entry : P s ⟨a, m, f.log⟩)
    (body : Segment w P c.block.statements.toList run (returned r R))
    (pack : r.denote × σ → α) (result : α → r.denote) (data : α → Store → Prop)
    (exit : ∀ x f, R x.2 f → result (pack x) = x.1 ∧ data (pack x) f) :
    BodyRuns w (functionBody c) f ((run s).map pack) r result data := by
  intro k stk
  apply Runs.of_exec
  refine exec_block alloc (.done ?_)
  have h := body s _ entry [] (.endBlock bs k) stk
  rw [List.append_nil] at h
  refine h.map ?_
  rintro x _ ⟨d, n, rep, frame, rfl⟩
  obtain ⟨eq, data'⟩ := exit x d frame
  exact ⟨d, n, bs, eq.symm ▸ rep, data', rfl⟩

theorem Segment.scalarFunction {c : Context} {s : σ} {f : Store} {bs : List Nat} {a : Act} {m : Mem}
    (alloc : AllocLocals w.program f.act f.mem c.block.names.toList a m bs)
    (entry : P s ⟨a, m, f.log⟩)
    (body : Segment w P c.block.statements.toList run (returned r R)) :
    BodyRuns w (functionBody c) f ((run s).map Prod.fst) r id (fun _ _ => True) :=
  Segment.function alloc entry body Prod.fst id _ (fun _ _ _ => ⟨rfl, trivial⟩)

end LeanGen.VerifiedCCde.Preservation
