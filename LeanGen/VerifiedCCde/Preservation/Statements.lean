import LeanGen.VerifiedCCde.Preservation.Loops
import LeanGen.VerifiedCCde.Build
import VerifiedCCLogic.Rules

/-! Composition rules for the statements appended by the Cde builder.
A segment may be followed by arbitrary code. It runs in the caller's current
C activation, with its continuation, stack and trace left explicit. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Semantics (Fault)

structure Store where
  act : Act
  mem : Mem
  log : List Event

abbrev Invariant (σ : Type) := σ → Store → Prop
abbrev Post (α : Type) := α → Cont → List Frame → Config → Prop

def Store.atStmt (f : Store) (stmt : Stmt) (k : Cont) (stk : List Frame) : Config :=
  (.stmt stmt k f.act stk f.mem, f.log)

def Store.release (f : Store) (bs : List Nat) : Store :=
  { f with mem := f.mem.freeAll bs }

def atStatement {σ : Type} (P : Invariant σ) (s : σ) (stmt : Stmt) (k : Cont) (stk : List Frame)
    (c : Config) : Prop :=
  ∃ f, c = f.atStmt stmt k stk ∧ P s f

/-- After a fragment that falls through, the pending statement is null. -/
def resume {α : Type} (P : Invariant α) : Post α :=
  fun x k stk => atStatement P x .null k stk

def updated {σ : Type} (P : Invariant σ) : Invariant (Unit × σ) :=
  fun x => P x.2

def Command {σ α : Type} (w : World) (P : Invariant σ) (code : Stmt)
    (run : σ → Except Fault α) (Q : Post α) : Prop :=
  ∀ s f, P s f → ∀ k stk, Runs w (run s) (fun x => Q x k stk) (f.atStmt code k stk)

/-- Work inside a list of statements. Local names have already been allocated
when the block was entered, even if an initializer occurs later. -/
def Segment {σ α : Type} (w : World) (P : Invariant σ) (code : List Stmt)
    (run : σ → Except Fault α) (Q : Post α) : Prop :=
  ∀ s f, P s f → ∀ tail k stk, Runs w (run s) (fun x => Q x (.seq tail k) stk)
    (f.atStmt .null (.seq (code ++ tail) k) stk)

variable {σ α β : Type} {w : World} {P : Invariant σ} {Q : Post α}
    {code : List Stmt} {stmt : Stmt} {run : σ → Except Fault α}

theorem Command.singleton (h : Command w P stmt run Q) : Segment w P [stmt] run Q := by
  intro s f pre tail k stk
  exact Runs.of_exec (exec_nullSeq (.done (h s f pre (.seq tail k) stk)))

theorem Segment.nil (out : σ → α) (h : ∀ s f, P s f → ∀ k stk, Q (out s) k stk (f.atStmt .null k stk)) :
    Segment w P [] (fun s => .ok (out s)) Q := by
  intro s f pre tail k stk
  exact Runs.ok (h s f pre (.seq tail k) stk)

theorem Segment.unit : Segment w P [] (fun s => .ok ((), s)) (resume (updated P)) :=
  Segment.nil _ fun _ f pre _ _ => ⟨f, rfl, pre⟩

theorem Segment.bind {I : Invariant α} {more : List Stmt} {g : α → Except Fault β} {R : Post β}
    (h : Segment w P code run (resume I)) (k : Segment w I more g R) :
    Segment w P (code ++ more) (fun s => run s >>= g) R := by
  intro s f pre rest cont stk
  rw [List.append_assoc]
  refine (h s f pre (more ++ rest) cont stk).bind ?_
  rintro x _ ⟨d, rfl, hd⟩
  exact k x d hd rest cont stk

theorem Segment.mono {P' : Invariant σ} {Q' : Post α}
    (h : Segment w P code run Q) (pre : ∀ s f, P' s f → P s f)
    (post : ∀ x k stk c, Q x k stk c → Q' x k stk c) : Segment w P' code run Q' :=
  fun s f hs rest k stk => (h s f (pre _ _ hs) rest k stk).mono fun x c hx => post x _ _ c hx

theorem Segment.seq {I : Invariant σ} {first : Action σ} {more : List Stmt}
    (h : Segment w P code first (resume (updated I))) (k : Segment w I more run Q) :
    Segment w P (code ++ more) (fun s => do let (_, next) ← first s; run next) Q :=
  Segment.bind (more := more) (R := Q) (g := fun x : Unit × σ => run x.2) h (fun x => k x.2)

/-- The pure expression returned by a builder is used after its statement prelude. -/
def Evaluates (w : World) (f : Store) (e : Expr) (x : Int) : Prop :=
  ∀ ec k stk, NotAsm ec →
    Exec w.program w.environment f.log
      (fun state => ∃ fp, state = .expr (.val (.int x) fp) ec k f.act stk f.mem)
      (.expr (.src e) ec k f.act stk f.mem)

variable {f : Store} {e : Expr} {x : Int} {out : Except Fault α} {post : α → Config → Prop}
    {k : Cont} {stk : List Frame}

theorem Evaluates.pure (h : pureVal ⟨w.program, f.act⟩ f.mem e = some x) :
    Evaluates w f e x := by
  intro ec k stk hc
  refine (exec_pure (log := f.log) hc (by simp [h])).mono ?_
  rintro _ ⟨v, fp, hv, _, rfl⟩
  rw [h] at hv
  cases hv
  exact ⟨fp, rfl⟩

def flagValue (b : Bool) : Int := if b then 1 else 0

theorem Evaluates.boolean (b : Bool) : Evaluates w f (VerifiedCCde.boolean b) (flagValue b) := by
  apply Evaluates.pure
  cases b <;> unfold VerifiedCCde.boolean value <;> rw [pureVal] <;> rfl

theorem Evaluates.ite {yes no : Stmt} {b : Bool} (h : Evaluates w f e (flagValue b))
    (next : Runs w out post (f.atStmt (if b then yes else no) k stk)) :
    Runs w out post (f.atStmt (.ite e yes no) k stk) := by
  apply Runs.of_exec
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (h _ _ _ notAsm_ite).bind ?_
  rintro _ ⟨fp, rfl⟩
  apply only_iteV.exec
  exact .done (by cases b <;> simpa [flagValue, Store.atStmt] using next)

theorem Evaluates.whileTest {body : Stmt} {b : Bool} (h : Evaluates w f e (flagValue b))
    (next : Runs w out post (if b then f.atStmt body (.loopWhile e body k) stk
      else f.atStmt .null k stk)) :
    Runs w out post (f.atStmt (.while e body) k stk) := by
  apply Runs.of_exec
  refine only_whileS.exec ((h _ _ _ notAsm_whileCond).bind ?_)
  rintro _ ⟨fp, rfl⟩
  apply only_whileV.exec
  exact .done (by cases b <;> simpa [flagValue, Store.atStmt] using next)

theorem Evaluates.ret (h : Evaluates w f e x)
    (next : Runs w out post (.ret (.int x) k f.act stk f.mem, f.log)) :
    Runs w out post (f.atStmt (.ret (some e)) k stk) := by
  apply Runs.of_exec
  refine only_retSome.exec ((h _ _ _ notAsm_ret).bind ?_)
  rintro _ ⟨fp, rfl⟩
  exact only_retV.exec (.done next)

/-- The expression and both arms can have different storage invariants. -/
theorem Command.branch {b : σ → Bool} {yes no : Stmt}
    {y n : σ → Except Fault α}
    (test : ∀ s f, P s f → Evaluates w f e (flagValue (b s)))
    (ht : Command w (fun s f => P s f ∧ b s = true) yes y Q)
    (hf : Command w (fun s f => P s f ∧ b s = false) no n Q) :
    Command w P (.ite e yes no) (fun s => if b s then y s else n s) Q := by
  intro s f pre k stk
  dsimp only
  apply (test s f pre).ite
  cases hb : b s with
  | false => exact hf s f ⟨pre, hb⟩ k stk
  | true => exact ht s f ⟨pre, hb⟩ k stk

/-- Block allocation is a concrete C premise, independent of the program's result.
Free precisely the block identifiers allocated on entry. -/
theorem Command.block {R : Invariant α} {b : Block}
    (inside : List Nat → Invariant σ)
    (entry : ∀ s f, P s f → ∃ a m bs,
      AllocLocals w.program f.act f.mem b.names.toList a m bs ∧ inside bs s ⟨a, m, f.log⟩)
    (body : ∀ bs, Segment w (inside bs) b.statements.toList run
      (resume fun x f => R x (f.release bs))) :
    Command w P b.stmt run (resume R) := by
  intro s f pre k stk
  obtain ⟨a, m, bs, alloc, inner⟩ := entry s f pre
  apply Runs.of_exec
  apply exec_block alloc
  apply Exec.done
  have work := body bs s _ inner [] (.endBlock bs k) stk
  rw [List.append_nil] at work
  apply Runs.after work
  rintro x _ ⟨d, rfl, hd⟩
  exact Runs.of_exec (exec_nullSeqEnd (exec_nullEnd (.done (Runs.ok ⟨d.release bs, rfl, hd⟩))))

end LeanGen.VerifiedCCde.Preservation
