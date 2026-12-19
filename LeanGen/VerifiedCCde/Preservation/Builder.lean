import LeanGen.VerifiedCCde.Preservation.Counted

/-! Read statements back from a successful run of the actual C builder. A capture
owns its names and code, and keeps any new types and function-wide declarations. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast

variable {α β : Type} {s t u : Context} {v : α} {x : Build α} {y : α → Build β}
    {a b : List Stmt} {stmt : Stmt}

def Appends (s t : Context) (a : List Stmt) : Prop :=
  t.block.statements.toList = s.block.statements.toList ++ a

theorem Appends.refl (s : Context) : Appends s s [] := by simp [Appends]

theorem Appends.trans (h : Appends s t a) (k : Appends t u b) : Appends s u (a ++ b) := by
  unfold Appends at *
  rw [k, h, List.append_assoc]

theorem Appends.unique (h : Appends s t a) (k : Appends s t b) : a = b :=
  List.append_cancel_left ((Eq.symm h).trans k)

theorem bind_ok {z : β} (h : (x >>= y) s = .ok (z, t)) :
    ∃ r d, x s = .ok (r, d) ∧ y r d = .ok (z, t) := by
  simp only [StateT.bind, bind] at h
  cases hx : x s with
  | error err => simp [hx, Except.bind] at h
  | ok pair =>
    obtain ⟨r, d⟩ := pair
    exact ⟨r, d, rfl, by simpa [hx, Except.bind] using h⟩

theorem pure_ok {a : α} (h : (pure a : Build α) s = .ok (v, t)) : a = v ∧ s = t := by
  change Except.ok (a, s) = Except.ok (v, t) at h
  exact Prod.mk.inj (Except.ok.inj h)

theorem emit_ok (h : emit stmt s = .ok ((), t)) : Appends s t [stmt] := by
  change Except.ok ((), { s with block.statements := s.block.statements.push stmt }) = _ at h
  cases h
  simp [Appends]

def inner (s : Context) : Context := { s with block := {} }
def restored (s t : Context) : Context := { t with block := s.block }

theorem capture_ok {b : Block} (h : capture x s = .ok ((v, b), t)) :
    ∃ d, x (inner s) = .ok (v, d) ∧ b = d.block ∧ t = restored s d := by
  change (x (inner s) >>= fun r => Except.ok ((r.1, r.2.block), restored s r.2)) = _ at h
  cases hx : x (inner s) with
  | error err => simp [hx, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨r, d⟩ := pair
    rw [hx] at h
    change Except.ok ((r, d.block), restored s d) = _ at h
    cases h
    exact ⟨d, rfl, rfl, rfl⟩

def localVar (s : Context) (ty : QualType) (a : Nat) (addr : Bool) : LocalVar :=
  { name := s!"v{s.locals.size}", type := ty, align := a, loc, notRegisterable := addr }

def declared (s : Context) (v : LocalVar) (steps : Array InitStep) : Context :=
  { s with locals := s.locals.push v, block := {
    names := s.block.names.push v.name
    statements := s.block.statements.push (.init v.name steps) } }

theorem declare_ok {ty : QualType} {steps : Array InitStep} {addr : Bool} {e : Expr}
    (h : declare ty steps addr s = .ok (e, t)) :
    ∃ a, alignment ty s = .ok (a, s) ∧ e = varExpr (localVar s ty a addr) ∧
      t = declared s (localVar s ty a addr) steps := by
  change (alignment ty s >>= fun pair =>
    let v := localVar s ty pair.1 addr
    Except.ok (varExpr v, declared pair.2 v steps)) = _ at h
  cases ha : alignment ty s with
  | error err => simp [ha, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨a, d⟩ := pair
    have same : d = s := by
      have get_s : (get : Build Context) s = .ok (s, s) := rfl
      simp only [alignment, StateT.bind, bind, get_s, Except.bind] at ha
      cases hh : LeanCFrontend.Check.alignOfTy .x86_64_linux (program #[] s.composites) ty.ty <;>
        simp only [hh] at ha <;> cases ha
      rfl
    subst d
    rw [ha] at h
    cases h
    exact ⟨a, rfl, rfl, rfl⟩

theorem Appends.init (s : Context) (v : LocalVar) (steps : Array InitStep) :
    Appends s (declared s v steps) [.init v.name steps] := by
  simp [Appends, declared]

theorem snapshot_ok {a e : Expr} (h : snapshot a s = .ok (e, t)) :
    ∃ n, alignment a.ty s = .ok (n, s) ∧ e = read (varExpr (localVar s a.ty n false)) ∧
      t = declared s (localVar s a.ty n false) #[.store #[] a] := by
  unfold snapshot at h
  obtain ⟨i, d, init, ret⟩ := bind_ok h
  obtain ⟨n, al, rfl, rfl⟩ := declare_ok init
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  exact ⟨n, al, rfl, rfl⟩

theorem emit_names {s t : Context} {stmt : Stmt} (h : emit stmt s = .ok ((), t)) :
    t.block.names = s.block.names := by
  cases h
  rfl

theorem branch_ok {p : Expr} {yes no : Build Unit} (h : branch p yes no s = .ok ((), t)) :
    ∃ d e, yes (inner s) = .ok ((), d) ∧ no (inner d) = .ok ((), e) ∧
      t.block.names = s.block.names ∧ Appends s t [.ite p d.block.stmt e.block.stmt] := by
  unfold branch at h
  obtain ⟨⟨⟨⟩, _⟩, _, hy, rest⟩ := bind_ok h
  obtain ⟨d, yd, rfl, rfl⟩ := capture_ok hy
  obtain ⟨⟨⟨⟩, _⟩, _, hn, out⟩ := bind_ok rest
  obtain ⟨e, ne, rfl, rfl⟩ := capture_ok hn
  have hn := emit_names out
  exact ⟨d, e, yd, ne, hn, emit_ok (s := restored (restored s d) e) out⟩

def whileStmt (g : Block) (p : Expr) (b : Block) : Stmt :=
  if g.statements.isEmpty then .while p b.stmt
  else .while (boolean true) (guardedBody g p b.stmt)

theorem loop_ok {guard : Build Expr} {body : Build Unit} (h : loop guard body s = .ok ((), t)) :
    ∃ p g d, guard (inner s) = .ok (p, g) ∧ body (inner g) = .ok ((), d) ∧
      t.block.names = s.block.names ∧ Appends s t [whileStmt g.block p d.block] := by
  unfold loop at h
  obtain ⟨⟨p, _⟩, _, test, rest⟩ := bind_ok h
  obtain ⟨g, hg, rfl, rfl⟩ := capture_ok test
  obtain ⟨⟨⟨⟩, _⟩, _, step, out⟩ := bind_ok rest
  obtain ⟨d, hd, rfl, rfl⟩ := capture_ok step
  refine ⟨p, g, d, hg, hd, ?_⟩
  unfold whileStmt
  split <;> rename_i cond <;> simp only [cond, Bool.false_eq_true, ↓reduceIte] at out <;>
    exact ⟨emit_names (s := restored (restored s g) d) out, emit_ok (s := restored (restored s g) d) out⟩

def withIncrement (b : Block) (i : Expr) : Block :=
  { b with statements := b.statements.push (increment i) }

def initialized (s : Context) (v : LocalVar) (e : Expr) :=
  declared s v #[.store #[] e]

/-- Recover both endpoint computations in evaluation order and the exact code
appended to the body. The cursor is initialized before the upper bound is read. -/
theorem counted_ok {lo hi : Build Expr} {body : Expr → Build Unit}
    (h : counted lo hi body s = .ok ((), t)) :
    ∃ a c l b d r e,
      let i := localVar c word l false
      let stop := localVar d b.ty r false
      let start := initialized d stop b
      lo s = .ok (a, c) ∧ alignment word c = .ok (l,c) ∧
        hi (initialized c i a) = .ok (b, d) ∧ alignment b.ty d = .ok (r,d) ∧
        body (read (varExpr i)) (inner start) = .ok ((), e) ∧
        emit (.while (cmp .lt (read (varExpr i)) (read (varExpr stop)))
          (withIncrement e.block (varExpr i)).stmt) (restored start e) = .ok ((),t) := by
  unfold counted at h
  obtain ⟨a, c, lower, rest⟩ := bind_ok h
  obtain ⟨_, _, init, rest⟩ := bind_ok rest
  obtain ⟨l, al, rfl, rfl⟩ := declare_ok init
  obtain ⟨b, d, upper, rest⟩ := bind_ok rest
  obtain ⟨_, _, snap, rest⟩ := bind_ok rest
  obtain ⟨r, ar, rfl, rfl⟩ := snapshot_ok snap
  obtain ⟨⟨⟨⟩, _⟩, _, cap, out⟩ := bind_ok rest
  obtain ⟨_, code, rfl, rfl⟩ := capture_ok cap
  obtain ⟨⟨⟩, e, step, inc⟩ := bind_ok code
  change Except.ok ((), { e with block.statements := e.block.statements.push _ }) = _ at inc
  cases inc
  exact ⟨a, c, l, b, d, r, e, lower, al, upper, ar, step, out⟩

end LeanGen.VerifiedCCde.Preservation
