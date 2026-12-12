import LeanGen.Kraken.Preservation.Values

/-! Interpretation of open final terms inside a linked activation. A
statement may change the represented source stack. An expression must
preserve every word allocated before its code was built. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}


theorem Earlier.mono {v : Slot} (h : Earlier s v) (e : s.size ≤ u.size) : Earlier u v := by
  cases v with
  | literal => trivial
  | _ => exact Nat.lt_of_lt_of_le h e

theorem Placed.before (p : Placed g u) (e : Extends s u) : Placed g s :=
  ⟨p.1.before e, Nat.le_trans e.size p.2⟩

theorem Scope.advance (ctx : Scope g R s) (e : Extends s u) : Scope g R u where
  aligned := by have := ctx.aligned; have := e.space; omega
  allocated h := (ctx.allocated h).imp_left (fun h => Nat.lt_of_lt_of_le h e.size)
  vars h := by
    obtain ⟨v, eq, old⟩ := ctx.vars h
    exact ⟨v, eq, old.mono e.size⟩
  dims h := by rw [e.dims] at h; exact (ctx.dims h).mono e.size
  linked := ctx.linked

theorem Scope.bind {x : t.denoteIn env} {v : Slot}
    (ctx : Scope g R s) (earlier : Earlier s v) :
    Scope g (R.bind (σ := σ) (t := t) (fun _ => .ok x) (operand v)) s where
  aligned := ctx.aligned
  allocated := ctx.allocated
  vars h := by
    cases h with
    | here => exact ⟨v, rfl, earlier⟩
    | outer h => exact ctx.vars h
  dims := ctx.dims
  linked := ctx.linked

theorem Bindings.bind {x : t.denoteIn env} {v : Slot} {raw : UInt64}
    (ctx : Bindings g R w) (safe : Protected g v) (read : Holds g.c w v raw)
    (value : Raw env g t x raw) :
    Bindings g (R.bind (σ := σ) (t := t) (fun _ => .ok x) (operand v)) w where
  value h := by
    cases h with
    | here => exact ⟨x, v, rfl, rfl, safe, raw, read, value⟩
    | outer h => exact ctx.value h
  linked := ctx.linked

theorem Bindings.drop {a : (Semantics.kernelOperations env).Exp σ t}
    {b : kernelOperations.Exp σ t} (ctx : Bindings g (R.bind a b) w) : Bindings g R w where
  value h := ctx.value (.outer h)
  linked := ctx.linked

theorem Scope.stable (ctx : Scope g R s) : R.Assumptions (Forward.stable env) where
  exp := by
    intro σ t a b h
    obtain ⟨v, eq, _⟩ := ctx.vars h
    change Forward (expressionAction b)
    rw [eq]
    exact .pure _
  symbol _ := trivial

def Kept (s : BuildState) (before after : Words) : Prop :=
  ∀ i, i*8 < s.size ∨ 8192 ≤ i → after i = before i

def State {env : Dim.Env} (g : World) (R : Relation env) (s : BuildState)
    (σ : Region) (st : σ.denoteIn env) (w : Words) (d : MachineData) : Prop :=
  g.c.inside d ∧ g.c.storage w d ∧ Bindings g R w ∧ Dims env g s.dimensions w ∧ Active env g w σ st

def Returned {env : Dim.Env} (g : World) (R : Relation env) (s u : BuildState)
    (σ : Region) (t : Ty) (v : Option Slot) (y : t.denoteIn env × σ.denoteIn env)
    (d : MachineData) : Prop :=
  ∃ w, State g R s σ y.2 w d ∧
    match v with
    | none => t = .unit
    | some a => Cde.ByValue t ∧ Earlier u a ∧ Represents (env := env) g w t y.1 a

def Read {env : Dim.Env} (g : World) (R : Relation env) (s u : BuildState)
    (σ : Region) (t : Ty) (st : σ.denoteIn env) (before : Words) (v : Slot)
    (x : t.denoteIn env) (d : MachineData) : Prop :=
  ∃ w, State g R s σ st w d ∧ Kept s before w ∧ Earlier u v ∧ Represents (env := env) g w t x v

structure Expression {env : Dim.Env} (R : Relation env) {σ : Region} {t : Ty}
    (a : (Semantics.kernelOperations env).Exp σ t) (b : kernelOperations.Exp σ t) : Prop where
  run : ∀ {g : World} {s u : BuildState} {v : Slot}, Scope g R s →
    (expressionAction b).run s = .ok (v, u) → Placed g u → depth σ ≤ g.level →
    ∀ st w, Simulates g.image g.origin s u (a st) (State g R s σ st w) (Read g R s u σ t st w v)

structure Statement {env : Dim.Env} (R : Relation env) {σ : Region} {t : Ty}
    (a : (Semantics.kernelOperations env).Stm σ t) (b : kernelOperations.Stm σ t) : Prop where
  run : ∀ {g : World} {s u : BuildState} {v : Option Slot}, Scope g R s →
    (statementAction b).run s = .ok (v, u) → Placed g u → depth σ = g.level →
    ∀ st, Simulates g.image g.origin s u (a st) (Invariant g R s.dimensions σ st)
      (Returned g R s u σ t v)

theorem State.invariant {x : σ.denoteIn env} (h : State g R s σ x w d) :
    Invariant g R s.dimensions σ x d := ⟨h.1, w, h.2⟩

theorem Invariant.state {x : σ.denoteIn env} (h : Invariant g R s.dimensions σ x d) :
    ∃ w, State g R s σ x w d := by
  obtain ⟨a, w, hw⟩ := h
  exact ⟨w, a, hw⟩

theorem State.change {x : σ.denoteIn env} (h : State g R s σ x w d) (eq : u.dimensions = s.dimensions) :
    State g R u σ x w d :=
  ⟨h.1, h.2.1, h.2.2.1, eq.symm ▸ h.2.2.2.1, h.2.2.2.2⟩

end Preservation
end LeanGen.AArch64
