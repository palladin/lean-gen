import LeanGenX64.Preservation.Block

/-! Binding the abstract variables of an open derivation to the real words
stored by the parameter instructions. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {args : List Actual} {name : String}

theorem Formals.aligned (h : Formals env R s args S u)
    (start : s.size = s.params.size * 8) : u.size = u.params.size * 8 := by
  induction h with
  | nil => exact start
  | scalar p _ ih =>
    obtain ⟨_, a, b⟩ := parameter_code p
    exact ih (by omega)
  | array _ p q _ ih =>
    obtain ⟨_, a, b⟩ := parameter_code p
    obtain ⟨_, c, d⟩ := parameter_code q
    exact ih (by dsimp only; omega)

theorem Formals.scope (h : Formals env R s args S u)
    (ctx : Scope g R s) : Scope g S u := by
  induction h with
  | nil => exact ctx
  | @scalar R _ s v _ k _ a _ p _ ih =>
    obtain ⟨_, size, _⟩ := parameter_code p
    obtain ⟨r, _, _, rfl, rfl⟩ := parameter_ok p
    let t := spill s (.scalar k) r
    have old : Scope g R t := by
      refine ⟨by dsimp [t,spill]; have := ctx.aligned; omega,
        fun h => (ctx.allocated h).imp_left (fun h => by dsimp [t,spill]; omega), ?_, fun h => (ctx.dims h).mono (by dsimp [t,spill]; omega), ctx.linked⟩
      intro _ _ _ _ h
      obtain ⟨v, eq, old⟩ := ctx.vars h
      exact ⟨_, eq, old.mono (by dsimp [t,spill]; omega)⟩
    exact ih (old.bind (v := .stack s.size) (show s.size < s.size + 8 by omega))
  | @array R _ s v w _ k _ a b _ _ p q tail ih =>
    obtain ⟨_, size, _⟩ := parameter_code p
    obtain ⟨_, size', _⟩ := parameter_code q
    obtain ⟨_, _, _, va, _⟩ := parameter_ok p
    obtain ⟨_, _, _, vb, _⟩ := parameter_ok q
    subst a b
    let next := {w with dimensions := w.dimensions.push (.stack s.size)}
    have old : Scope g R next := by
      refine ⟨by dsimp [next]; have := ctx.aligned; omega,
        fun h => (ctx.allocated h).imp_left (fun h => by dsimp [next]; omega), ?_, ?_, ctx.linked⟩
      · intro _ _ _ _ h
        obtain ⟨a, read, earlier⟩ := ctx.vars h
        exact ⟨_, read, earlier.mono (by dsimp [next]; omega)⟩
      · intro i val atDim
        simp only [next, Array.getElem?_push] at atDim
        split at atDim
        · cases atDim
          change s.size < w.size
          omega
        · rw [parameter_dims q, parameter_dims p] at atDim
          exact (ctx.dims atDim).mono (by dsimp [next]; omega)
    exact ih (old.bind (v := .stack v.size) (show v.size < w.size by omega))

theorem Formals.inputs (h : Formals env R s args S u)
    (passed : Conforms g.c.initial.regs g.memory s.params.size args)
    (free : ∀ i, ¬g.mutableWord i) (start : s.size = s.params.size * 8)
    (fits : u.size ≤ g.c.final.size)
    (stored : ∀ i < u.params.size, w i = arg g.c.initial.regs i)
    (rel : Bindings g R w) (ds : Dims env g s.dimensions w) :
    Bindings g S w ∧ Dims env g u.dimensions w := by
  have stop := h.aligned start
  have room : u.params.size ≤ g.c.capacity := by have := g.c.space; omega
  clear fits stop
  induction h with
  | nil => exact ⟨rel, ds⟩
  | @scalar R S s a t k x v rest p tail ih =>
    obtain ⟨_, size, params⟩ := parameter_code p
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok p
    obtain ⟨bits, passed'⟩ := passed
    have aligned : a.size = a.params.size * 8 := by omega
    have live : s.params.size < t.params.size := by
      have := tail.aligned aligned
      have := tail.prefixCode.2
      omega
    have read : Holds g.c w (.stack s.size) (arg g.c.initial.regs s.params.size) := by
      rw [start, ← stored _ live]
      exact .slot (Nat.lt_of_lt_of_le live room)
    apply ih (by rw [params]; exact passed') aligned stored (rel.bind (free _) read bits)
      (by rw [parameter_dims p]; exact ds) room
  | @array R S s u v t k xs len ptr rest size p q tail ih =>
    obtain ⟨_, one, i₁⟩ := parameter_code p
    obtain ⟨_, two, i₂⟩ := parameter_code q
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok p
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok q
    obtain ⟨count, readable, passed'⟩ := passed
    have aligned : v.size = v.params.size * 8 := by omega
    have live : u.params.size < t.params.size := by
      have := tail.aligned aligned
      have h := tail.prefixCode.2
      dsimp only at h
      omega
    have read : Holds g.c w (.stack u.size) (arg g.c.initial.regs (s.params.size+1)) := by
      rw [← i₁, ← stored _ live, show u.size = u.params.size*8 by omega]
      exact .slot (Nat.lt_of_lt_of_le live room)
    have val : Raw env g (.array (.param v.dimensions.size) (.scalar k))
        (xs.toVector.cast size) (arg g.c.initial.regs (s.params.size+1)) := by
      change Readable _ _ (xs.toVector.cast size).toArray _
      simpa using readable
    apply ih (by dsimp only; rw [i₂, i₁]; exact passed') aligned stored (rel.bind (free _) read val)
      _ room
    · intro i a ha
      simp only [Array.getElem?_push] at ha
      split at ha
      · rename_i eq
        subst i
        cases ha
        refine ⟨free _, w s.params.size, ?_, ?_⟩
        · rw [start]
          exact .slot (by omega)
        · rw [stored _ (by omega), count, size]
      · rw [parameter_dims q, parameter_dims p] at ha
        exact ds _ _ ha


/-- Only the open statement interpretation remains after the arguments
have been put in scope. -/
def StatementSound : Prop :=
  ∀ {env : Dim.Env} {R : Relation env} {σ : Region} {t : Ty} {a b},
    Derives R (.stm σ t) a b → Statement R a b

end Preservation
end LeanGen.X64
