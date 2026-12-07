import LeanGen.LLVM.Execution

/-! The spans of two blocks captured by a branch or loop share one supply of SSA
registers, join points, primitives and entry allocations. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId)

/-- Enter a captured block after reserving the enclosing control instruction's IDs. -/
def captureAt (s : BuildState) (vars joins : Nat) : BuildState :=
  {s with nextVar := s.nextVar + vars, nextJoin := s.nextJoin + joins, instructions := id}

theorem Based.capture {s : BuildState} (h : Based s) (vars joins : Nat) : Based (captureAt s vars joins) :=
  ⟨⟨[],rfl⟩,h.allocations⟩

/-- Put the captured blocks in their enclosing instruction and restore the old continuation. -/
def closeBlocks (s last : BuildState) (instr : BindingInstruction) : BuildState :=
  {last with instructions := s.instructions ∘ instr.fill}

variable {s u t : BuildState} {v j : Nat}
variable (a : Span (captureAt s v j) u) (b : Span (captureAt u 0 0) t)
  (instr : BindingInstruction)

theorem Span.captured_code {s t : BuildState} {v j : Nat} (a : Span (captureAt s v j) t) :
    t.instructions = codePrefix a.code := a.instructions

def Span.blocks (state : BodyState s (closeBlocks s t instr)) : Span s (closeBlocks s t instr) where
  code := [instr]
  slots := a.slots ++ b.slots
  state := state
  instructions := rfl
  allocations := by
    change t.allocations = _
    have ha : u.allocations = s.allocations ∘ allocationCode s.owner a.slots := a.allocations
    have hb : t.allocations = u.allocations ∘ allocationCode u.owner b.slots := b.allocations
    have ho : u.owner = s.owner := a.state.owner
    funext k
    rw [hb,ha,ho]
    simp [Function.comp_def,allocationCode_append]
  range := by
    intro x hx
    have aStart : s.nextVar + v ≤ u.nextVar := a.state.vars
    have bStart : u.nextVar ≤ t.nextVar := b.state.vars
    rcases List.mem_append.mp hx with l | r
    · obtain ⟨lo,hi,op⟩ := a.range x l
      exact ⟨Nat.le_trans (Nat.le_add_right ..) lo, Nat.lt_of_lt_of_le hi bStart,b.state.primitive op⟩
    · obtain ⟨lo,hi,op⟩ := b.range x r
      exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) aStart) lo,hi,op⟩

theorem Installed.blocks {M : Machine} {instr : BindingInstruction} {state : BodyState s (closeBlocks s t instr)}
    (h : Installed M (a.blocks b instr state))
    (splitWidths : instructionFits M.width M.layout.function instr →
      (∀ i ∈ a.code, instructionFits M.width M.layout.function i) ∧
      (∀ i ∈ b.code, instructionFits M.width M.layout.function i)) : Installed M a ∧ Installed M b := by
  obtain ⟨wa,wb⟩ := splitWidths (h.widths instr (List.mem_singleton_self _))
  have aStart : s.nextVar + v ≤ u.nextVar := a.state.vars
  have bVars : u.nextVar ≤ t.nextVar := b.state.vars
  have bJoins : u.nextJoin ≤ t.nextJoin := b.state.joins
  refine ⟨⟨h.owner,Nat.le_trans bVars h.vars,Nat.le_trans bJoins h.joins,
    fun op => h.table (b.state.primitive op),wa,fun x hx => h.contains x (List.mem_append_left _ hx),?_⟩,
    ⟨h.owner.trans a.state.owner.symm,h.vars,h.joins,h.table,wb,fun x hx => h.contains x (List.mem_append_right _ hx),?_⟩⟩
  · intro x hx lo hi
    have mem := h.reserved x hx (Nat.le_trans (Nat.le_add_right ..) lo) (Nat.lt_of_lt_of_le hi bVars)
    rcases List.mem_append.mp mem with l | r
    · exact l
    · exact (Nat.not_le_of_lt hi (b.range x r).1).elim
  · intro x hx lo hi
    have mem := h.reserved x hx (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) aStart) lo) hi
    rcases List.mem_append.mp mem with l | r
    · exact (Nat.not_le_of_lt (a.range x l).2.1 lo).elim
    · exact r

theorem Installed.header_free {M : Machine} {instr : BindingInstruction} {state : BodyState s (closeBlocks s t instr)}
    (h : Installed M (a.blocks b instr state)) (i : Nat) (lo : s.nextVar ≤ i) (hi : i < s.nextVar+v) :
    ∀ x ∈ M.slots, i ≠ x.var.idx := by
  intro x hx e
  have av : s.nextVar+v ≤ u.nextVar := a.state.vars
  have bv : u.nextVar ≤ t.nextVar := b.state.vars
  rw [e] at lo hi
  rcases List.mem_append.mp (h.reserved x hx lo (Nat.lt_of_lt_of_le hi (Nat.le_trans av bv))) with mem | mem
  · exact (Nat.not_le_of_lt hi (a.range x mem).1).elim
  · exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le hi av) (b.range x mem).1).elim

theorem WidthsChecked.branch_blocks {w : SizeWidth} {f : Function} {v : VarId} {left right : FnBody}
    (h : WidthsChecked w f (Build.branch v left right)) : WidthsChecked w f left ∧ WidthsChecked w f right := by
  cases h with | branch right left => exact ⟨left,right⟩

end LeanGen.LLVM.Preservation
