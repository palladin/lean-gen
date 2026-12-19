import LeanGen.VerifiedCCde.Preservation.Procedure
import LeanGen.VerifiedCCde.Correctness

/-! Connect the body rules to the translation unit returned by `compileKernel`. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open VerifiedCC.C

variable {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    {name : String} {u : Checked} {req : World → Store → Prop}

/-- The caller has bound its arguments in the C activation. The predicate
checks the return value, the contents of the read-only arguments, and the two
non-returning outcomes against the actual open semantics of the checked unit. -/
def Agrees (name : String) (p : CdeTop.Kernel ps r) (u : Checked)
    (assumptions : World → Store → Prop := fun _ _ => True) : Prop :=
  ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
    ∀ (xs : CdeTop.ProcArgs ps) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
      Inputs f 0 (Native.actuals ps xs) → assumptions ⟨u.source, E⟩ f →
      BodyRuns ⟨u.source, E⟩ (functionBody c) f (Semantics.evalKernel p xs) r id
        (fun _ d => Inputs d 0 (Native.actuals ps xs))

/-- Discharge the declaration-free function boundary using the compositional
rules, for any signature and any values of the actual arguments. -/
theorem Proved.compileKernel (proof : Proved p)
    (compiled : VerifiedCCde.compileKernel name p = .ok u) : Agrees name p u := by
  obtain ⟨c, built, tree⟩ := compileKernel_body compiled
  refine ⟨c, tree, ?_⟩
  intro xs E f _ args _
  exact proof.body built (w := ⟨u.source, E⟩) rfl xs args

theorem compileKernel_with
    (proof : ∀ (w : World), LP64 w → ∀ xs : CdeTop.ProcArgs ps,
      ProcedureCode (env := Native.dimensions ps xs) w
        (fun _ f => Inputs f 0 (Native.actuals ps xs) ∧ req w f) {} xs
        (p.build (Semantics.kernelOperations (Native.dimensions ps xs))) (p target))
    (compiled : VerifiedCCde.compileKernel name p = .ok u) : Agrees name p u req := by
  obtain ⟨c, built, tree⟩ := compileKernel_body compiled
  refine ⟨c, tree, ?_⟩
  intro xs E f _ args pre
  exact (proof ⟨u.source, E⟩ rfl xs).runs (p := p) built ⟨args, pre⟩ (fun _ h => h.1)

theorem Agrees.aborts (h : Agrees name p u req) {xs : CdeTop.ProcArgs ps}
    (result : Semantics.evalKernel p xs = .error .outOfBounds) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (E : EnvSpec) (f : Store) k stk, f.act.body = functionBody c →
        Inputs f 0 (Native.actuals ps xs) → req ⟨u.source, E⟩ f →
        ∃ tr d, VerifiedCC.Sem.Star (openLTS u.source E) (f.atStmt (functionBody c).body k stk) tr d ∧
          Aborted d := by
  obtain ⟨c, tree, runs⟩ := h
  refine ⟨c, tree, ?_⟩
  intro E f k stk body args pre
  have work := runs xs E f body args pre k stk
  rw [result] at work
  exact Reaches.trace work

theorem Agrees.returns (h : Agrees name p u req) {xs : CdeTop.ProcArgs ps} {v : r.denote}
    (result : Semantics.evalKernel p xs = .ok v) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (E : EnvSpec) (f : Store) k stk, f.act.body = functionBody c →
        Inputs f 0 (Native.actuals ps xs) → req ⟨u.source, E⟩ f →
        ∃ tr d, VerifiedCC.Sem.Star (openLTS u.source E) (f.atStmt (functionBody c).body k stk) tr d ∧
          finished r (fun _ s => Inputs s 0 (Native.actuals ps xs)) id k stk v d := by
  obtain ⟨c, tree, runs⟩ := h
  refine ⟨c, tree, ?_⟩
  intro E f k stk body args pre
  have work := runs xs E f body args pre k stk
  rw [result] at work
  exact Reaches.trace work

theorem Agrees.diverges (h : Agrees name p u req) {xs : CdeTop.ProcArgs ps}
    (result : Semantics.evalKernel p xs = .error .diverged) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (E : EnvSpec) (f : Store) k stk, f.act.body = functionBody c →
        Inputs f 0 (Native.actuals ps xs) → req ⟨u.source, E⟩ f →
        ∃ tr : VerifiedCC.Sem.InfExec (openLTS u.source E) (f.atStmt (functionBody c).body k stk),
          ∀ n, Internal (tr.lbl n) ∧ Selected (tr.st n).1 (tr.lbl n) := by
  obtain ⟨c, tree, runs⟩ := h
  refine ⟨c, tree, ?_⟩
  intro E f k stk body args pre
  have work := runs xs E f body args pre k stk
  rw [result] at work
  exact Forever.infinite work

end LeanGen.VerifiedCCde.Preservation
