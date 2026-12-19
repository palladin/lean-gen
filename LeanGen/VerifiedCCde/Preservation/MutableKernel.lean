import LeanGen.VerifiedCCde.Preservation.InPlace
import LeanGen.VerifiedCCde.Preservation.Kernel

/-! Mutable-kernel agreement observes the returned scalar and the contents
of the very same caller-owned buffer. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def AgreesMutable {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) (u : Checked)
    (assumptions : World → Store → Prop := fun _ _ => True) : Prop :=
  ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
    ∀ (xs : Array k.denote) (E : EnvSpec) (f : Store) data, f.act.body = functionBody c →
      ReadyMemory f.mem → Mutable f 0 k xs data → assumptions ⟨u.source, E⟩ f →
      BodyRuns ⟨u.source, E⟩ (functionBody c) f (Semantics.runMutArray p xs) r Prod.fst
        (fun x d => Mutable d 0 k x.2 data)

theorem InPlace.compile {k : Cde.Scalar} {p : CdeTop.MutArrayKernel k .u64}
    {name : String} {u : Checked} (compiled : compileMutArray name p = .ok u)
    {fn : k.denote → k.denote} {op : Expr → Expr}
    (value : ∀ w, LP64 w → InPlace.Unary w k fn op)
    (eval : ∀ xs : Array k.denote, Semantics.runMutArray p xs =
      ((InPlace.run (k := k) fn (xs.toVector, ())).map (fun (v, ys, _) => (v, ys.toArray))))
    (generated : ∀ c, (p.body backend (.here (bufferPtr k))).run (pushArray {} k) = .ok ((), c) →
      c.block.names.toList = ["v0","v1"] ∧ c.block.statements.toList = InPlace.code k op ∧
      ∀ f : Store, f.act.body = functionBody c →
        ScalarLocal f InPlace.cursor .u64 ∧ ScalarLocal f InPlace.stop .u64 ∧
        ScalarLocal f (InPlace.tmp k) k) : AgreesMutable name p u := by
  obtain ⟨c,tree,built,_⟩ := mutable_entry compiled
  obtain ⟨names,code,vars⟩ := generated c built
  refine ⟨c,tree,?_⟩
  intro xs E f data body mem input _
  obtain ⟨a,b,t⟩ := vars f body
  rw [eval xs]
  exact InPlace.entry (w := ⟨u.source,E⟩) rfl (value _ rfl) names code a b t mem input

end LeanGen.VerifiedCCde.Preservation
