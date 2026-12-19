import LeanGen.VerifiedCCde.Preservation.MutableKernel
import LeanGenTests.Fixtures.Memory.Correctness

/-! A real mutable kernel, checked by Lean for every input buffer. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.InPlace
open LeanGen LeanGen.VerifiedCCde LeanGen.VerifiedCCde.Preservation
open VerifiedCC.C LeanGenTests.Fixtures.Memory

private def square (x : LeanCFrontend.Ast.Expr) :=
  VerifiedCCde.cast (scalar .u32) (arith .mul x x)

set_option maxHeartbeats 2600000 in
theorem squareInPlace_correct {u : Checked}
    (compiled : compileMutArray "square_in_place" Kernel.squareInPlace = .ok u) :
    AgreesMutable "square_in_place" Kernel.squareInPlace u := by
  refine Preservation.InPlace.compile compiled (op := square) (fn := fun x => x * x) ?_ ?_ ?_
  · intro w lp f e x v
    exact (Integer.mul lp v.integer v.integer).scalarValue
  · intro xs
    rfl
  · intro c generated
    let ctx := ((Kernel.squareInPlace.body backend (.here (bufferPtr .u32))).run
      (pushArray {} .u32)).toOption.map Prod.snd |>.getD {}
    have eq : Except.ok (ε := String) ((),ctx) = .ok ((),c) := generated
    have out : c = ctx := (Prod.mk.inj (Except.ok.inj eq)).2.symm
    subst c
    refine ⟨rfl,rfl,?_⟩
    intro f h
    have lookup : ∀ v, f.act.localVar v =
        ((functionBody ctx).params.toList.map (·.var) ++
          (functionBody ctx).locals.toList).find? (·.name == v) := by
      intro v; unfold Act.localVar; rw [h]
    exact ⟨⟨lookup _,rfl,rfl⟩,⟨lookup _,rfl,rfl⟩,⟨lookup _,rfl,rfl⟩⟩

set_option maxHeartbeats 4500000 in
theorem squareInPlace_compiles :
    ∃ (u : Checked) (c : Context),
      compileMutArray "square_in_place" Kernel.squareInPlace = .ok u ∧
      u.ast = program (c.imports.push (entry "square_in_place" word c)) c.composites ∧
      ∀ (xs : Array UInt32) (E : EnvSpec) (f : Store) data, f.act.body = functionBody c →
        ReadyMemory f.mem → Mutable f 0 .u32 xs data →
        BodyRuns ⟨u.source, E⟩ (functionBody c) f
          (.ok ((Spec.squareInPlace xs).1.toUInt64, (Spec.squareInPlace xs).2)) .u64 Prod.fst
          (fun x d => Mutable d 0 .u32 x.2 data) := by
  have success : (compileMutArray "square_in_place" Kernel.squareInPlace).isOk := by decide +kernel
  cases h : compileMutArray "square_in_place" Kernel.squareInPlace with
  | error _ => rw [h] at success; contradiction
  | ok u =>
    obtain ⟨c,tree,proof⟩ := squareInPlace_correct h
    refine ⟨u,c,rfl,tree,?_⟩
    intro xs E f data body mem input
    have result := proof xs E f data body mem input trivial
    rw [Fixtures.Memory.squareInPlace_correct] at result
    exact result

end LeanGenTests.VerifiedC.InPlace
