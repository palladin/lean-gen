import LeanGen.VerifiedCCde.Preservation.Packet

/-! C compatibility of the emitted internal call and the definition it refers to. All floating values cross this boundary as unsigned words. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

namespace Argument
variable {L : Linked} {u : Nat} {body : FunctionBody} {as : List Argument}
    {es : List Expr} {i : Nat} {r : Cde.Scalar}

theorem compatible (L : Linked) (u : Nat) (a : Argument) :
    tyCompatIn (fun _ _ => false) (L.enumRel u u) a.type.ty a.type.ty = true ∧
    a.type.ty.nonAtomic = a.type.ty ∧ a.type.quals.volatile = false := by
  cases a
  · rename_i k _ _
    cases k <;> try (rename_i j _; cases j)
    all_goals exact ⟨rfl,rfl,rfl⟩
  rename_i k _ _
  cases k <;> try (rename_i j; cases j)
  all_goals exact ⟨rfl,rfl,rfl⟩

theorem signature (L : Linked) (u : Nat) (as : List Argument) :
    paramsCompatIn (fun _ _ => false) (L.enumRel u u) (as.map type) (as.map type) = true := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ok := (compatible L u a).1
    rw [List.map_cons]
    generalize a.type = ty at ok ⊢
    cases ty
    rw [paramsCompatIn,ih]
    exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩

theorem functionType (L : Linked) (u : Nat) (r : Cde.Scalar) (as : List Argument) :
    let ty := FunType.mk (scalar r) (as.map type) false true
    L.CompatTy u u (.function ty) (.function ty) := by
  apply Linked.compatTy_none
  have ret : qtCompatIn (fun _ _ => false) (L.enumRel u u) (scalar r) (scalar r) = true := by
    cases r with
    | int j => cases j <;> rfl
    | _ => rfl
  rw [tyCompatIn,funCompatIn,ret]
  simp [signature]

theorem arguments (L : Linked) (u : Nat) (as : List Argument) (i : Nat) :
    ArgsOK L.target (L.CompatTy u u) false false
      ((as.map type).map (·.ty)) ((params i as).map (·.incoming.ty.nonAtomic)) (as.map value) := by
  induction as generalizing i with
  | nil => exact .nil
  | cons a as ih =>
    refine .cons (.inl ?_) (ih (i+1))
    change L.CompatTy u u a.type.ty a.type.ty.nonAtomic
    rw [(compatible L u a).2.1]
    exact Linked.compatTy_none (compatible L u a).1

theorem plainParams (as : List Argument) (i : Nat) :
    (params i as).any (·.var.type.quals.volatile) = false := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih =>
    rw [params,List.any_cons,ih]
    cases a with
    | num k =>
      change ((scalar k).quals.volatile || false) = false
      simp only [(scalar_plain k).2]; rfl
    | address => rfl
end Argument

end LeanGen.VerifiedCCde.Preservation
