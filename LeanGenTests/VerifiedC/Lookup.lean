import LeanGen.VerifiedCCde.Preservation.Bounds
import LeanGen.VerifiedCCde.Preservation.Kernel

/-! A bounds-checked load, including the failing execution, for every element type. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.Lookup
open LeanGen LeanGen.VerifiedCCde LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast

private def body {k : Cde.Scalar} (C : Cde) {n : Cde.Dim}
    (xs : C.Exp .empty (.array n (.scalar k))) (i : C.Exp .empty .u8) : C.Stm .empty (.scalar k) :=
  C.ret (C.getAtIndex xs (C.sizeOps.ofByte i))

private def second {k : Cde.Scalar} (C : CdeTop.Operations) {n : Cde.Dim}
    (xs : C.Exp .empty (.array n (.scalar k))) : C.Proc [.base .u8] k :=
  C.argBase "i" fun i => C.procBody (body C xs i)

def lookup (k : Cde.Scalar) : CdeTop.Kernel [.array k, .base .u8] k := .of fun C =>
  C.argArray .read "xs" fun xs => second C xs

set_option maxHeartbeats 1300000 in
theorem lookup_correct {k : Cde.Scalar} {u : Checked}
    (h : compileKernel "lookup" (lookup k) = .ok u) :
    Agrees "lookup" (lookup k) u AbortAvailable := by
  refine compileKernel_with ?_ h
  intro w lp xs
  let env := Native.dimensions [.array k, .base .u8] xs
  let A := Semantics.kernelOperations env
  let B := VerifiedCCde.target.toOperations
  let P : Invariant Unit := fun _ f =>
    Inputs f 0 (Native.actuals [.array k, .base .u8] xs) ∧ AbortAvailable w f
  let x : A.Exp .empty (.array (.param 0) (.scalar k)) := fun _ => .ok xs.1.toVector
  let a : B.Exp .empty (.array (.param 0) (.scalar k)) := paramExpr (arrayVar 1 k)
  let y : A.Exp .empty .u8 := fun _ => .ok xs.2
  let b : B.Exp .empty .u8 := paramExpr (scalarAt 2 .u8)
  refine ProcedureCode.argArray (hint := "xs") (a := @second k A) (b := @second k B) rfl ?_
  refine ProcedureCode.argBase (hint := "i") (a := fun z => A.procBody (body A x z))
    (b := fun z => B.procBody (body B a z)) ?_
  refine ProcedureCode.bodyAt (a := body A x y) (b := body B a b) ?_
  let ctx := pushParam (pushArray {} k) (scalarAt 2 .u8)
  let idx := cast word (read (varExpr (scalarAt 2 .u8)))
  let arg := read (varExpr (arrayVar 1 k))
  let limit := read (varExpr (scalarAt 0 .u64))
  let out := read (elementLval arg idx k)
  let check := cmp .lt idx limit
  let marked : Context := { ctx with
    imports := ctx.imports.push (declaration "abort" abortType),
    block.statements := ctx.block.statements.push (checkStmt check) }
  have ensured : ensure check ctx = .ok ((), marked) := by
    change (((if ctx.imports.any (·.name == "abort") then pure ()
      else modify fun c : Context => { c with imports := c.imports.push (declaration "abort" abortType) })
      : Build Unit) ctx >>= (fun x => emit (checkStmt check) x.2)) = _
    have no : ctx.imports.any (·.name == "abort") = false := by
      change (#[] : Array FunctionDecl).any (·.name == "abort") = false
      simp
    simp only [no, Bool.false_eq_true, ↓reduceIte]
    rfl
  have computed : (B.getAtIndex a (B.sizeOps.ofByte b)).run ctx = .ok (out, marked) := by
    have dim : dimension (.param 0) ctx = .ok (limit,ctx) := by rfl
    have chk : (B.checkFin (.param 0) (B.sizeOps.ofByte b)).run ctx = .ok (idx,marked) := by
      change (dimension (.param 0) ctx >>= fun x =>
        ensure (cmp .lt idx x.1) x.2 >>= fun d => .ok (idx,d.2)) = _
      rw [dim]
      change (ensure check ctx >>= fun d => .ok (idx,d.2)) = _
      rw [ensured]
      rfl
    change ((B.checkFin (.param 0) (B.sizeOps.ofByte b)).run ctx >>= fun x =>
      arrayElement (.scalar k) arg x.1 x.2 >>= fun z => load (.scalar k) z.1 z.2) = _
    rw [chk]
    change (arrayElement (.scalar k) arg idx marked >>= fun z => load (.scalar k) z.1 z.2) = _
    rw [scalarElement_ok (k := k) (a := arg) rfl]
    exact scalarLoad_ok (k := k) (a := arg) rfl _ _
  intro c ok
  change ((B.getAtIndex a (B.sizeOps.ofByte b)).run >>= fun z => emit (.ret (some z))) ctx = _ at ok
  obtain ⟨_, _, he, em⟩ := bind_ok ok
  rw [computed] at he
  cases he
  have index : Yields w P ctx ctx (fun _ => .ok xs.2.toNat) P (fun f => SizeValue w f idx) :=
    .immediate fun _ _ h => ⟨_, rfl, SizeValue.ofByte lp ((Input.value lp h.1.2.1).integer)⟩
  have len : ∀ st f, P st f → SizeValue w f limit xs.1.size := by
    rintro _ f ⟨⟨⟨_, lt, len, _⟩, _⟩, _⟩
    have e := SizeValue.ofInteger (len.value lp).integer
    change SizeValue w f limit xs.1.size.toUInt64.toNat at e
    rw [show xs.1.size.toUInt64.toNat = xs.1.size from Nat.mod_eq_of_lt lt] at e
    exact e
  have checked := index.checkFin ensured (fun _ _ h => h.2) len
  have value := checked.arrayRead (xs := xs.1) (a := arg) lp (by
    rintro _ f ⟨⟨⟨d, _, _, ptr, buf⟩, _⟩, _⟩
    exact ⟨d, buf, ptr.value lp⟩)
  refine ⟨?_, ?_⟩
  · change Except.ok ((), { marked with block.statements := marked.block.statements.push (.ret (some out)) }) = _ at em
    cases em
    rfl
  · exact value.ret em

set_option maxHeartbeats 3200000 in
theorem lookup_compiles :
    ∃ u, compileKernel "lookup" (lookup .u32) = .ok u ∧
      Agrees "lookup" (lookup .u32) u AbortAvailable := by
  have success : (compileKernel "lookup" (lookup .u32)).isOk = true := by decide +kernel
  cases h : compileKernel "lookup" (lookup .u32) with
  | error _ => rw [h] at success; contradiction
  | ok u => exact ⟨u, rfl, lookup_correct h⟩

end LeanGenTests.VerifiedC.Lookup
