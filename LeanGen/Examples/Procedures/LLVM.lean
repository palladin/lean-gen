import LeanGen.LLVM.ModulePreservation
import LeanGen.Examples.Procedures.Correctness

/-! All-input proofs about the actual Lean IR output of the procedure compiler. -/
set_option autoImplicit false

namespace LeanGen.Examples.Procedures
open LLVM.Eval
set_option maxRecDepth 8192

private def unarySignature : LLVM.Signature := ⟨#[.scalar .u64], .scalar .u64⟩
private def unaryDefinition (name : String) (body : Lean.IR.FnBody) (vars : Nat)
    (op : LLVM.Binary) (callees : Lean.NameMap LLVM.Signature := {}) : LLVM.Function :=
  { decl := .fdecl (.mkSimple name) #[⟨⟨0⟩, false, .uint64⟩] .uint64 body ⟨none, 0, vars⟩
    signature := unarySignature, primitives := #[.binary op (.scalar .u64)], callees }

private def wordVar (n : Nat) : Lean.IR.Arg := .var ⟨n⟩

private def unaryIR : LLVM.Program := #[
  unaryDefinition "square"
    (.vdecl ⟨1⟩ .uint64 (.fap (LLVM.primName `square 0) #[wordVar 0, wordVar 0]) (.ret (wordVar 1))) 2 .mul,
  unaryDefinition "square_plus_one"
    (.vdecl ⟨1⟩ .uint64 (.fap `square #[wordVar 0])
      (.vdecl ⟨2⟩ .uint64 (.lit (.num 1))
        (.vdecl ⟨3⟩ .uint64 (.fap (LLVM.primName `square_plus_one 0) #[wordVar 1, wordVar 2]) (.ret (wordVar 3)))))
    4 .add (({} : Lean.NameMap LLVM.Signature).insert `square unarySignature)]

/-- Compute the closed compiler result once, so symbolic evaluation stays small. -/
private theorem compile_unary : LLVMCde.compileModule (squareProcedures LLVMCde.top) = .ok unaryIR := by
  rfl'

theorem compiled_square_correct (x : UInt64) (width : LLVM.SizeWidth) :
    ((LLVMCde.compileModule (squareProcedures LLVMCde.top)).map fun p =>
      (execute p `square #[.word x.toNat] 2 #[] width).map Prod.fst) =
      .ok (.ok (.word (Spec.square x).toNat)) := by
  rw [compile_unary, Spec.square, UInt64.toNat_mul]
  with_unfolding_all
    change Except.ok ((Except.map Prod.fst) _) = _
    congr 1
    change Except.map Prod.fst (if (#[x.toNat].all fun n => decide (n < 2 ^ 64)) then _ else _) = _
    have valid : (#[x.toNat].all fun n => decide (n < 2 ^ 64)) = true := by
      simpa using x.toNat_lt_size
    rw [valid]
    rfl

theorem compiled_square_plus_one_correct (x : UInt64) (width : LLVM.SizeWidth) :
    ((LLVMCde.compileModule (squareProcedures LLVMCde.top)).map fun p =>
      (execute p `square_plus_one #[.word x.toNat] 6 #[] width).map Prod.fst) =
      .ok (.ok (.word (Spec.squarePlusOne x).toNat)) := by
  rw [compile_unary, Spec.squarePlusOne, UInt64.toNat_add, Spec.square, UInt64.toNat_mul]
  with_unfolding_all
    change Except.ok ((Except.map Prod.fst) _) = _
    congr 1
    change Except.map Prod.fst (if (#[x.toNat].all fun n => decide (n < 2 ^ 64)) then _ else _) = _
    have valid : (#[x.toNat].all fun n => decide (n < 2 ^ 64)) = true := by
      simpa using x.toNat_lt_size
    rw [valid]
    rfl

/-- The compiled caller and its direct final interpretation return exactly the same word. -/
theorem compiled_square_plus_one_agrees (x y : UInt64) (width : LLVM.SizeWidth) :
    (((LLVMCde.compileModule (squareProcedures LLVMCde.top)).map fun p =>
      (execute p `square_plus_one #[.word x.toNat] 6 #[] width).map Prod.fst) =
      .ok (.ok (.word y.toNat))) ↔
    ((Semantics.runModule squareProcedures).map (fun f => f.2.symbol x)) = .ok (.ok y) := by
  rw [compiled_square_plus_one_correct]
  have source : ((Semantics.runModule squareProcedures).map (fun f => f.2.symbol x)) =
      .ok (.ok (Spec.squarePlusOne x)) := by rfl'
  rw [source]
  simp [UInt64.toNat_inj]

open LLVM.Preservation (Agrees Invocation module_export_agrees)

/-- The linked scalar caller implements its ordinary Lean specification for every input. -/
theorem squarePlusOne_compiled_spec {target : LLVM.Target} {ir : LLVM.Program} (x : UInt64)
    (compiled : LLVMCde.compileModule (procedures LLVMCde.top) = .ok ir)
    (accepted : (ir.check target).isOk = true) :
    Agrees .u64 (.ok (Spec.squarePlusOne x)) (ir.lower target.width) `square_plus_one
      (Invocation.ofInputs [.base .u64] x {}) target.width := by
  apply module_export_agrees procedureModule (p := plusDecl) (.there (.there .here))
    (selectExports LLVMCde.top) x compiled accepted
  · change (#[] : LLVM.Eval.Memory).all _ = true
    simp
  · with_unfolding_all exact squarePlusOne_correct x

/-- The loop calls the linked square procedure for every element of any target-sized input. -/
theorem sumOfSquares_compiled_spec {target : LLVM.Target} {ir : LLVM.Program} (xs : List UInt64)
    (compiled : LLVMCde.compileModule (procedures LLVMCde.top) = .ok ir)
    (accepted : (ir.check target).isOk = true)
    (fits : (Invocation.ofInputs [.array .u64] xs.toArray {}).Fits target.width) :
    Agrees .u64 (.ok (Spec.sumOfSquares xs)) (ir.lower target.width) `sum_of_squares
      (Invocation.ofInputs [.array .u64] xs.toArray {}) target.width := by
  apply module_export_agrees procedureModule (p := sumDecl) (.there .here)
    (selectExports LLVMCde.top) xs.toArray compiled accepted fits
  with_unfolding_all exact sumOfSquares_correct xs

end LeanGen.Examples.Procedures
