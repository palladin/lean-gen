import LeanGen.LLVM.Correctness

/-! Compiler-to-evaluator agreement for scalar operations at the procedure ABI. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId FnBody)


/-- Arithmetic on arbitrary raw operands that denote the source values. This covers
intermediate noncanonical NaN encodings as well as arguments entering from Lean. -/
def BinaryCorrect (k : Cde.Scalar) (op : Binary) (source : k.denote → k.denote → k.denote) : Prop :=
  ∀ (w : SizeWidth) (mem : Eval.Memory) (a b : Nat) (x y : k.denote),
    (Eval.Value.word a).decodeScalar k = some x → (Eval.Value.word b).decodeScalar k = some y →
    ∃ c, (Eval.primitive w (.binary op (.scalar k)) [.word a, .word b]).run mem = .ok (.word c, mem) ∧
      (Eval.Value.word c).decodeScalar k = some (source x y)

private theorem int_add (k : Cde.IntType) : BinaryCorrect (.int k) .add (Semantics.scalarNum (.int k)).add := by
  intro w m a b x y hx hy
  rw [Eval.Value.decode_int_iff] at hx hy
  subst a b
  refine ⟨_, rfl, (Eval.Value.decode_int_iff ..).2 ?_⟩
  have bits : k.toBitVec ((Semantics.scalarNum (.int k)).add x y) = k.toBitVec x + k.toBitVec y := by cases k <;> rfl
  rw [bits, BitVec.toNat_add]
  rfl

private theorem int_sub (k : Cde.IntType) : BinaryCorrect (.int k) .sub (Semantics.scalarNum (.int k)).sub := by
  intro w m a b x y hx hy
  rw [Eval.Value.decode_int_iff] at hx hy
  subst a b
  refine ⟨_, rfl, (Eval.Value.decode_int_iff ..).2 ?_⟩
  have bits : k.toBitVec ((Semantics.scalarNum (.int k)).sub x y) = k.toBitVec x - k.toBitVec y := by cases k <;> rfl
  rw [bits, BitVec.toNat_sub]
  change ((k.toBitVec x).toNat + 2 ^ k.width - (k.toBitVec y).toNat) % _ = _
  have bound := (k.toBitVec y).isLt
  congr 1
  omega

private theorem int_mul (k : Cde.IntType) : BinaryCorrect (.int k) .mul (Semantics.scalarNum (.int k)).mul := by
  intro w m a b x y hx hy
  rw [Eval.Value.decode_int_iff] at hx hy
  subst a b
  refine ⟨_, rfl, (Eval.Value.decode_int_iff ..).2 ?_⟩
  have bits : k.toBitVec ((Semantics.scalarNum (.int k)).mul x y) = k.toBitVec x * k.toBitVec y := by cases k <;> rfl
  rw [bits, BitVec.toNat_mul]
  rfl

local macro "float_arithmetic" : tactic => `(tactic| (
  intro w m a b x y hx hy
  have left := ((Eval.Value.decode_word_iff ..).1 hx).2
  have right := ((Eval.Value.decode_word_iff ..).1 hy).2
  subst x y
  exact ⟨_, by rfl', Eval.Value.decodeScalar_toBits ..⟩))

/-- Addition in every signed, unsigned, and floating-point width. -/
theorem scalar_add (k : Cde.Scalar) : BinaryCorrect k (if k.intType?.isSome then .add else .fadd) (Semantics.scalarNum k).add := by
  cases k with
  | int i => exact int_add i
  | f32 | f64 => float_arithmetic

/-- Subtraction in every signed, unsigned, and floating-point width. -/
theorem scalar_sub (k : Cde.Scalar) : BinaryCorrect k (if k.intType?.isSome then .sub else .fsub) (Semantics.scalarNum k).sub := by
  cases k with
  | int i => exact int_sub i
  | f32 | f64 => float_arithmetic

/-- Multiplication in every signed, unsigned, and floating-point width. -/
theorem scalar_mul (k : Cde.Scalar) : BinaryCorrect k (if k.intType?.isSome then .mul else .fmul) (Semantics.scalarNum k).mul := by
  cases k with
  | int i => exact int_mul i
  | f32 | f64 => float_arithmetic

theorem f32_div : BinaryCorrect .f32 .fdiv (Semantics.scalarNum .f32).div := by float_arithmetic
theorem f64_div : BinaryCorrect .f64 .fdiv (Semantics.scalarNum .f64).div := by float_arithmetic

private def unaryBody (name : Lean.Name) (op : Prim) : FnBody :=
  .vdecl ⟨1⟩ op.result.ir (.fap (primName name 0) #[.var ⟨0⟩]) (.ret (.var ⟨1⟩))

private def unaryFunction (name : String) (src dst : Cde.Scalar) (op : Prim) : Function :=
  let owner := Lean.Name.mkSimple name
  { decl := .fdecl owner #[⟨⟨0⟩, false, (NativeType.scalar src).ir⟩] (NativeType.scalar dst).ir
      (unaryBody owner op) { maxVar := 2, maxJp := 0 }
    signature := ⟨#[.scalar src], .scalar dst⟩
    primitives := #[op] }

private theorem execute_unary (name : String) {src dst : Cde.Scalar} {op : Prim}
    (x : src.denote) (bits : Nat) (w : SizeWidth) (fuel : Nat)
    (effect : (Eval.primitive w op [.word (src.toBits x)]).run #[] = .ok (.word bits, #[])) :
    let p := #[unaryFunction name src dst op]
    Eval.execute p (.mkSimple name) #[.word (src.toBits x)] (fuel + 2) #[] w =
      .ok (.word bits, #[]) := by
  dsimp only
  have found : (#[unaryFunction name src dst op]).find? (·.decl.name == .mkSimple name) =
      some (unaryFunction name src dst op) := by simp [unaryFunction, Lean.IR.Decl.name]
  rw [Eval.execute_unary_scalar (k := src) found rfl rfl (by decide) (src.toBits_lt x)]
  rw [Eval.run_primitive (i := 0) (op := op) (values := #[.word (src.toBits x)]) rfl rfl (by rfl') effect (by change 1 < 2; decide)]
  rw [Eval.run]
  rfl'

/-- Lift a single scalar primitive through the public compiler and both calling conventions. -/
private theorem unary_correct {src dst : Cde.Scalar} (kernel : CdeTop.Kernel [.base src] dst)
    (op : Prim) (eval : src.denote → dst.denote)
    (source : ∀ x, Semantics.kernelFunction kernel x = .ok (eval x))
    (lowered : ∀ name, Build.function name (.scalar dst) (LLVMCde.lowerProcedure (kernel LLVMCde.top)) =
      .ok (unaryFunction name src dst op))
    (effect : ∀ w x, ∃ n, (Eval.primitive w op [.word (src.toBits x)]).run #[] = .ok (.word n, #[]) ∧
      (Eval.Value.word n).decodeScalar dst = some (eval x)) : KernelCorrect kernel := by
  intro name target ir x
  dsimp only
  intro compiled _ _
  refine ⟨_, runKernel_of_compileKernel compiled, ?_⟩
  apply (agrees_lower_iff ..).2
  change Agrees dst (Semantics.kernelFunction kernel x) ir _ _ _
  rw [source]
  obtain ⟨f, built, rfl⟩ := LLVMCde.function_of_compileModule_define compiled
  rw [lowered] at built
  cases built
  obtain ⟨bits, runs, decoded⟩ := effect target.width x
  exact ⟨2, .word bits, execute_unary name x bits target.width 0 runs, decoded⟩

/-- The standalone kernel for one numeric conversion. -/
def conversionKernel (src dst : Cde.Scalar) : CdeTop.Kernel [.base src] dst :=
  .of fun C => C.argBase "x" fun x => C.procBody (C.ret (C.convert src dst x))

/-- All pairs of scalar types, including saturating float-to-integer conversions. -/
theorem conversion_correct (src dst : Cde.Scalar) : KernelCorrect (conversionKernel src dst) := by
  apply unary_correct _ (.convert (.scalar src) (.scalar dst)) (src.convert dst)
    (fun _ => rfl) (fun _ => by rfl')
  intro w x
  refine ⟨_, ?_, Eval.Value.decodeScalar_toBits dst (src.convert dst x)⟩
  change Except.ok (Eval.Value.word (dst.toBits (src.convert dst (src.ofBits (src.toBits x)))), #[]) = _
  rw [src.ofBits_toBits]

theorem xor_decode32 (n : Nat) (width : n < 2 ^ 32) :
    (Eval.Value.word (n ^^^ 2 ^ 31)).decodeScalar .f32 = some (-(Cde.Scalar.f32.ofBits n)) := by
  simp only [Eval.Value.decodeScalar, show (Cde.Scalar.f32.width) = 32 from rfl,
    ite_eq_left (Nat.xor_lt_two_pow width (by decide : 2 ^ 31 < 2 ^ 32))]
  apply congrArg some
  change Float32.ofBits _ = -Float32.ofBits n.toUInt32
  rw [← Cde.ofBits_neg_f32]
  apply congrArg Float32.ofBits
  apply UInt32.toBitVec_inj.mp
  exact BitVec.ofNat_xor
theorem xor_decode64 (n : Nat) (width : n < 2 ^ 64) :
    (Eval.Value.word (n ^^^ 2 ^ 63)).decodeScalar .f64 = some (-(Cde.Scalar.f64.ofBits n)) := by
  simp only [Eval.Value.decodeScalar, show (Cde.Scalar.f64.width) = 64 from rfl,
    ite_eq_left (Nat.xor_lt_two_pow width (by decide : 2 ^ 63 < 2 ^ 64))]
  apply congrArg some
  change Float.ofBits _ = -Float.ofBits n.toUInt64
  rw [← Cde.ofBits_neg_f64]
  apply congrArg Float.ofBits
  apply UInt64.toBitVec_inj.mp
  exact BitVec.ofNat_xor

/-- The standalone scalar negation kernel. -/
def negationKernel (k : Cde.Scalar) : CdeTop.Kernel [.base k] k :=
  .of fun C => C.argBase "x" fun x => C.procBody (C.ret (C.neg x))

/-- Single-precision negation agrees for all Lean inputs, including NaN and signed zero. -/
theorem negation_f32_correct : KernelCorrect (negationKernel .f32) := by
  apply unary_correct _ (.fneg (.scalar .f32)) (fun x => -x) (fun _ => rfl) (fun _ => by rfl')
  intro w x
  refine ⟨_, rfl, ?_⟩
  simp only [NativeType.width, Cde.Scalar.width, Nat.reduceSub]
  simpa only [Cde.Scalar.ofBits_toBits] using xor_decode32 _ (Cde.Scalar.f32.toBits_lt x)

/-- Double-precision negation agrees for all Lean inputs, including NaN and signed zero. -/
theorem negation_f64_correct : KernelCorrect (negationKernel .f64) := by
  apply unary_correct _ (.fneg (.scalar .f64)) (fun x => -x) (fun _ => rfl) (fun _ => by rfl')
  intro w x
  refine ⟨_, rfl, ?_⟩
  simp only [NativeType.width, Cde.Scalar.width, Nat.reduceSub]
  simpa only [Cde.Scalar.ofBits_toBits] using xor_decode64 _ (Cde.Scalar.f64.toBits_lt x)

end LeanGen.LLVM.Preservation
