import LeanGen.CdeTop.Derivation

/-! Backend-independent procedures built with the final interface. -/

set_option autoImplicit false

namespace LeanGen.CdeTop

/-- A final procedure and its operation-by-operation construction. The proof is erased
when the generator runs. -/
structure Kernel (ps : List Param) (r : Cde.Scalar) where
  build : (C : Operations) → C.Proc ps r
  construction : Operations.BuiltFromOperations build

instance {ps : List Param} {r : Cde.Scalar} :
    CoeFun (Kernel ps r) (fun _ => (C : CdeTop) → C.Proc ps r) := ⟨fun p C => p.build C.toOperations⟩

/-- Every kernel built through the abstract interface is uniform. -/
theorem Kernel.is_uniform {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) :
    Uniform (fun C => p C) := p.construction.uniform

/-- Construct the derivation by following the final operations and opening their binders. -/
macro "cde_derivation" : tactic =>
  `(tactic| (
    repeat' first
      | assumption
      | (apply Operations.Derives.bound
         repeat' first | assumption | apply Operations.Binding.here | apply Operations.Binding.outer
         done)
      | apply Operations.Derives.procBody
      | apply Operations.Derives.argBase
      | apply Operations.Derives.argArray
      | apply Operations.Derives.ret
      | apply Operations.Derives.seq
      | apply Operations.Derives.if_
      | apply Operations.Derives.while_
      | apply Operations.Derives.forFin
      | apply Operations.Derives.for_
      | apply Operations.Derives.letL
      | apply Operations.Derives.newRef
      | apply Operations.Derives.newStorage
      | apply Operations.Derives.store
      | apply Operations.Derives.load
      | apply Operations.Derives.borrow
      | apply Operations.Derives.weaken
      | apply Operations.Derives.fieldAddr
      | apply Operations.Derives.elementAddr
      | apply Operations.Derives.arrayGet
      | apply Operations.Derives.dim
      | apply Operations.Derives.fin
      | apply Operations.Derives.checkFin
      | apply Operations.Derives.unit
      | apply Operations.Derives.shift_left
      | apply Operations.Derives.shift_right
      | apply Operations.Derives.convert
      | apply Operations.Derives.mod
      | apply Operations.Derives.math
      | apply Operations.Derives.bitwise
      | apply Operations.Derives.and
      | apply Operations.Derives.or
      | apply Operations.Derives.cond
      | apply Operations.Derives.static_get
      | apply Operations.Derives.check
      | apply Operations.Derives.lit
      | apply Operations.Derives.neg
      | apply Operations.Derives.add
      | apply Operations.Derives.sub
      | apply Operations.Derives.mul
      | apply Operations.Derives.div
      | apply Operations.Derives.equal
      | apply Operations.Derives.lt
      | apply Operations.Derives.gt
      | apply Operations.Derives.sizeAdd
      | apply Operations.Derives.distance
      | apply Operations.Derives.sizeMul
      | apply Operations.Derives.indexDiv
      | apply Operations.Derives.indexMod
      | apply Operations.Derives.indexLt
      | apply Operations.Derives.indexEq
      | apply Operations.Derives.ofByte
      | apply Operations.Derives.toUInt64
      | apply Operations.Derives.initLast
      | apply Operations.Derives.initCons
      | apply Operations.Derives.initValue
      | apply Operations.Derives.initArray
      | exact Operations.Derives.invoke (by assumption)
      | apply Operations.Derives.baseArg
      | apply Operations.Derives.arrayArg
      | apply Operations.Derives.callResult
      | intro _
    done))

/-- The caller writes an ordinary final function over abstract operations. Its derivation
is synthesized at elaboration or can be supplied for a separately proved Lean helper. -/
def Kernel.of {ps : List Param} {r : Cde.Scalar} (build : (C : Operations) → C.Proc ps r)
    (construction : Operations.BuiltFromOperations build := by cde_derivation) : Kernel ps r :=
  ⟨build, construction⟩

/-- A standalone kernel can borrow the caller's scalar buffer for its whole invocation. -/
abbrev MutArrayBody (k r : Cde.Scalar) :=
  (C : Cde) → {n : Cde.Dim} → {σ : Cde.Region} →
    C.Local σ (.array n (.scalar k)) → C.Stm σ (.scalar r)

/-- Opening the argument supplies the same bounded, writable place in either interpretation. -/
def MutArrayBody.BuiltFromOperations {k r : Cde.Scalar} (body : MutArrayBody k r) : Prop :=
  ∀ (A B : Operations) (R : Operations.Relation A B) (n : Cde.Dim) (σ : Cde.Region)
    (x : A.Exp σ (.ptr (.array n (.scalar k)) σ)) (y : B.Exp σ (.ptr (.array n (.scalar k)) σ)),
    Operations.Derives (R.bind x y) (.stm σ (.scalar r)) (body A (.here x)) (body B (.here y))

/-- The result and the contents of the borrowed buffer are both observable on return. -/
structure MutArrayKernel (k r : Cde.Scalar) where
  body : MutArrayBody k r
  construction : body.BuiltFromOperations

/-- Bind a writable array and its extent for the duration of a standalone call. -/
def MutArrayKernel.argMutArray {k r : Cde.Scalar} (body : MutArrayBody k r)
    (construction : body.BuiltFromOperations := by
      intros
      cde_derivation) : MutArrayKernel k r := ⟨body, construction⟩

/-- View the in-place kernel as a procedure with just one writable argument. -/
def MutArrayKernel.proc {k r : Cde.Scalar} (p : MutArrayKernel k r) (C : CdeTop) :
    C.Proc [] r (some k) :=
  C.argArray .write "xs" fun xs => p.body C xs

/-- Give a checked kernel a name in an ordinary final module. -/
def Kernel.define {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) (name : String) (C : CdeTop) :
    C.Module (Ref C ps r) := C.define name (p C)

/-- Defining a kernel preserves the relation on named exports for every interpreter. -/
theorem Kernel.define_uniform {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) (name : String) :
    UniformModule (Exports := fun C => Ref C ps r) (fun _ _ R => R.ref) (p.define name) :=
  fun A B R ops => ops.define name (p.is_uniform A B R ops)

end LeanGen.CdeTop
