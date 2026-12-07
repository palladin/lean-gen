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
      | apply Operations.Derives.newArray
      | apply Operations.Derives.store
      | apply Operations.Derives.load
      | apply Operations.Derives.borrow
      | apply Operations.Derives.weaken
      | apply Operations.Derives.elementAddr
      | apply Operations.Derives.arrayGet
      | apply Operations.Derives.dim
      | apply Operations.Derives.fin
      | apply Operations.Derives.checkFin
      | apply Operations.Derives.unit
      | apply Operations.Derives.convert
      | apply Operations.Derives.modConst
      | apply Operations.Derives.logAnd
      | apply Operations.Derives.and
      | apply Operations.Derives.or
      | apply Operations.Derives.cond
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

/-- Give a checked kernel a name in an ordinary final module. -/
def Kernel.define {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) (name : String) (C : CdeTop) :
    C.Module (Ref C ps r) := C.define name (p C)

/-- Defining a kernel preserves the relation on named exports for every interpreter. -/
theorem Kernel.define_uniform {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) (name : String) :
    UniformModule (Exports := fun C => Ref C ps r) (fun _ _ R => R.ref) (p.define name) :=
  fun A B R ops => ops.define name (p.is_uniform A B R ops)

end LeanGen.CdeTop
