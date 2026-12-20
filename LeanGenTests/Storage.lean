import LeanGen.Cde.C32
import LeanGen.VerifiedCCde.Compiler
import LeanGen.Semantics.StaticArray
import LeanGen.Semantics.Proc

set_option autoImplicit false

namespace LeanGenTests.Storage
open LeanGen

/-- All 256 byte inputs are valid generator inputs, including out-of-range lookups. -/
def lookup (values : Array Float32) : CdeTop.Kernel [.base .u8] .f32 := .of fun C =>
  C.argBase "i" fun i => C.procBody <|
    C.newStaticArray .f32 values fun table =>
      C.ret (C.staticGet table (C.byteIndex i))

theorem lookup_correct (values : Array Float32) (i : UInt8) :
    Semantics.evalKernel (lookup values) i = Semantics.readElement values[i.toNat]? := by
  let t : Cde.StaticArray .f32 values.size := ⟨values.toVector⟩
  let index := Semantics.backend.byteIndex (σ := .empty) (fun _ => .ok i)
  have read : Semantics.backend.staticGet t index () = Semantics.readElement values[i.toNat]? :=
    Semantics.static_get t index ()
  change (Prod.fst <$> (do
    let x ← Semantics.backend.staticGet t index ()
    pure (x, ()))) = _
  rw [read]
  cases Semantics.readElement values[i.toNat]? <;> rfl

example (_C : Cde) (_table : Cde.StaticArray .f32 3) : True := by
  fail_if_success have _ := _C.arraySet _table (_C.fin (0 : Fin 3)) (_C.lit 1)
  fail_if_success have _ := _C.addr _table
  fail_if_success have _ := _C.staticAt (σ := .empty) _table (0 : Fin 4)
  trivial

example : Semantics.execute (Semantics.backend.newStaticArray .i32 #[10,20,30] fun xs =>
    Semantics.backend.ret (Semantics.backend.staticAt xs 2)) = .ok 30 := rfl

#guard Semantics.evalKernel (lookup #[]) 0 matches .error .outOfBounds
#guard Semantics.evalKernel (lookup #[1,2,3]) 3 matches .error .outOfBounds

/-- Read the counter and untouched cells before writing, then read the updated
array through a fresh view. Repeated calls must start with fresh zero values. -/
def scratch : CdeTop.Kernel [.base .u32] .u32 := .of fun C =>
  C.argBase "x" fun x => C.procBody <|
    C.newUArray .u32 3 fun xs =>
      C.newURef .u32 fun sum =>
        let a := C.weakenLocal (τ := .u32) xs
        let get := fun i : Fin 3 => C.arrayGet' (C.arrayView a) (C.fin i)
        C.seq (C.addAssign sum (get 1)) <|
        C.seq (C.arraySet a (C.fin (1 : Fin 3)) (C.weaken (C.weaken x))) <|
        C.seq (C.addAssign sum (C.add (get 0) (C.add (get 1) (get 2)))) <|
        C.ret (C.dref sum)

theorem scratch_correct (x : UInt32) : Semantics.evalKernel scratch x = .ok x := by
  let zero := fun _ : Fin 3 => (0 : UInt32)
  have init : Vector.ofFnM (fun j => Except.ok (ε := Semantics.Fault) (zero j)) =
      .ok (Vector.ofFn zero) := Vector.ofFnM_pure
  change (Prod.fst <$> (do
    let a ← Vector.ofFnM (fun j => Except.ok (ε := Semantics.Fault) (zero j))
    let b := a.set 1 x
    pure ((0 : UInt32) + a[1] + (b[0] + (b[1] + b[2])), ()))) = _
  rw [init]
  simp [zero]

example : Semantics.execute (Semantics.backend.newURef .bool fun p =>
    Semantics.backend.ret (Semantics.backend.dref p)) = .ok false := rfl

example : Semantics.execute (Semantics.backend.newURef .index fun p =>
    Semantics.backend.ret (Semantics.backend.dref p)) = .ok 0 := rfl

/-- Store a complex pair in the second cell and verify the first remains zero. -/
private def samples : CdeTop.Kernel [.base .f32, .base .f32] .f32 := .of fun C =>
  C.argBase "re" fun re => C.argBase "im" fun im => C.procBody <|
    C.newUArray .c32 2 fun xs =>
      let cell := fun i : Fin 2 => Cde.Place.here (C.elementAddr (C.addr xs) (C.fin i))
      let value := C.complex (C.weaken re) (C.weaken im)
      C.seq (Cde.C32.assign (cell 1) value) <|
        C.ret ((Cde.C32.read (cell 1)) - (Cde.C32.read (cell 0))).norm2

#guard Semantics.evalKernel samples (3,4) matches .ok 25

-- Both components of the right-hand side must be read before the first write.
private def rotate : CdeTop.Kernel [] .f32 := .of fun C =>
  C.procBody <| (Cde.C32.lit C 3 4).withLocal fun p =>
    let z := Cde.C32.read p
    C.seq (Cde.C32.assign p ((C.complex z.imag z.real).conj.scale (C.lit 2))) <|
      C.ret (C.add z.real z.imag)

#guard Semantics.evalKernel rotate () matches .ok 2
#guard (VerifiedCCde.compileKernel "rotate" rotate).isOk
#guard (VerifiedCCde.compileKernel "scratch" scratch).isOk
#guard (VerifiedCCde.compileKernel "complex_buffer" samples).isOk
#guard (VerifiedCCde.compileKernel "lookup" (lookup #[1, 2, 3])).isOk

end LeanGenTests.Storage
