import LeanGenTests.Fixtures.Memory.Correctness

set_option autoImplicit false

namespace LeanGenTests.Memory

open LeanGen LeanGenTests.Fixtures.Memory
open scoped LeanGen.Cde

-- A table of row pointers has a base type whenever its row elements do.
example {t : Cde.Ty} {rows cols : Cde.Dim} {r : Cde.Region} [Cde.IsBase t] :
    Cde.IsBase (.array rows (.ptr (.array cols t) r)) := inferInstance

example {n : Cde.Dim} {r : Cde.Region} : ¬ Cde.IsBase (.ptr (.array n .unit) r) := by
  fail_if_success have _ : Cde.IsBase (.ptr (.array n .unit) r) := inferInstance
  exact fun h => nomatch h.pointee.element

-- A freshly allocated cell's region cannot appear in the result of its binder.
example (C : Cde) : C.Stm .empty .u32 := by
  fail_if_success
    have escaped : C.Stm .empty (.ptr .u32 (.local .u32 .empty)) :=
      C.newRef (C.u32 0) fun p => C.ret p
  exact C.ret (C.u32 0)

-- A pointer to an enclosing local survives a shorter-lived inner cell.
example (C : Cde) (x : C.Local (.local .u32 .empty) .u32) :
    C.Stm (.local .u32 .empty) (.ptr .u32 (.local .u32 .empty)) :=
  let p := C.addr x
  C.newRef (C.u32 1) fun _ => C.ret (C.weaken p)

-- The pointer cell p belongs to the outer scope. It can still hold x after weakening.
example (C : Cde) : C.Stm .empty .unit :=
  C.withLocal (C.u32 0) fun x =>
    let original := C.addr x
    C.withLocal original fun p =>
      C.withLocal (C.u32 1) fun inner => by
        fail_if_success exact C.assign (C.weakenLocal p) (C.addr inner)
        fail_if_success exact C.store (C.weaken (C.addr p)) (C.addr inner)
        exact C.assign (C.weakenLocal p) (C.weaken (C.weaken original))

-- Each coordinate belongs to the array expression on its left.
example (C : Cde) {σ : Cde.Region} (a : C.Exp σ (.array 2 (.array 3 .u64)))
    (i : C.Exp σ (.fin 2)) (j : C.Exp σ (.fin 3)) (_raw : C.Exp σ .index) :
    C.Stm σ .u64 := by
  fail_if_success exact cde { return a[j][i] }
  fail_if_success exact cde { return a[i][i] }
  fail_if_success exact cde { return a[_raw][j] }
  fail_if_success exact cde { return a[i] }
  fail_if_success exact cde { return a[2][0] }
  fail_if_success exact cde { return a[0][3] }
  have _ : C.Stm σ .u64 := cde { return a[1][2] }
  exact cde { return a[i][j] }

private abbrev semIndex (n : Nat) : Semantics.Exp Unit .index := fun _ => .ok n

example (C : Cde) {σ : Cde.Region} (xs : C.Local σ (.array 2 .u32))
    (_ro : C.Exp σ (.array 2 .u32)) (_i : C.Exp σ (.fin 3)) : C.Stm σ .unit := by
  fail_if_success exact cde { _ro[0] := 5 }
  fail_if_success exact cde { xs[_i] := 5 }
  fail_if_success exact cde { xs[2] := 5 }
  exact cde { xs[0] := xs[1] }

-- Indexed assignment dispatches to the backend's array operation.
example (C : Cde) {σ : Cde.Region} {n : Cde.Dim} (xs : C.Local σ (.array n .u32))
    (i : C.Exp σ (.fin n)) (v : C.Exp σ .u32) :
    (cde { xs[i] := v } : C.Stm σ .unit) = C.arraySet xs i v := rfl

example (C : Cde) {σ : Cde.Region} {n : Cde.Dim} (xs : C.Local σ (.array n .u32))
    (i : C.Exp σ (.fin n)) (v : C.Exp σ .u32) :
    (cde {
      let mut x := v
      xs[i] := x
    } : C.Stm σ .unit) =
      C.withLocal v (fun x => C.arraySet (C.weakenLocal xs) (C.weaken i) (C.dref x)) := rfl

example : Semantics.backend.checkFin (σ := .empty) 3 (semIndex 3) () = .error .outOfBounds := rfl
example : Semantics.backend.checkFin (σ := .empty) 0 (semIndex 0) () = .error .outOfBounds := rfl
example : Semantics.backend.indexMulAdd (σ := .empty) (semIndex (2^64 - 1)) (semIndex 2) (semIndex 1)
    (semIndex (2^64 - 1)) () = .error .outOfBounds := rfl

example (C : Cde) (empty : C.Exp .empty (.array 0 .u64)) : C.Stm .empty .unit := by
  fail_if_success have _ : Cde.Initializer (C.Exp .empty) (.array 0 .u64) := .array fun _ => .value (C.lit 0)
  fail_if_success have _ : C.Exp .empty (.array 3 .u64) → C.Stm .empty (.array 3 .u64) := C.ret
  exact C.forFin 0 fun i => C.letL (C.arrayGet' empty i) fun _ => C.unit

private def nestedLookup (C : Cde) {σ : Cde.Region}
    (cube : C.Exp σ (.array 2 (.array 2 (.array 2 .u64)))) : C.Stm σ .u64 :=
  let zero := C.fin (σ := σ) (n := 2) ⟨0, by decide⟩
  let one := C.fin (σ := σ) (n := 2) ⟨1, by decide⟩
  cde {
    let mut col := one
    return cube[one][zero][col] + cube[zero][one][col]
  }

example : Semantics.execute (nestedLookup Semantics.backend (fun _ =>
    .ok #v[#v[#v[10, 11], #v[12, 13]], #v[#v[14, 15], #v[16, 17]]])) = .ok 28 := rfl

example : Semantics.execute (Kernel.raggedAt Semantics.backend (Semantics.array (t := .u64) #[10, 11, 12])
    (Semantics.array (t := .index) #[0, 3, 2])
    (semIndex 1) (semIndex 0)) = .error .outOfBounds := rfl

-- A runtime size parameter determines the bound in the semantic interpreter.
example (env : Cde.Dim.Env) (k : Nat) :
    (Semantics.backendWith env).checkFin (σ := .empty) (.param k) (fun _ => .ok (env k)) () =
      .error .outOfBounds := by simp

/-- A write to caller memory survives the temporary local, even when both inputs alias. -/
private def writeCallerCell : Cde.PairKernel (.ptr .u32 .empty) := fun C {_ _} left right =>
  cde {
    let dest := C.getAtIndex left 0
    let mut value : .u32 := C.load (C.getAtIndex right 0)
    value += 7
    C.store dest value
    return C.load (C.getAtIndex left 0)
  }

example {memory : Type} (dest src : Cde.Location memory UInt32) (initial : memory) :
    writeCallerCell (Semantics.backendWith (fun _ => 1) memory) (n := .param 0) (m := .param 1)
      (fun _ => .ok #v[dest]) (fun _ => .ok #v[src]) initial =
        .ok (src.get initial + 7, dest.set (src.get initial + 7) initial) := by
  let value := src.get initial + 7
  change Except.ok (dest.get (dest.set value initial), dest.set value initial) = _
  rw [dest.get_set]

-- Both inputs alias the same external cell. Its original value is read before the write.
example (x : UInt32) :
    let C := Semantics.checkedBackend 0 UInt32
    let cell : Cde.Location UInt32 UInt32 := { get := id, set := fun value _ => value }
    Semantics.executeWith (fun _ => 0) (u := .u32) (writeCallerCell C (n := 1) (m := 1)
      (fun _ => .ok #v[cell]) (fun _ => .ok #v[cell])) x = .ok (x + 7) := by rfl'

/-- Read through an element pointer after writing a possibly coincident index through the handle. -/
private def writeElement (C : Cde) {n} (input : C.Exp .empty (.array n .u64)) (args : Vector (C.Exp .empty .index) 2) :
    C.Stm .empty .u64 :=
  let init := Cde.Initializer.array (n := 1) fun _ => .value (C.lit (k := .u64) 0)
  C.withArray init fun cells =>
    let index (i : C.Exp .empty .index) := C.checkFin 2 (C.weaken i)
    let value := C.getAtIndex (C.weaken input) (C.index 0)
    C.seq (C.arraySet cells (index args[0]) value)
      (C.ret (C.load (C.elementAddr (C.addr cells) (index args[1]))))

private def writeSpec (value : UInt64) (dst src : Bool) : UInt64 :=
  if dst == src then value else 0

example (value : UInt64) (dst src : Bool) :
    Semantics.execute (writeElement Semantics.backend (Semantics.array (t := .u64) #[value])
      #v[semIndex dst.toNat, semIndex src.toNat]) = .ok (writeSpec value dst src) := by
  have initOk : Vector.ofFnM (fun _ : Fin 2 => Except.ok (ε := Semantics.Fault) (0 : UInt64)) =
      .ok (Vector.ofFn fun _ : Fin 2 => (0 : UInt64)) := Vector.ofFnM_pure
  cases dst <;> cases src <;>
    simp [writeElement, Cde.withArray, Cde.newArray, Semantics.execute, Semantics.evalInitializer,
      Semantics.elementLocation, Cde.lit, initOk, writeSpec] <;> rfl

end LeanGenTests.Memory
