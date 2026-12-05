import LeanGenTests.CCall
import LeanGen.Examples.Memory.Correctness
import Plausible.DeriveShrinkable

set_option autoImplicit false

namespace LeanGenTests.Memory

open LeanGen LeanGen.Testing LeanGen.Examples.Memory
open scoped LeanGen.Cde

-- A freshly allocated cell's region cannot appear in the result of its binder.
example (C : Cde) : C.Stm Unit .u32 := by
  fail_if_success
    have escaped : C.Stm Unit (.ptr .u32 (.local .u32 .root)) :=
      C.newRef (C.u32 0) fun p => C.ret p
  exact C.ret (C.u32 0)

-- A pointer to an enclosing local survives a shorter-lived inner cell.
example (C : Cde) (x : C.Local (UInt32 × Unit) .u32) :
    C.Stm (UInt32 × Unit) (.ptr .u32 (.local .u32 .root)) :=
  let p := C.addr x
  C.newRef (C.u32 1) fun _ => C.ret (C.weaken p)

-- The pointer cell p belongs to the outer scope. It can still hold x after weakening.
example (C : Cde) : C.Stm Unit .unit :=
  C.withLocal (C.u32 0) fun x =>
    let original := C.addr x
    C.withLocal original fun p =>
      C.withLocal (C.u32 1) fun inner => by
        fail_if_success exact C.assign (C.weakenLocal p) (C.addr inner)
        fail_if_success exact C.store (C.weaken (C.addr p)) (C.addr inner)
        exact C.assign (C.weakenLocal p) (C.weaken (C.weaken original))

-- Each coordinate belongs to the array expression on its left.
example (C : Cde) {σ : Type} (a : C.Exp σ (.array 2 (.array 3 .u64)))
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

example : Semantics.backend.checkFin 3 (semIndex 3) () = .error .outOfBounds := rfl
example : Semantics.backend.checkFin 0 (semIndex 0) () = .error .outOfBounds := rfl
example : Semantics.backend.indexMulAdd (semIndex (2^64 - 1)) (semIndex 2) (semIndex 1)
    (semIndex (2^64 - 1)) () = .error .outOfBounds := rfl

example (C : Cde) (empty : C.Exp Unit (.array 0 .u64)) : C.Stm Unit .unit := by
  fail_if_success have _ : Cde.Initializer (C.Exp Unit) (.array 0 .u64) := .array fun _ => .value (C.lit 0)
  fail_if_success have _ : C.Exp Unit (.array 3 .u64) → C.Stm Unit (.array 3 .u64) := C.ret
  exact C.forFin 0 fun i => C.letL (C.arrayGet' empty i) fun _ => C.unit

private def nestedLookup (C : Cde) {σ : Type} [Cde.RegionOf C.sizes σ]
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
    (Semantics.backendWith env).checkFin (.param k) (fun _ : Unit => .ok (env k)) () =
      .error .outOfBounds := by simp; rfl

private abbrev RowPtr := Cde.Ty.ptr (.array (.param 0) .u32) .root

/-- The row length is a procedure parameter throughout all three local declarations. -/
private def rowPointerLocals : Cde.PairKernel RowPtr := fun C {_ _} xs _ =>
  C.letL (C.getAtIndex xs (C.index 0)) fun row =>
    C.newRef row fun p =>
      let initial := Cde.Initializer.array (n := 0) fun _ => .value (C.load p)
      C.newArray (.ptr (.array (.scalar .u32))) initial fun table =>
        let saved := C.arrayGet' (C.load table) (C.fin (0 : Fin 1))
        C.ret (C.getAtIndex (C.load saved) (C.index 0))

private def checkRowPointerLocals (mode : CCall.CompilerMode) : IO Unit := do
  let code := CCde.preamble ++
    CCde.renderPair (α := RowPtr) (.ptr (.array (.scalar .u32))) "row_pointer_locals" rowPointerLocals
  let compiler := (← IO.getEnv "CC").getD "cc"
  let output ← IO.Process.output {
    cmd := compiler
    args := mode.flags ++ #["-std=c11", "-pedantic-errors", "-fsyntax-only", "-x", "c", "-"]
  } (some code)
  unless output.exitCode == 0 do
    throw <| IO.userError s!"row_pointer_locals ({mode.name}) failed to compile\n{output.stderr}"

/-- Exercise three subscripts through a stored pointer to an inline array. -/
private def cubeEntry (C : Cde) {n} (input : C.Exp Unit (.array n .u64))
    (_ : Vector (C.Exp Unit .index) 2) : C.Stm Unit .u64 :=
  let init := Cde.Initializer.array fun i : Fin 2 =>
    .array fun j : Fin 2 => .array fun k : Fin 2 =>
      let offset := C.index (4 * i.val + 2 * j.val + k.val) (by have := USize.le_size; omega)
      .value (C.getAtIndex input offset)
  C.newArray (.array (.array (.scalar .u64))) init fun cube =>
    C.newRef cube fun p => nestedLookup C (C.load (C.load p))

private structure Lookup (rows cols : Nat) where
  matrix : Vector (Vector UInt64 cols) rows
  i : Fin rows
  j : Fin cols
  deriving Repr

private def coord (n : Nat) [NeZero n] : Plausible.Gen (Fin n) := do
  let i ← Plausible.Gen.choose Nat 0 (n - 1) (Nat.zero_le _)
  return ⟨i.val, by have := i.property.2; have := NeZero.ne n; omega⟩

private def word64 : Plausible.Gen UInt64 := do
  let bits ← Plausible.Gen.choose Nat 0 (UInt64.size - 1) (Nat.zero_le _)
  return bits.val.toUInt64

private def genLookup (rows cols : Nat) [NeZero rows] [NeZero cols] :
    Plausible.Gen (Lookup rows cols) := do
  let matrix ← Vector.ofFnM fun _ => Vector.ofFnM fun _ => word64
  return ⟨matrix, ← coord rows, ← coord cols⟩

private instance {r c : Nat} : Plausible.Shrinkable (Lookup r c) where
  shrink x := Id.run do
    let vals := Plausible.Shrinkable.shrink x.matrix[x.i][x.j]
    let entries := vals.map fun v => { x with matrix := x.matrix.set x.i (x.matrix[x.i].set x.j v) }
    let rows := (Plausible.Shrinkable.shrink x.i.val).filterMap fun i =>
      if h : i < r then some { x with i := ⟨i, h⟩ } else none
    let cols := (Plausible.Shrinkable.shrink x.j.val).filterMap fun j =>
      if h : j < c then some { x with j := ⟨j, h⟩ } else none
    return rows ++ cols ++ entries

private structure MatrixCase where
  rows : Nat
  cols : Nat
  lookup : Lookup rows cols
  deriving Repr

private instance : Plausible.Arbitrary MatrixCase where
  arbitrary := do
    let r ← Plausible.Gen.choose Nat 0 7 (by decide)
    let c ← Plausible.Gen.choose Nat 0 7 (by decide)
    return ⟨r.val + 1, c.val + 1, ← genLookup (r.val + 1) (c.val + 1)⟩

private instance : Plausible.Shrinkable MatrixCase where
  shrink x :=
    let q := x.lookup
    let rows := if x.rows > 1 then [⟨1, x.cols, #v[q.matrix[q.i]], 0, q.j⟩] else []
    let cols := if x.cols > 1 then [⟨x.rows, 1, q.matrix.map (fun v => #v[v[q.j]]), q.i, 0⟩] else []
    rows ++ cols ++ ((Plausible.Shrinkable.shrink q).map fun v => { x with lookup := v })

private def fixture : Lookup 2 3 := ⟨#v[#v[10, 11, 12], #v[20, 21, 22]], 1, 0⟩

/-- Splitting at a chosen cell keeps its coordinates valid as Plausible shrinks the rows. -/
private structure RaggedCase where
  beforeRows : List (List UInt64)
  beforeCell : List UInt64
  cell : UInt64
  afterCell : List UInt64
  afterRows : List (List UInt64)
  deriving Repr, Plausible.Shrinkable

private def RaggedCase.rows (x : RaggedCase) : Array (Array UInt64) :=
  (x.beforeRows ++ [x.beforeCell ++ x.cell :: x.afterCell] ++ x.afterRows)
    |>.map List.toArray
    |>.toArray

private instance : Plausible.Arbitrary RaggedCase where
  arbitrary := Plausible.Gen.resize (min 8) do
    let row := Plausible.Gen.listOf word64
    return ⟨← Plausible.Gen.listOf row, ← row, ← word64, ← row, ← Plausible.Gen.listOf row⟩

private def RaggedCase.lower (x : RaggedCase) : CCall.IndexedPairArgs UInt64 USize 2 :=
  let rows := x.rows
  let offsets := rowOffsets rows |>.map Nat.toUSize
  ⟨⟨0, rows.flatten, offsets⟩, #v[x.beforeRows.length.toUSize, x.beforeCell.length.toUSize]⟩

/-- Observe a write through one element pointer by loading through a second one. -/
private def writeElement (C : Cde) {n} (input : C.Exp Unit (.array n .u64)) (args : Vector (C.Exp Unit .index) 2) :
    C.Stm Unit .u64 :=
  let init := Cde.Initializer.array (n := 1) fun _ => .value (C.lit (k := .u64) 0)
  C.newArray (.scalar .u64) init fun cells =>
    let element (i : C.Exp Unit .index) := C.elementAddr cells (C.checkFin 2 (C.weaken i))
    let value := C.getAtIndex (C.weaken input) (C.index 0)
    C.seq (C.store (element args[0]) value) (C.ret (C.load (element args[1])))

private def writeSpec (value : UInt64) (dst src : Bool) : UInt64 :=
  if dst == src then value else 0

example (value : UInt64) (dst src : Bool) :
    Semantics.execute (writeElement Semantics.backend (Semantics.array (t := .u64) #[value])
      #v[semIndex dst.toNat, semIndex src.toNat]) = .ok (writeSpec value dst src) := by
  have initOk : Vector.ofFnM (fun _ : Fin 2 => Except.ok (ε := Semantics.Fault) (0 : UInt64)) =
      .ok (Vector.ofFn fun _ : Fin 2 => (0 : UInt64)) := Vector.ofFnM_pure
  cases dst <;> cases src <;>
    simp [writeElement, Semantics.execute, Semantics.evalInitializer, Semantics.elementLocation,
      Semantics.readElement, Cde.lit, initOk, writeSpec] <;> rfl

/-- Invalid raw coordinates and malformed buffers must be rejected before the first load. -/
private def checkRejected {Args Result : Type} (compiled : CCall.Compiled Args Result)
    (encode : Array Args → String) (name : String) (args : Args) : IO Unit := do
  let request := compiled.executable.withFileName s!"reject-{name}.txt"
  IO.FS.writeFile request (encode #[args])
  let output ← IO.Process.output { cmd := compiled.executable.toString, args := #[request.toString] }
  let aborted := if System.Platform.isWindows then 3 else 134
  unless output.exitCode == aborted do
    throw <| IO.userError s!"{name}: expected SIGABRT, received exit {output.exitCode}\n{output.stderr}"
  IO.FS.removeFile request

private def checkMatrix (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) :
    IO Nat := do
  let compiled ← CCall.compileMatrix dir mode .u64 .u64 .dynamic
    #[("matrix_at", Kernel.matrixAt CCde.backend)]
  let reject := checkRejected compiled (CCall.encodeIndexed .u64)
  reject "column" ⟨⟨0, #[10, 11, 12, 13]⟩, #v[2, 2, 0, 2]⟩
  reject "row" ⟨⟨0, #[10, 11, 12, 13]⟩, #v[2, 2, 2, 0]⟩
  reject "capacity" ⟨⟨0, #[10, 11, 12]⟩, #v[2, 2, 0, 0]⟩
  reject "empty" ⟨⟨0, #[]⟩, #v[0, 3, 0, 0]⟩
  reject "overflow" ⟨⟨0, #[10]⟩, #v[USize.ofNat (USize.size - 1), 2, 0, 0]⟩
  let prop : Differential MatrixCase UInt64 (CCall.IndexedArgs UInt64 4) UInt64 := {
    spec := fun x => Spec.matrixAt x.lookup.matrix x.lookup.i x.lookup.j
    adapter := { lower := fun x => ⟨⟨0, x.lookup.matrix.flatten.toArray⟩,
      #v[x.rows.toUSize, x.cols.toUSize, x.lookup.i.val.toUSize, x.lookup.j.val.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[⟨2, 3, fixture⟩]
  checkReport "matrix_at" compiled (CCall.encodeIndexed .u64) mode config prop report

private def checkInline (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) :
    IO Nat := do
  let _ : Plausible.Arbitrary (Lookup 2 3) := ⟨genLookup 2 3⟩
  let compiled ← CCall.compileIndexedArray dir mode .u64 .u64 2
    #[("inline_at", Kernel.inlineEntry CCde.backend), ("write_element", writeElement CCde.backend),
      ("cube_lookup", cubeEntry CCde.backend)]
  let cube ← compiled.invokeMany #[⟨⟨2, #[10, 11, 12, 13, 14, 15, 16, 17]⟩, #v[0, 0]⟩]
  unless cube == #[28] do throw <| IO.userError s!"cube_lookup returned {cube}"
  let prop : Differential (Lookup 2 3) UInt64 (CCall.IndexedArgs UInt64 2) UInt64 := {
    spec := fun x => Spec.matrixAt x.matrix x.i x.j
    adapter := { lower := fun x => ⟨⟨0, x.matrix.flatten.toArray⟩, #v[x.i.val.toUSize, x.j.val.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let fixed ← CCall.compileMatrix dir mode .u64 .u64 (.fixed 2 3)
    #[("matrix_at_2x3", Kernel.matrixAt CCde.backend)]
  let fixedProp := { prop with invokeMany := fixed.invokeMany }
  let fixedReport ← fixedProp.run config #[fixture]
  let matrixReads ← checkReport "matrix_at_2x3" fixed (CCall.encodeIndexed .u64) mode config fixedProp fixedReport
  let report ← prop.run config #[fixture]
  let reads ← checkReport "inline_at" compiled (CCall.encodeIndexed .u64) mode config prop report
  let _ : Plausible.Arbitrary (UInt64 × Bool × Bool) :=
    ⟨do return (← word64, ← Plausible.Arbitrary.arbitrary, ← Plausible.Arbitrary.arbitrary)⟩
  let writes : Differential (UInt64 × Bool × Bool) UInt64 (CCall.IndexedArgs UInt64 2) UInt64 := {
    spec := fun (value, dst, src) => writeSpec value dst src
    adapter := { lower := fun (value, dst, src) =>
                   ⟨⟨1, #[value]⟩, #v[dst.toNat.toUSize, src.toNat.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let report ← writes.run config #[(17, true, true), (17, false, true)]
  return matrixReads + reads + (← checkReport "write_element" compiled (CCall.encodeIndexed .u64) mode config writes report)

private def checkRagged (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) :
    IO Nat := do
  let compiled ← CCall.compileIndexedArrays dir mode (.scalar .u64) .index .u64 2
    #[("ragged_at", Kernel.raggedEntry CCde.backend)]
  checkRejected compiled (CCall.encodeIndexedPairs (.scalar .u64) .index) "reversed-offsets"
    ⟨⟨0, #[10, 11, 12], #[0, 3, 2]⟩, #v[1, 0]⟩
  let prop : Differential RaggedCase (Option UInt64) (CCall.IndexedPairArgs UInt64 USize 2) UInt64 := {
    spec := fun x => Spec.raggedAt x.rows x.beforeRows.length x.beforeCell.length
    adapter := { lower := RaggedCase.lower, liftResult := fun raw => .ok (some raw) }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[
    ⟨[], [], 0, [], []⟩, ⟨[[], [3, 5], []], [7, 11], 13, [], [[], [17]]⟩,
    ⟨[List.replicate 300 0], [], 0xffffffffffffffff, [], [[]]⟩]
  checkReport "ragged_at" compiled (CCall.encodeIndexedPairs (.scalar .u64) .index) mode config prop report

private def checkRetarget (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) :
    IO Nat := do
  let compiled ← CCall.compileArray dir mode .u32 .u64 #[("retarget", Kernel.retargetEntry CCde.backend)]
  let prop : Differential (UInt32 × UInt32) (UInt32 × UInt32) (CCall.ArrayArgs UInt32) UInt64 := {
    spec := fun (a, b) => Spec.retarget a b
    adapter := { lower := fun (a, b) => ⟨0, #[a, b]⟩, liftResult := fun raw => .ok (unpack raw) }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[(41, 0), (0, 0xffffffff), (0xffffffff, 7)]
  checkReport "retarget" compiled (CCall.encodeTyped .u32) mode config prop report

def check (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) : IO Nat := do
  checkRowPointerLocals mode
  let matrix ← checkMatrix dir mode config
  let fixed ← checkInline dir mode config
  let ragged ← checkRagged dir mode config
  return matrix + fixed + ragged + (← checkRetarget dir mode config)

end LeanGenTests.Memory
