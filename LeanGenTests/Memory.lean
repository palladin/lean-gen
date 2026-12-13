import LeanGen.Kraken.Execute
import LeanGenTests.NativeCall
import LeanGenTests.Records
import LeanGenTests.Fixtures.Memory.Correctness
import Plausible.DeriveShrinkable

set_option autoImplicit false

namespace LeanGenTests.Memory

open LeanGen LeanGen.Testing LeanGenTests.Fixtures.Memory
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

example (C : Cde) {σ : Cde.Region} (xs : C.MutArray σ 2 .u32)
    (_ro : C.Exp σ (.array 2 .u32)) (_i : C.Exp σ (.fin 3)) : C.Stm σ .unit := by
  fail_if_success exact cde { _ro[0] := 5 }
  fail_if_success exact cde { xs[_i] := 5 }
  fail_if_success exact cde { xs[2] := 5 }
  exact cde { xs[0] := xs[1] }

-- Indexed assignment dispatches to the backend's array operation.
example (C : Cde) {σ : Cde.Region} {n : Cde.Dim} (xs : C.MutArray σ n .u32)
    (i : C.Exp σ (.fin n)) (v : C.Exp σ .u32) :
    (cde { xs[i] := v } : C.Stm σ .unit) = C.arraySet xs i v := rfl

example (C : Cde) {σ : Cde.Region} {n : Cde.Dim} (xs : C.MutArray σ n .u32)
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

private abbrev RowPtr (width : Cde.Dim) := Cde.Ty.ptr (.array width .u32) .empty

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

-- Both native arguments point into the same allocation. Observe the caller's cell after return.
#guard (do
  let f ← (AArch64Cde.compilePair "write_caller_cell" writeCallerCell).toOption
  let cells := Mem.storeInt (Mem.storeInt (w := 64) ∅ 0x100 4 35) 0x200 8 0x100
  let data := AArch64.machine { X0 := 1, X1 := 0x200, X2 := 1, X3 := 0x200 } cells
  let s ← (AArch64.Module.execute #[f] "write_caller_cell" data 256).toOption
  return (s.regs.X0, Mem.loadInt s.dmem 0x100 4)) == some (42, some 42)

private def checkCallerCell (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let word := NativeCall.InputElement.pointer .u32
  let c ← NativeCall.compileIndexedPairFunctions dir runner word word .u32 0
    #[runner.compiler.compilePair "write_caller_cell" writeCallerCell]
  let prop : Differential (UInt32 × UInt32) UInt32 (NativeCall.IndexedPairArgs UInt32 UInt32 0) UInt32 := {
    spec := fun (_, rhs) => rhs + 7
    adapter := ⟨fun (lhs, rhs) => ⟨⟨0, #[lhs], #[rhs]⟩, #v[]⟩, .ok⟩
    invokeMany := c.invokeMany }
  let report ← prop.run config #[(41, 0), (0, 0xffffffff), (7, 7)]
  checkReport "write_caller_cell" c runner config prop report

/-- The row length is a procedure parameter throughout all three local declarations. -/
private def rowPointerLocals (width : Cde.Dim) : Cde.PairKernel (RowPtr width) := fun C {_ _} xs _ =>
  C.letL (C.getAtIndex xs (C.index 0)) fun row =>
    C.newRef row fun p =>
      let initial := Cde.Initializer.array (n := 0) fun _ => .value (C.load p)
      C.newArray initial fun table =>
        let saved := C.arrayGet' (C.load table) (C.fin (0 : Fin 1))
        C.ret (C.getAtIndex (C.load saved) (C.index 0))

-- This valid byte offset is 2,250,000,000 and needs a target-width index.
private def largeFixedCell (C : Cde) : Native.Generator.MatrixKernel C (.fixed 50_000 50_000) .u8 .u8 :=
  fun matrix _ _ =>
    let row := C.fin (n := 50_000) ⟨45_000, by decide⟩
    let col := C.fin (n := 50_000) ⟨0, by decide⟩
    C.ret (C.arrayGet' (C.arrayGet' matrix row) col)

private def checkMemoryAssembly (runner : NativeCall.Runner) : IO Unit := do
  let functions ← IO.ofExcept (#[runner.compiler.compilePair "row_pointer_locals" (rowPointerLocals (.param 0)),
    runner.compiler.compilePair "later_row_bound" (rowPointerLocals (.param 1)),
    runner.compiler.compileIndexedArrays (count := 1) "indexed_row_bound" (fun xs ys _ =>
      rowPointerLocals (.param 2) runner.compiler.backend xs ys),
    runner.compiler.compileMatrix .u8 .u8 (.fixed 50_000 50_000) "large_fixed_cell" (largeFixedCell runner.compiler.backend)].mapM id)
  let code ← runner.target.render functions
  let output ← IO.Process.output {
    cmd := "cc", args := #["-c", "-x", "assembler", "-", "-o", "/dev/null"]
  } (some code)
  unless output.exitCode == 0 do
    throw <| IO.userError s!"Memory kernels ({runner.name}) failed to compile\n{output.stderr}"

/-- Exercise three subscripts through a stored pointer to an inline array. -/
private def cubeEntry (C : Cde) {n} (input : C.Exp .empty (.array n .u64))
    (_ : Vector (C.Exp .empty .index) 2) : C.Stm .empty .u64 :=
  let init := Cde.Initializer.array fun i : Fin 2 =>
    .array fun j : Fin 2 => .array fun k : Fin 2 =>
      let offset := C.index (4 * i.val + 2 * j.val + k.val) (by have := USize.le_size; omega)
      .value (C.getAtIndex input offset)
  C.newArray init fun cube =>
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

private def RaggedCase.lower (x : RaggedCase) : NativeCall.IndexedPairArgs UInt64 USize 2 :=
  let rows := x.rows
  let offsets := rowOffsets rows |>.map Nat.toUSize
  ⟨⟨0, rows.flatten, offsets⟩, #v[x.beforeRows.length.toUSize, x.beforeCell.length.toUSize]⟩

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
      Semantics.elementLocation,
      Semantics.readElement, Cde.lit, initOk, writeSpec] <;> rfl

private def checkMatrix (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let compiled ← NativeCall.compileMatrix dir runner .u64 .u64 .dynamic
    #[("matrix_at", Kernel.matrixAt runner.compiler.backend)]
  let reject := checkRejected compiled
  reject "column" ⟨⟨0, #[10, 11, 12, 13]⟩, #v[2, 2, 0, 2]⟩
  reject "row" ⟨⟨0, #[10, 11, 12, 13]⟩, #v[2, 2, 2, 0]⟩
  reject "capacity" ⟨⟨0, #[10, 11, 12]⟩, #v[2, 2, 0, 0]⟩
  reject "empty" ⟨⟨0, #[]⟩, #v[0, 3, 0, 0]⟩
  reject "overflow" ⟨⟨0, #[10]⟩, #v[USize.ofNat runner.maxIndex.val, 2, 0, 0]⟩
  let prop : Differential MatrixCase UInt64 (NativeCall.IndexedArgs UInt64 4) UInt64 := {
    spec := fun x => Spec.matrixAt x.lookup.matrix x.lookup.i x.lookup.j
    adapter := { lower := fun x => ⟨⟨0, x.lookup.matrix.flatten.toArray⟩,
      #v[x.rows.toUSize, x.cols.toUSize, x.lookup.i.val.toUSize, x.lookup.j.val.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[⟨2, 3, fixture⟩]
  checkReport "matrix_at" compiled runner config prop report

private def checkInline (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let _ : Plausible.Arbitrary (Lookup 2 3) := ⟨genLookup 2 3⟩
  let compiled ← NativeCall.compileIndexedArray dir runner .u64 .u64 2
    #[("inline_at", Kernel.inlineEntry runner.compiler.backend), ("write_element", writeElement runner.compiler.backend),
      ("cube_lookup", cubeEntry runner.compiler.backend)]
  let cube ← compiled.invokeMany #[⟨⟨2, #[10, 11, 12, 13, 14, 15, 16, 17]⟩, #v[0, 0]⟩]
  unless cube == #[28] do throw <| IO.userError s!"cube_lookup returned {cube}"
  let prop : Differential (Lookup 2 3) UInt64 (NativeCall.IndexedArgs UInt64 2) UInt64 := {
    spec := fun x => Spec.matrixAt x.matrix x.i x.j
    adapter := { lower := fun x => ⟨⟨0, x.matrix.flatten.toArray⟩, #v[x.i.val.toUSize, x.j.val.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let fixed ← NativeCall.compileMatrix dir runner .u64 .u64 (.fixed 2 3)
    #[("matrix_at_2x3", Kernel.matrixAt runner.compiler.backend)]
  let fixedProp := { prop with invokeMany := fixed.invokeMany }
  let fixedReport ← fixedProp.run config #[fixture]
  let matrixReads ← checkReport "matrix_at_2x3" fixed runner config fixedProp fixedReport
  let report ← prop.run config #[fixture]
  let reads ← checkReport "inline_at" compiled runner config prop report
  let _ : Plausible.Arbitrary (UInt64 × Bool × Bool) :=
    ⟨do return (← word64, ← Plausible.Arbitrary.arbitrary, ← Plausible.Arbitrary.arbitrary)⟩
  let writes : Differential (UInt64 × Bool × Bool) UInt64 (NativeCall.IndexedArgs UInt64 2) UInt64 := {
    spec := fun (value, dst, src) => writeSpec value dst src
    adapter := { lower := fun (value, dst, src) =>
                   ⟨⟨1, #[value]⟩, #v[dst.toNat.toUSize, src.toNat.toUSize]⟩
                 liftResult := .ok }
    invokeMany := compiled.invokeMany }
  let report ← writes.run config #[(17, true, true), (17, false, true)]
  return matrixReads + reads + (← checkReport "write_element" compiled runner config writes report)

private def checkRagged (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let compiled ← NativeCall.compileIndexedArrays dir runner (.scalar .u64) .index .u64 2
    #[("ragged_at", Kernel.raggedEntry runner.compiler.backend)]
  checkRejected compiled "reversed-offsets"
    ⟨⟨0, #[10, 11, 12], #[0, 3, 2]⟩, #v[1, 0]⟩
  let prop : Differential RaggedCase (Option UInt64) (NativeCall.IndexedPairArgs UInt64 USize 2) UInt64 := {
    spec := fun x => Spec.raggedAt x.rows x.beforeRows.length x.beforeCell.length
    adapter := { lower := RaggedCase.lower, liftResult := fun raw => .ok (some raw) }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[
    ⟨[], [], 0, [], []⟩, ⟨[[], [3, 5], []], [7, 11], 13, [], [[], [17]]⟩,
    ⟨[List.replicate 300 0], [], 0xffffffffffffffff, [], [[]]⟩]
  checkReport "ragged_at" compiled runner config prop report

private def checkRetarget (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let compiled ← NativeCall.compileProc dir runner "retarget" (Kernel.retargetProc runner.compiler.top)
  let prop : Differential (UInt32 × UInt32) (UInt32 × UInt32) (UInt32 × UInt32) UInt64 := {
    spec := fun (a, b) => Spec.retarget a b
    adapter := { lower := id, liftResult := fun raw => .ok (unpack raw) }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[(41, 0), (0, 0xffffffff), (0xffffffff, 7)]
  checkReport "retarget" compiled runner config prop report

private def checkSquareInPlace (dir : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let compiled ← NativeCall.compileMutArray dir runner "square_in_place" Kernel.squareInPlace
  let prop : Differential (List UInt32) (Nat × Array UInt32) (Array UInt32) (UInt64 × Array UInt32) := {
    spec := fun xs => Spec.squareInPlace xs.toArray
    adapter := { lower := List.toArray, liftResult := fun (count, ys) => .ok (count.toNat, ys) }
    invokeMany := compiled.invokeMany }
  let report ← prop.run config #[[], [2], [0, 1, 2, 3], [0xffffffff, 65536, 65535], [3, 5, 3, 7]]
  checkReport "square_in_place" compiled runner config prop report

/-- The right row count is also the width of both rectangular inputs. -/
private def corners : Cde.PairKernel (.array (.param 1) .u32) := fun C {_ _} left right =>
  let zero := C.index 0
  let last := fun n => C.sizeOps.distance (C.index 1) n
  let rows := C.arrayLen left
  let width := C.arrayLen right
  let finalRow := C.getAtIndex left (last rows)
  C.ret (C.cond (C.or (C.indexEq rows zero) (C.indexEq width zero)) (C.u32 7)
    (C.add (C.getAtIndex finalRow (last width)) (C.getAtIndex (C.getAtIndex right zero) zero)))

private def rectangle (rows : List UInt32) (width : Nat) : List (List UInt32) :=
  rows.map fun seed => (List.range width).map fun column => seed + column.toUInt32

private def checkRows (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let C := runner.compiler.top
  let length := C.argArray (k := .u32) "row" fun xs =>
    C.procBody (C.ret (C.cast .u32 (C.sizeOps.toUInt64 (C.arrayLen xs))))
  -- The raw caller normally names its left buffer length nl.
  let lengthRef ← IO.ofExcept ((C.define "nl" length).run)
  let dependencies ← IO.ofExcept (runner.compiler.compileModule (C.define "nl" length))
  let forward (width : Cde.Dim) (name : String) := runner.compiler.compileIndexedArrays
    (α := .array width .u32) (β := .array width .u32) (count := 0) name fun xs _ _ =>
      C.ret (lengthRef (C.getAtIndex xs (C.index 0)))
  let emptyShape : Cde.PairKernel (.array 0 .u32) := fun c {_ _} xs ys =>
    c.ret (c.cast .u32 (c.add (c.sizeOps.toUInt64 (c.arrayLen xs)) (c.sizeOps.toUInt64 (c.arrayLen ys))))
  let badCell : Cde.PairKernel (.array 0 .u32) := fun c {_ _} xs _ =>
    c.ret (c.getAtIndex (c.getAtIndex xs (c.index 0)) (c.index 0))
  let compiled ← NativeCall.compileIndexedPairFunctions dir runner (.scalar .u32) (.scalar .u32) .u32 2 #[
    runner.compiler.compilePair "corners" corners, runner.compiler.compilePair "empty_shape" emptyShape,
    forward 0 "forward_empty", forward (.param 1) "forward_dynamic",
    runner.compiler.compilePair "empty_cell" badCell] dependencies
  let inputs (x : List UInt32 × List UInt32) :=
    let xs := x.1.take 6
    let ys := x.2.take 6
    (rectangle xs ys.length, rectangle ys ys.length)
  let test : Differential (List UInt32 × List UInt32) UInt32 (NativeCall.IndexedPairArgs UInt32 UInt32 2) UInt32 := {
    spec := fun x => Id.run do
      let (xs, ys) := inputs x
      if let some a := xs.getLast? >>= List.getLast? then
        if let some b := ys.head? >>= List.head? then return a + b
      return 7
    adapter := ⟨fun x =>
      let (xs, ys) := inputs x
      ⟨.ofLists 0 (xs.flatten, ys.flatten), #v[xs.length.toUSize, ys.length.toUSize]⟩, .ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config #[([], []), ([5, 6, 9], []), ([], [1, 2]), ([10, 20], [3, 5, 7])]
  let valid ← checkReport "corners" compiled runner config test report
  let empty (i : Nat) (nl nr : USize) : NativeCall.IndexedPairArgs UInt32 UInt32 2 := ⟨⟨i, #[], #[]⟩, #v[nl, nr]⟩
  let widths ← compiled.invokeMany #[empty 1 3 5, empty 2 3 5, empty 3 3 0,
    ⟨⟨3, #[1, 2], #[3, 4, 5, 6]⟩, #v[1, 2]⟩]
  unless widths == #[8, 0, 0, 2] do throw (IO.userError s!"Incorrect rectangular shapes: {widths}")
  checkRejected compiled "row-outside-empty-outer" (empty 2 0 3)
  checkRejected compiled "cell-in-empty-row" (empty 4 3 5)
  checkRejected compiled "short-left-buffer" ⟨⟨0, #[1], #[1, 2, 3, 4]⟩, #v[1, 2]⟩
  checkRejected compiled "short-right-buffer" ⟨⟨0, #[], #[1]⟩, #v[0, 2]⟩
  checkRejected compiled "shape-product-overflow" (empty 0 (USize.ofNat runner.maxIndex.val) 2)
  return valid + widths.size

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) : IO Nat := do
  checkMemoryAssembly runner
  let caller ← checkCallerCell dir runner config
  let rows ← checkRows dir runner config
  let matrix ← checkMatrix dir runner config
  let fixed ← checkInline dir runner config
  let ragged ← checkRagged dir runner config
  let records ← Records.check dir runner config
  let inPlace ← checkSquareInPlace dir runner config
  return caller + rows + matrix + fixed + ragged + records + inPlace + (← checkRetarget dir runner config)

end LeanGenTests.Memory
