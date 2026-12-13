import LeanGen.Examples
import LeanGen.Examples.Mandelbrot.Viewer.Compile
import LeanGenTests.Storage
import LeanGen.Kraken.Execute
import LeanGen.Kraken.KernelPreservation
import LeanGen.Kraken.MutArrayPreservation
import LeanGen.Kraken.ExecutePreservation
import LeanGen.Testing.NativeCall
import LeanGenTests.Fixtures

set_option autoImplicit false

namespace LeanGenTests.KrakenModel
open LeanGen LeanGen.AArch64

-- The proof applies to arbitrary signatures and kernels without a per-kernel
-- simulation premise or a selection hypothesis.
example {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String} {fs : AArch64.Module}
    (p : CdeTop.Kernel ps r) (compiled : AArch64Cde.compileKernel name p = .ok fs) :
    Preservation.Agrees (ps := ps) (k := r) name fs (Semantics.evalKernel p) :=
  compileKernel_correct p compiled

-- Check the linked AArch64 kernels and the imported scalar signature on every host.
open LeanGen.Examples.Mandelbrot in
#guard (do
  let (fast, ref) ← Viewer.compile .aarch64
  let optimized ← Optimized.compile AArch64.generator "mandelbrot_native"
  unless fast.code == optimized.code do throw "Expected the optimized Cde renderer"
  AArch64.Module.check #[(Optimized.sample AArch64.generator).function, fast, ref] :
    Except String Unit).isOk

open LeanGen.Examples.Mandelbrot in
example {fs : AArch64.Module}
    (compiled : AArch64Cde.compileKernel "mandelbrot" Kernel.escapeProc = .ok fs) :
    Preservation.Agrees (ps := [.base .f32, .base .f32, .base .u32]) (k := .u32)
      "mandelbrot" fs (fun (x,y,n) => .ok (Spec.escape x y n)) :=
  compileKernel_spec Kernel.escapeProc (fun (x,y,n) => Spec.escape x y n) compiled
    (fun (x,y,n) => escape_correct x y n)

-- The two writes go through a retargeted pointer to a pointer. Check that the
-- general theorem composes with the ordinary Lean result for all input pairs.
example : ∃ fs, AArch64Cde.compileKernel "retarget" Fixtures.Memory.Kernel.retargetProc = .ok fs ∧
    Preservation.Agrees (ps := [.base .u32, .base .u32]) (k := .u64) "retarget" fs
      (fun ab => .ok (ab.1.toUInt64 * 4294967296 + ab.2.toUInt64)) := by
  have success : (AArch64Cde.compileKernel "retarget" Fixtures.Memory.Kernel.retargetProc).isOk := by
    rfl'
  cases h : AArch64Cde.compileKernel "retarget" Fixtures.Memory.Kernel.retargetProc with
  | error msg => rw [h] at success; contradiction
  | ok fs =>
    refine ⟨fs,rfl, compileKernel_spec Fixtures.Memory.Kernel.retargetProc
      (fun ab => ab.1.toUInt64 * 4294967296 + ab.2.toUInt64) h ?_⟩
    rintro ⟨a,b⟩
    rfl

-- The in-place compiler returns a count and updates exactly the input array.
private theorem squareInPlace_agrees : ∃ f, AArch64Cde.compileMutArray "square_in_place" Fixtures.Memory.Kernel.squareInPlace = .ok f ∧
    MutArrayAgrees .u32 .u64 "square_in_place" f (fun xs =>
      .ok ((Fixtures.Memory.Spec.squareInPlace xs).1.toUInt64, (Fixtures.Memory.Spec.squareInPlace xs).2)) := by
  have success : (AArch64Cde.compileMutArray "square_in_place" Fixtures.Memory.Kernel.squareInPlace).isOk := by
    rfl'
  cases h : AArch64Cde.compileMutArray "square_in_place" Fixtures.Memory.Kernel.squareInPlace with
  | error msg => rw [h] at success; contradiction
  | ok f =>
    exact ⟨f,rfl, compileMutArray_spec Fixtures.Memory.Kernel.squareInPlace
      (fun xs => ((Fixtures.Memory.Spec.squareInPlace xs).1.toUInt64, (Fixtures.Memory.Spec.squareInPlace xs).2))
      h Fixtures.Memory.squareInPlace_correct⟩

-- The returned machine state contains both the result and the caller's
-- updated buffer, for every input and every sufficient fuel budget.
open Std.ExtHashMap Fixtures.Memory in
example : ∃ f, AArch64Cde.compileMutArray "square_in_place" Kernel.squareInPlace = .ok f ∧
    ∃ bytes, ∀ (xs : Array UInt32) (d : MachineData) (rest : DataMem),
      let addr := d.regs.X1.toBitVec
      d.regs.X0.toNat = xs.size → xs.size * 4 ≤ 2^64 →
      Runner.Ready bytes (Eq ((Preservation.packed .u32 xs).At addr) ⋆ Eq rest) d →
      ∃ final bs, Finishes (Module.execute #[f] "square_in_place" d) (.ok final) ∧
        final.regs.X0 = (Spec.squareInPlace xs).1.toUInt64 ∧
        Preservation.representsArray .u32 (Spec.squareInPlace xs).2 bs ∧
        Runner.Restores bytes (Eq (bs.At addr) ⋆ Eq rest) d final := by
  obtain ⟨f, compiled, _⟩ := squareInPlace_agrees
  obtain ⟨bytes, _, _, proof⟩ := compileMutArray_execute_correct Kernel.squareInPlace compiled
  refine ⟨f, compiled, bytes, ?_⟩
  intro xs d rest addr len fit ready
  have obs := proof xs d rest len fit ready
  rw [squareInPlace_correct] at obs
  obtain ⟨final, ⟨bs, _, contents, saved, value⟩, done⟩ := obs
  rw [Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits] at value
  exact ⟨final, bs, done, value, contents, saved⟩

-- Internal labels must remain unique across functions and disjoint from
-- the four external entries, even if the public procedure names are valid.
private def labelled (name localName : String) : AArch64.Function :=
  ⟨name, ⟨#[], .scalar .u64⟩, [.label name, .label localName, instr (.RET .X30)], #[]⟩

#guard (Module.check #[labelled "first" ".L_first_0", labelled "second" ".L_second_0"]).isOk
#guard !(Module.check #[labelled "first" ".L_same", labelled "second" ".L_same"]).isOk
#guard !(Module.check #[labelled "first" "abort"]).isOk
#guard !(Module.check #[labelled "first" "lean_gen_f32"]).isOk

-- The five host boundaries occupy twenty bytes. A word lets us test the
-- exact bound without allocating an enormous byte array.
#guard CodeLayout.byteSize runtimeStubs == 20
#guard CodeLayout.byteSize [.label "x", .byteArray ⟨#[1, 2, 3]⟩, instr (.RET .X30)] == 7
#guard (CodeLayout.check [.word (2^64 - 21) (.int64 0)]).isOk
#guard !(CodeLayout.check [.word (2^64 - 20) (.int64 0)]).isOk

-- One instruction uses exactly one fuel unit. Reaching abort on the last
-- step must be observable, and falling through cannot count as a return.
private def runOne (op : Operation .W64) (fuel : Nat) : Except String UInt64 := do
  let f : AArch64.Function :=
    ⟨"single", ⟨#[.scalar .u64], .scalar .u64⟩, [.label "single", instr op], #[]⟩
  let result ← Module.execute #[f] "single" (machine { X0 := 17, X30 := 42 } ∅ 0) fuel
  return result.regs.X0

#guard runOne (.RET .X30) 0 matches .error "out of fuel"
#guard (runOne (.RET .X30) 1).toOption == some 17
#guard runOne (.BL (.label "abort")) 0 matches .error "out of fuel"
#guard runOne (.BL (.label "abort")) 1 matches .error "aborted"
#guard runOne (.BL (.label "abort")) 50 matches .error "aborted"
#guard runOne (.ADD_e .X0 .X0 1) 1 matches .error "aborted"
#guard [0, 1, 2, 1000].all fun n => runOne (.B (.label "single")) n matches .error "out of fuel"

private def readFirst : CdeTop.Kernel [.array .u64] .u64 := .of fun C =>
  C.argArray .read "xs" fun xs => C.procBody (C.ret (C.getAtIndex xs (C.index 0)))

-- The entry can branch to abort. The compiler supplies the layout and the
-- runner supplies the abort label, so no additional runtime proof is needed.
example : ∃ (fs : AArch64.Module) (h : AArch64Cde.compileKernel "read_first" readFirst = .ok fs),
    instr (.BL (.label "abort")) ∈ fs.program ∧
    ∃ bytes, Preservation.RunsKernel (ps := [.array .u64]) (k := .u64)
      (AArch64Cde.compileKernel_layout h).runnerImage bytes 0 (Semantics.evalKernel readFirst) := by
  letI : BEq Directive := instBEqOfDecidableEq
  have checked : (AArch64Cde.compileKernel "read_first" readFirst >>= fun fs =>
      pure (decide (instr (.BL (.label "abort")) ∈ fs.program))) =
      .ok true := by rfl'
  obtain ⟨fs, h, hit⟩ := CdeTop.exists_of_bind_eq_ok checked
  obtain ⟨bytes, _, _, _, run⟩ := compileKernel_image_correct readFirst h
  exact ⟨fs, h, of_decide_eq_true (Except.ok.inj hit), bytes, run⟩

-- The illustrated loop is a concrete well-formed image with no external calls.
example (base : Int64) :
    Preservation.RuntimeLinked
      ⟨Fixtures.SumOfSquares.KrakenProof.program,
        Fixtures.SumOfSquares.KrakenProof.layout base, .linked⟩ 0 := by
  apply Preservation.RuntimeLinked.of_no_calls <;>
    simp [Fixtures.SumOfSquares.KrakenProof.program, instr]

-- The theorem establishes compilation as well as equality on every input.
-- Exercise selection at both sides of the 12-bit immediate boundary.
section
open scoped LeanGen.Cde

-- A byte array can start unaligned and end in the middle of a machine word.
-- Leave the two neighbouring bytes outside the borrowed buffer.
private def doubleBytes : CdeTop.MutArrayKernel .u8 .u64 := .argMutArray fun C {n} {_} xs =>
  cde {
    C.forFin n fun i => cde {
      let x := xs[i]
      xs[i] := x + x
    }
    return C.sizeOps.toUInt64 (C.dim n)
  }

private def checkBytes (xs expected : List UInt8) : Except String Bool := do
  let f ← AArch64Cde.compileMutArray "double_bytes" doubleBytes
  let start := machine { X0 := xs.length.toUInt64, X1 := 0x101 } ((17 :: xs ++ [42]).At 0x100)
  let final ← Module.execute #[f] "double_bytes" start 700
  return final.regs.X0 == xs.length.toUInt64 &&
    Mem.loadBytes final.dmem 0x100 (xs.length + 2) == some (17 :: expected ++ [42])

#guard (checkBytes [] []).toOption == some true
#guard (checkBytes [255, 0, 1, 128, 5, 6, 7, 8, 9] [254, 0, 2, 0, 10, 12, 14, 16, 18]).toOption == some true

private def nested : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x =>
    C.procBody <| cde { return (x * x + 4095) * (x * x + 4095) + 1 }

example : ∃ fs, AArch64Cde.compileKernel "nested" nested = .ok fs ∧
    Leaf.Agrees fs.program "nested" (Semantics.evalKernel nested) := by
  obtain ⟨fs, compiled, _, agrees⟩ :=
    Leaf.kernel_correct nested "nested" (by constructor <;> rfl')
  exact ⟨fs, compiled, agrees⟩

private def shifted (n : UInt64) : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x => C.procBody <| C.ret (C.add x (C.lit n))

example : ¬ Leaf.Selected "shifted" (shifted 4096) := by
  intro h
  exact Bool.false_ne_true h.2

end

private def sum (n : UInt64) (xs : List UInt64) : Except String UInt64 := do
  let p ← AArch64Cde.compileKernel "sum_squares" Fixtures.SumOfSquares.Kernel.sumOfSquaresProc
  let memory := (xs.flatMap UInt64.toBytes).At (w := 64) 0x100
  let s ← p.execute "sum_squares" (machine { X0 := n, X1 := 0x100 } memory) 300
  unless s.regs.SP == 0x100000 && s.regs.X29 == 0 do throw "Stack frame was not restored"
  return s.regs.X0

#guard (sum 0 []).toOption == some 0
#guard (sum 3 [1, 2, 3]).toOption == some 14
#guard sum 1 [] matches .error _

-- Execute the actual handwritten AST on every host. The zero-length
-- branch must return without touching memory, even with no stack supplied.
private def fastSum (xs : List UInt64) (fuel : Nat) : Except String UInt64 := do
  let memory := (xs.flatMap UInt64.toBytes).At (w := 64) 0x100
  let start := machine { X0 := xs.length.toUInt64, X1 := 0x100 } memory 0
  let fs : AArch64.Module := #[Fixtures.SumOfSquares.Optimized.function]
  let s ← fs.execute "sum_squares_fast" start fuel
  return s.regs.X0

#guard (fastSum [] 4).toOption == some 0
#guard fastSum [1, 2, 3] 15 matches .error "out of fuel"
#guard (fastSum [1, 2, 3] 16).toOption == some 14
#guard (fastSum [0xffffffffffffffff, 0x100000000] 12).toOption == some 1

private def quotient (a b : UInt64) : Option UInt64 := do
  let C := AArch64Cde.top
  let proc := C.argBase (k := .i8) "a" fun x => C.argBase "b" fun y =>
    C.procBody (C.ret (C.div x y))
  let p ← (AArch64Cde.compileModule (C.define "quotient" proc)).toOption
  let s ← (p.execute "quotient" (machine { X0 := a, X1 := b }) 40).toOption
  return s.regs.X0

#guard quotient 249 2 == some 253
#guard quotient 128 255 == some 128
#guard quotient 128 0 == some 0

-- Observe both the scalar return and the caller's storage after a writable call.
#guard (do
  let f ← AArch64Cde.compileMutArray "square_in_place" Fixtures.Memory.Kernel.squareInPlace
  let xs : Array UInt32 := #[3, 0xffffffff, 65536]
  let start := machine { X0 := 3, X1 := 0x100 } ((xs.toList.flatMap UInt32.toBytes).At 0x100)
  let final ← Module.execute #[f] "square_in_place" start 300
  let expected := Fixtures.Memory.Spec.squareInPlace xs
  return final.regs.X0 == expected.1.toUInt64 &&
    Mem.loadBytes final.dmem 0x100 12 == some (expected.2.toList.flatMap UInt32.toBytes)
  ).toOption == some true

-- Exercise external arithmetic, conversion and the shared call/return protocol.
#guard (do
  let f ← AArch64Cde.compileArrays .i16 .f32 .u64 "sum_levels"
    (Fixtures.MixedScalars.Kernel.sumLevels AArch64Cde.backend)
  let memory := Mem.storeInt (Mem.storeInt (w := 64) ∅ 0x100 2 7) 0x200 4 0x3f000000
  let start := machine { X0 := 1, X1 := 0x100, X2 := 1, X3 := 0x200 } memory
  let final ← Module.execute #[f] "sum_levels" start 500
  return final.regs.X0
  ).toOption == some 3

-- At the helper entry BL has already run. One unit of fuel must suffice
-- to produce the result and return to X30 with caller storage intact.
private def helperStep (name : String) (a b c expected : UInt64) : Bool := Id.run do
  let r := Runner.make (Program.fakeLayout runtimeStubs) 0
  let some pc := r.exe.labels.label? name | return false
  let mem := ([23] : List UInt8).At (w := 64) 0x100
  let d := machine { X0 := a, X1 := b, X2 := c, X19 := 42 } mem 0
  let s : MachineState := ⟨Runner.enter d r.stop, pc⟩
  let .error "out of fuel" := r.run s 0 | return false
  let .ok final := r.run s 1 | return false
  return final.regs.X0 == expected && final.regs.X19 == 42 && final.regs.SP == d.regs.SP &&
    Mem.loadBytes final.dmem 0x100 1 == some [23]

#guard helperStep "lean_gen_cast" (Runtime.scalarTag .u64).toUInt64 (Runtime.scalarTag .f64).toUInt64
  7 (7 : Float).toBits
#guard helperStep "lean_gen_f32" Runtime.FloatOp.add.tag.toUInt64
  (1.5 : Float32).toBits.toUInt64 (0.25 : Float32).toBits.toUInt64 (1.75 : Float32).toBits.toUInt64
#guard helperStep "lean_gen_f64" Runtime.FloatOp.mul.tag.toUInt64
  (1.5 : Float).toBits (4 : Float).toBits (6 : Float).toBits

-- One kernel exercises casts in both directions, Float32 addition and
-- Float multiplication. Compare decoded values for every input.
private def mixed : CdeTop.Kernel [.base .f64] .f64 := .of fun C =>
  C.argBase "x" fun x =>
    let y := C.cast .f32 x
    C.procBody (C.ret (C.mul x (C.cast .f64 (C.add y y))))

private def mixedSpec (x : Float) : Float :=
  x * (x.toFloat32 + x.toFloat32).toFloat

private theorem mixed_correct (x : Float) :
    Semantics.evalKernel mixed x = .ok (mixedSpec x) := by rfl

example : ∃ fs, AArch64Cde.compileKernel "mixed" mixed = .ok fs ∧
    ∃ bytes, ∀ (x : Float) (d : MachineData) (rest : DataMem),
      d.regs.X0 = x.toBits → Runner.Ready bytes (Eq rest) d →
      ∃ final, Finishes (fs.execute "mixed" d) (.ok final) ∧
        Runner.Restores bytes (Eq rest) d final ∧
        Float.ofBits final.regs.X0 = mixedSpec x := by
  have success : (AArch64Cde.compileKernel "mixed" mixed).isOk := by rfl'
  cases compiled : AArch64Cde.compileKernel "mixed" mixed with
  | error msg => rw [compiled] at success; contradiction
  | ok fs =>
    obtain ⟨bytes, _, _, proof⟩ := compileKernel_execute_correct mixed compiled
    refine ⟨fs, rfl, bytes, ?_⟩
    intro x d rest bits ready
    have passed : Preservation.Passed d.regs 0 (Preservation.actuals [.base .f64] x) := by
      refine ⟨?_, trivial⟩
      change d.regs.X0 = x.toBits.toNat.toUInt64
      rw [Nat.toUInt64, UInt64.ofNat_toNat, bits]
    have obs := proof x d rest passed ready
    rw [mixed_correct] at obs
    obtain ⟨final, ⟨saved, value⟩, done⟩ := obs
    change Float.ofBits final.regs.X0.toNat.toUInt64 = mixedSpec x at value
    rw [Nat.toUInt64, UInt64.ofNat_toNat] at value
    exact ⟨final, done, saved, value⟩

#guard (do
  let fs ← AArch64Cde.compileKernel "mixed" mixed
  let final ← fs.execute "mixed" (machine { X0 := (1.5 : Float).toBits }) 200
  let helpers := ["lean_gen_cast", "lean_gen_f32", "lean_gen_f64"]
  return helpers.all (fun name => fs.program.contains (instr (.BL (.label name)))) &&
    final.regs.X0 == (4.5 : Float).toBits
  ).toOption == some true

-- Exercise the nested field alias in both Kraken runners on every host.
#guard (do
  let fs ← AArch64Cde.compileKernel "particle_moment" Fixtures.Memory.Kernel.particleMomentProc
  let mass : Float32 := 1.5
  let start := machine { X0 := 3, X1 := 4, X2 := mass.toBits.toUInt64 }
  let final ← fs.execute "particle_moment" start 1000
  return Float32.ofBits final.regs.X0.toUInt32 == Fixtures.Memory.Spec.particleMoment 3 4 mass
  ).toOption == some true

private def narrow (C : CdeTop) : C.Module (CdeTop.Ref C [.base .i8] .u16) := do
  let widen ← C.define "widen" <| C.argBase "x" fun x => C.procBody (C.ret (C.cast .u16 x))
  C.define "forward" <| C.argBase "x" fun x => C.procBody (C.ret (widen x))

#guard (do
  let p ← AArch64Cde.compileModule (narrow AArch64Cde.top)
  let s ← p.execute "forward" (machine { X0 := 0xff }) 100
  return s.regs.X0 == 65535 && !(Module.check (p.extract 1 2)).isOk && !(Module.check (p ++ p)).isOk
  ).toOption == some true

#guard !(Build.function "too_large" .ptr (Build.alloc .flag 32769)).isOk

-- Inspect the emitted operations before the function prologue and epilogue.
-- A stack slot holding a pointer must still be loaded before dereferencing it.
section
private def selected {D α : Type} (action : Native.Build D α) : Array D :=
  ((action.run {name := "selection", size := 16}).toOption.map (·.2.code)).getD #[]

private def wordType : Native.NativeType := .scalar .i32

#guard Build.directOffset wordType (.address 16380) == some 16380
#guard Build.directOffset wordType (.address 16384) == none
#guard Build.directOffset wordType (.address 2) == none
#guard Build.directOffset wordType (.stack 8) == none
#guard X64.Build.directOffset (.stack 8) == none
#guard X64.Build.directOffset (.address 32760) == some 32760

#guard selected (Build.read wordType (.address 8)) matches
  #[.instr ⟨.W32, .LDR .W9 _⟩, _]
#guard selected (Build.read wordType (.stack 8)) matches
  #[_, .instr ⟨.W32, .LDR .W9 _⟩, _]
#guard selected (Build.store wordType (.address 8) (.stack 0)) matches
  #[_, .instr ⟨.W32, .STR .W9 _⟩]
#guard selected (X64.Build.read wordType (.address 8)) matches
  #[.load .word .lhs .stack 8, _]
#guard selected (X64.Build.store wordType (.address 8) (.stack 0)) matches
  #[_, .store .word .lhs .stack 8]
#guard selected (X64.Build.read wordType (.stack 8)) matches
  #[.load .double .rhs .stack 8, .load .word .lhs .rhs 0, _]

-- A single word operation includes the truncation, even on the register fallback.
#guard selected (Build.bin wordType .add (.stack 0) (.literal 4095)) matches
  #[_, .instr ⟨.W32, .ADD_e .W9 .W9 _⟩, _]
#guard selected (Build.bin wordType .sub (.stack 0) (.literal 4096)) matches
  #[_, _, .instr ⟨.W32, .SUB_s .W9 .W9 _⟩, _]
#guard selected (X64.Build.bin wordType .sub (.stack 0) (.literal 0x7fffffff)) matches
  #[_, .addImm true true 0x7fffffff, _]
#guard selected (X64.Build.bin wordType .add (.stack 0) (.literal 0x80000000)) matches
  #[_, .literal .rhs 0x80000000, .add32, _]
end

/-- 4096 fits a System V LEA displacement, beyond the immediate range of
the AArch64 leaf selector. The two targets make independent decisions. -/
private def add4096 : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x => C.procBody (C.ret (C.add x (C.lit 4096)))

#guard (do
  let fs ← X64Cde.compileKernel "inc4096" add4096
  return X64.Module.plan fs matches #[.label "inc4096", .offset .arg0 .arg0 4096, .ret]
  ).toOption == some true

#guard (AArch64.leaf? ⟨"inc4096", [.base .u64], .u64, (add4096 AArch64Cde.top).describe {}⟩).isNone
#guard !(X64.Build.function "too_large" .ptr (X64.Build.alloc .flag 32769)).isOk

open scoped LeanGen.Cde in
-- Count in CL and signed IDIV both borrow argument registers. Use the original
-- third and fourth arguments after the operations to test their restoration.
private def words : CdeTop.Kernel [.base .i64, .base .i64, .base .i64, .base .i64] .i64 :=
  .of fun C => C.argBase "x" fun x => C.argBase "n" fun n =>
    C.argBase "mask" fun mask => C.argBase "offset" fun offset => C.procBody <| cde {
      let unsigned := C.cast .u64 x >>> C.cast .u64 n
      let shifted := (x <<< n) ^^^ (x >>> n) ^^^ C.cast .i64 unsigned
      let rest := x % n
      return ((shifted &&& mask) ||| (rest &&& ~~~mask)) + offset
    }

private def wordsSpec (x n mask offset : Int64) : Int64 :=
  let shifted := (x <<< n) ^^^ (x >>> n) ^^^ (x.toUInt64 >>> n.toUInt64).toInt64
  ((shifted &&& mask) ||| ((x % n) &&& ~~~mask)) + offset

private def trig : CdeTop.Kernel [.base .f64, .base .f64] .f64 := .of fun C =>
  C.argBase "x" fun x => C.argBase "y" fun y =>
    C.procBody <| C.ret <| C.add (C.atan2 (C.sin x) (C.cos y)) (C.atan (C.rem x y))

private def checkX64 (fs : X64.Module) (input : X64.Call) (expected : X64.Outcome) :
    IO Unit := do
  let actual ← X64.execute fs input
  unless actual == expected do
    throw <| IO.userError s!"Kraken x86-64 {input.entry} returned {repr actual}, expected {repr expected}"

/-- Compare both Kraken models with the same Lean functions on every host. -/
private def checkOperations : IO Unit := do
  let a ← IO.ofExcept (AArch64Cde.compileKernel "word_ops" words)
  let b ← IO.ofExcept (X64Cde.compileKernel "word_ops" words)
  for (x, n) in ([(-7, 2), (7, -2), (-10, 64), (5, 65), (Int64.minValue, -1), (-5, 0)] :
      List (Int64 × Int64)) do
    let mask : Int64 := 0x5555555555555555
    let expected := wordsSpec x n mask 123
    unless (Semantics.evalKernel words (x, n, mask, 123)).toOption == some expected do
      throw <| IO.userError "Cde integer operations disagree with Lean"
    let regs := machine { X0 := x.toUInt64, X1 := n.toUInt64, X2 := mask.toUInt64, X3 := 123 }
    let final ← IO.ofExcept (a.execute "word_ops" regs 500)
    unless final.regs.X0 == expected.toUInt64 do throw <| IO.userError "AArch64 integer operations"
    checkX64 b { entry := "word_ops", args := #[x.toUInt64, n.toUInt64, mask.toUInt64, 123] }
      (.returned expected.toUInt64 #[])
  let x : Float := -7.5
  let y : Float := 2
  let expected := (Float.atan2 x.sin y.cos + Float.atan (-1.5)).toBits
  unless ((Semantics.evalKernel trig (x, y)).toOption.map Float.toBits) == some expected do
    throw <| IO.userError "Cde floating-point functions disagree with Lean"
  let a ← IO.ofExcept (AArch64Cde.compileKernel "trig" trig)
  let b ← IO.ofExcept (X64Cde.compileKernel "trig" trig)
  let final ← IO.ofExcept (a.execute "trig" (machine { X0 := x.toBits, X1 := y.toBits }) 500)
  unless final.regs.X0 == expected do throw <| IO.userError "AArch64 floating-point functions"
  checkX64 b { entry := "trig", args := #[x.toBits, y.toBits] } (.returned expected #[])

open LeanGen.Examples.Mandelbrot in
private def checkTablesAndPixels : IO Unit := do
  let table : Array Float32 := #[3, -0.0, 0.125, -17, 7]
  let a ← IO.ofExcept (AArch64Cde.compileKernel "lut" (Storage.lookup table))
  let b ← IO.ofExcept (X64Cde.compileKernel "lut" (Storage.lookup table))
  for (value, i) in table.zipIdx do
    let final ← IO.ofExcept (a.execute "lut" (machine { X0 := i.toUInt64 }) 500)
    unless final.regs.X0 == value.toBits.toUInt64 do throw <| IO.userError "AArch64 table read"
    checkX64 b { entry := "lut", args := #[i.toUInt64] } (.returned value.toBits.toUInt64 #[])
  checkX64 b { entry := "lut", args := #[table.size.toUInt64] } .aborted
  let a ← IO.ofExcept (AArch64Cde.compileKernel "scratch" Storage.scratch)
  let b ← IO.ofExcept (X64Cde.compileKernel "scratch" Storage.scratch)
  let final ← IO.ofExcept (a.execute "scratch" (machine { X0 := 42 }) 500)
  unless final.regs.X0 == 42 do throw <| IO.userError "AArch64 scratch storage"
  checkX64 b { entry := "scratch", args := #[42] } (.returned 42 #[])
  let a ← IO.ofExcept (AArch64Cde.compileKernel "mandelbrot" Kernel.escapeProc)
  let b ← IO.ofExcept (X64Cde.compileKernel "mandelbrot" Kernel.escapeProc)
  for (x,y,n) in ([(0,0,0), (0,0,8), (1,0,20), (-0.75,0.1,50)] :
      List (Float32 × Float32 × UInt32)) do
    let expected := (Spec.escape x y n).toUInt64
    let regs := { X0 := x.toBits.toUInt64, X1 := y.toBits.toUInt64, X2 := n.toUInt64 : Reg64s }
    let final ← IO.ofExcept (a.execute "mandelbrot" (machine regs) 50000)
    unless final.regs.X0 == expected do throw <| IO.userError "AArch64 Mandelbrot escape time"
    checkX64 b { entry := "mandelbrot", args := #[regs.X0, regs.X1, regs.X2], fuel := 50000 }
      (.returned expected #[])

/-- Exercise the x86-64 model on every host, including the numeric call boundary
and both non-returning outcomes. The runner checks the saved registers and stack. -/
private def checkX64Model : IO Unit := do
  let C := X64Cde.top
  let inc ← IO.ofExcept (X64Cde.compileKernel "inc4096" add4096)
  -- LEA, MOV, RET. Landing on the return address consumes no extra fuel.
  let call : X64.Call := { entry := "inc4096", args := #[0xffffffffffffffff] }
  checkX64 inc { call with fuel := 2 } .outOfFuel
  checkX64 inc { call with fuel := 3 } (.returned 4095 #[])
  checkX64 inc call (.returned 4095 #[])
  let cast ← IO.ofExcept (X64Cde.compileModule (narrow C))
  checkX64 cast { entry := "forward", args := #[0xff] } (.returned 65535 #[])
  unless !(X64.Module.check (cast.extract 1 2)).isOk && !(X64.Module.check (cast ++ cast)).isOk do
    throw <| IO.userError "x86-64 accepted a missing dependency or duplicate export"
  let loop ← IO.ofExcept (X64Cde.compileModule (Fixtures.Procedures.procedures C))
  let xs : List UInt64 := [0, 3, 5, 0xffffffffffffffff]
  let bytes := (xs.flatMap UInt64.toBytes).toArray
  let input : X64.Call :=
    { entry := "sum_of_squares", args := #[xs.length.toUInt64, X64.bufferBase], bytes }
  checkX64 loop input (.returned (Fixtures.Procedures.Spec.sumOfSquares xs) bytes)
  checkX64 loop { input with fuel := 0 } .outOfFuel
  let first ← IO.ofExcept (X64Cde.compileKernel "read_first" readFirst)
  checkX64 first { entry := "read_first", args := #[0, 0] } .aborted
  let f ← IO.ofExcept (X64Cde.compileMutArray "double_bytes" doubleBytes)
  checkX64 #[f] {
    entry := "double_bytes", args := #[3, X64.bufferBase + 1], bytes := #[17, 128, 255, 7, 42]
  } (.returned 3 #[17, 0, 254, 14, 42])
  let moment ← IO.ofExcept (X64Cde.compileKernel "particle_moment" Fixtures.Memory.Kernel.particleMomentProc)
  let mass : Float32 := 1.5
  checkX64 moment { entry := "particle_moment", args := #[3, 4, mass.toBits.toUInt64] }
    (.returned (Fixtures.Memory.Spec.particleMoment 3 4 mass).toBits.toUInt64 #[])
  let fp ← IO.ofExcept (X64Cde.compileKernel "mixed" mixed)
  checkX64 fp { entry := "mixed", args := #[(1.5 : Float).toBits] }
    (.returned (mixedSpec 1.5).toBits #[])
  let proc := C.argBase (k := .i64) "a" fun x => C.argBase "b" fun y =>
    C.procBody (C.ret (C.div x y))
  let div ← IO.ofExcept (X64Cde.compileModule (C.define "quotient" proc))
  for (x, y) in ([(-7, 2), (7, -2), (Int64.minValue, -1), (Int64.minValue, 0)] :
      List (Int64 × Int64)) do
    checkX64 div { entry := "quotient", args := #[x.toUInt64, y.toUInt64] }
      (.returned (x / y).toUInt64 #[])

#guard NativeTarget.parse "x86_64" matches .ok .x86_64
#guard NativeTarget.parse "aarch64" matches .ok .aarch64
#guard NativeTarget.parse "unknown" matches .error _

private def malformed (d : X64.Step) : X64.Module :=
  #[⟨"broken", ⟨#[], .scalar .u64⟩, [.label "broken", d, .ret], #[]⟩]

#guard ((malformed (.jump "unknown")).check) matches .error _
#guard ((malformed (.label "broken")).check) matches .error _
#guard ((malformed (.call "unknown" 0)).check) matches .error _

/-- Verify a Kraken printer/parser round trip and link an example
whose hosted entry point is supplied by the kernel itself. -/
def checkExecutable : IO Unit := do
  checkOperations
  checkTablesAndPixels
  checkX64Model
  let fixtures ← IO.ofExcept (Fixtures.compileModule AArch64.generator)
  let examples ← IO.ofExcept (Examples.compileModule AArch64.generator)
  let functions : AArch64.Module := fixtures ++ examples ++ #[Fixtures.SumOfSquares.Optimized.function]
  IO.ofExcept functions.check
  for f in functions do
    unless (← Kraken.AArch64.Parser.parse (Kraken.AArch64.print f.code)) == f.code do
      throw <| IO.userError s!"Kraken print/parse mismatch in {f.name}"
  let target ← IO.ofExcept NativeTarget.host
  let C := target.compiler.top
  let program := do
    let square ← C.define "square" (Fixtures.Procedures.Kernel.square C)
    C.define "main" (C.procBody (C.ret (C.cast .i32 (square (C.lit 7)))))
  let fs ← IO.ofExcept (target.compiler.compileModule program)
  IO.FS.withTempDir fun dir => do
    let source := dir / "kernel.s"
    let exe := dir / "kernel"
    target.writeAssembly fs source
    let out ← IO.Process.output { cmd := "cc", args := #[source.toString, "-o", exe.toString] }
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
    let out ← IO.Process.output {cmd := exe.toString}
    unless out.exitCode == 49 do throw (IO.userError s!"{target} main returned {out.exitCode}")

end LeanGenTests.KrakenModel
