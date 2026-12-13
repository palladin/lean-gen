import LeanGenTests.Fixtures.Procedures.Correctness
import LeanGen.Kraken.ExecutePreservation
import LeanGenTests.While

set_option autoImplicit false

namespace LeanGenTests.Procedures

open LeanGen LeanGen.Testing LeanGenTests.Fixtures.Procedures
open scoped LeanGen.Cde

-- Applying a related callee to a computed scalar and a sized array preserves the relation.
example {A B : CdeTop.Operations} {R : CdeTop.Operations.Relation A B} {σ : Cde.Region} {n : Cde.Dim}
    {f : A.Symbol [.base .u64, .array .u8] .u64} {g : B.Symbol [.base .u64, .array .u8] .u64}
    (callee : R.symbol _ _ f g) {x y} (scalar : R.exp σ .u64 x y)
    {xs ys} (array : R.exp σ (.array n .u8) xs ys) :
    CdeTop.Operations.Derives R (.exp σ .u64) (A.call f (A.add x x) xs) (B.call g (B.add y y) ys) := by
  cde_derivation

private def checkEntry {ps : List CdeTop.Param} {Input : Type} [Repr Input]
    [Plausible.Arbitrary Input] [Plausible.Shrinkable Input] (dir : System.FilePath)
    (runner : NativeCall.Runner) (config : Configuration) (name : String)
    (program : runner.compiler.top.Module (CdeTop.Ref runner.compiler.top ps .u64))
    (spec : Input → UInt64) (lower : Input → NativeCall.ProcArgs ps) (edges : Array Input) : IO Nat := do
  let compiled ← NativeCall.compileModule dir runner program
  let test : Differential Input UInt64 (NativeCall.ProcArgs ps) UInt64 := {
    spec, adapter := { lower, liftResult := .ok }, invokeMany := compiled.invokeMany }
  let report ← test.run config edges
  checkReport name compiled runner config test report

-- A scalar callee cannot be applied to an array or used as a statement.
example (C : CdeTop) (square : Unary C) (_xs : C.Exp .empty (.array 2 .u64))
    (x : C.Exp .empty .u64) : C.Stm .empty .u64 := by
  fail_if_success exact C.ret (square _xs)
  fail_if_success exact square x
  exact C.ret (square x)

example (f : AArch64Cde.top.Symbol [.base .u64] .u64) : AArch64Cde.top.Symbol [.base .u64] .u64 := by
  fail_if_success have _ : AArch64Cde.top.Symbol [.array .u32] .u64 := f
  exact f

#guard !(AArch64Cde.compileModule (do
  let _ ← AArch64Cde.top.define "square" (Kernel.square AArch64Cde.top)
  AArch64Cde.top.define "square" (Kernel.square AArch64Cde.top))).isOk

-- A reference from another module must resolve to the definition its caller used.
private def foreignCaller : Except String AArch64.Module := do
  let square ← (AArch64Cde.top.define "square" (Kernel.square AArch64Cde.top)).run
  AArch64Cde.compileModule (do
    let _ ← AArch64Cde.top.define "square" <| AArch64Cde.top.argBase (k := .u64) "x" fun x =>
      AArch64Cde.top.procBody (AArch64Cde.top.ret x)
    AArch64Cde.top.define "caller" (Kernel.squarePlusOne AArch64Cde.top square))

#guard !foreignCaller.isOk
private def checkProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (proc : AArch64Cde.top.Proc ps r) := AArch64Cde.compileModule (AArch64Cde.top.define name proc)

#guard !(checkProc "" (Kernel.square AArch64Cde.top)).isOk
#guard (checkProc "return" (Kernel.square AArch64Cde.top)).isOk
#guard (checkProc "PTRDIFF_MAX" (Kernel.square AArch64Cde.top)).isOk

private def floatEcho (C : CdeTop) : C.Proc [.base .f64] .f64 :=
  C.argBase "DECIMAL_DIG" fun x => C.procBody (C.ret x)

-- The module exports a keyword and calls through a symbol sharing a libc naming prefix.
private def namedEcho (C : CdeTop) : C.Module (CdeTop.Ref C [.base .f64] .f64) := do
  let echo ← C.define "PTRDIFF_MAX" (floatEcho C)
  let forward ← C.define "strided_echo" (C.argBase "x" fun x => C.procBody (C.ret (echo x)))
  C.define "return" (C.argBase "x" fun x => C.procBody (C.ret (forward x)))

#guard (checkProc "DECIMAL_DIG" (floatEcho AArch64Cde.top)).isOk
#guard (Semantics.runProc "DECIMAL_DIG" floatEcho).isOk
#guard !(checkProc "bad_capture" <| AArch64Cde.top.argArray .read (k := .u32) "xs" fun xs =>
  let free := CdeTop.Link.external "unbound" (xs.lower {})
  AArch64Cde.top.procBody (AArch64Cde.top.ret (AArch64Cde.top.getAtIndex free (AArch64Cde.top.index 0)))).isOk

-- A scalar between two arrays consumes an argument word but no dimension slot.
private def addFirst (C : CdeTop) : C.Proc [.array .u32, .base .u32] .u32 (some .u32) :=
  C.argArray .read "xs" fun xs => C.argBase "bias" fun bias =>
    C.argArray .write "ys" fun {m} ys =>
      let i := C.checkFin m (C.index 0)
      let v := C.add (C.getAtIndex (C.weaken xs) (C.index 0)) (C.weaken bias)
      C.seq (C.arraySet ys i v) (C.ret (C.arrayGet' (C.arrayView ys) i))

example : ((Semantics.runProc "add_first" addFirst).map (fun f => f #[7] 5 #[0, 9])) =
    .ok (.ok (12, #[12, 9])) := by rfl'

example (C : CdeTop) : C.Proc [.array .u32, .base .u32] .u32 (some .u32) := by
  fail_if_success have _ : C.Proc [.array .u32, .base .u32] .u32 := addFirst C
  exact addFirst C

private def badDimension (C : CdeTop) : C.Proc [] .u64 (some .u32) :=
  C.argArray .write "ys" fun _ => C.ret (C.sizeOps.toUInt64 (C.dim (.param 1)))

#guard !(Semantics.runProc "bad_dimension" badDimension).isOk
#guard !(AArch64Cde.compileProc "bad_dimension" (badDimension AArch64Cde.top)).isOk
#guard !(X64Cde.compileProc "bad_dimension" (badDimension X64Cde.top)).isOk

#guard !(AArch64Cde.compileProc "bad_write" (show AArch64Cde.Proc [] .u32 (some .u32) from
  AArch64Cde.top.argArray .write "ys" fun ys =>
    let C := AArch64Cde.top
    let free := CdeTop.Link.external "unbound" (ys.pointer.lower {})
    C.ret (C.getAtIndex (C.arrayView { ys with pointer := free }) (C.index 0)))).isOk

private def checkWritable (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let entry ← NativeCall.compileProc dir runner "add_first" (addFirst runner.compiler.top)
  let inputs : Array (Array UInt32 × UInt32 × Array UInt32) :=
    #[(#[7], 5, #[0, 9]), (#[0xffffffff, 7], 1, #[1])]
  unless (← entry.invokeMany inputs) == #[(12, #[12, 9]), (0, #[0])] do
    throw (IO.userError s!"Incorrect scalar or writable array result ({runner.name})")
  checkRejected entry "empty_input" (#[], 5, #[0])
  checkRejected entry "empty_destination" (#[1], 5, #[])
  return inputs.size + 2

-- Keep hosted runtime symbols available for linking.
private def plusTwo (C : CdeTop) : C.Proc [.base .i32] .i32 :=
  C.argBase "x" fun x => C.procBody (C.ret (C.add x (C.lit 2)))

#guard !(checkProc "abs" (plusTwo AArch64Cde.top)).isOk
#guard !(checkProc "div" (plusTwo AArch64Cde.top)).isOk
#guard !(checkProc "sqrtf" (plusTwo AArch64Cde.top)).isOk
#guard !(checkProc "memcpy" (plusTwo AArch64Cde.top)).isOk
#guard !(Semantics.runProc "abs" plusTwo).isOk
#guard (Semantics.runProc "total" plusTwo).isOk
#guard (checkProc "abs_offset" (plusTwo AArch64Cde.top)).isOk
#guard !(AArch64Cde.compileArray .u32 .u32 "abs" fun _ => AArch64Cde.backend.ret (AArch64Cde.backend.u32 7)).isOk

private abbrev Mixed : List CdeTop.Param := [.base .i16, .array .u64, .base .f32, .array .u64]

/-- Forward two independent array bounds, a signed scalar, and a floating-point scalar.
The exported names deliberately coincide with binder hints. -/
private def mixed (C : CdeTop) : C.Module (CdeTop.Ref C Mixed .u64) := do
  let square ← C.define "x" (Kernel.square C)
  let sum ← C.define "acc" (Kernel.sumOfSquares C square)
  let bias ← C.define "bias" (C.procBody (C.ret (C.lit (k := .u64) 3)))
  let combine ← C.define "combine" <|
    C.argBase "x" fun offset => C.argArray .read "n" fun left =>
      C.argBase "gain" fun gain => C.argArray .read "acc" fun right =>
        C.procBody <| cde {
          return sum left - sum right + C.cast .u64 offset + C.cast .u64 gain + bias.invoke (σ := .empty)
        }
  C.define "forward" <|
    C.argBase "offset" fun offset => C.argArray .read "left" fun left =>
      C.argBase "gain" fun gain => C.argArray .read "right" fun right =>
        C.procBody (C.ret (combine offset left gain right))

#guard ((Semantics.runModule mixed).toOption.bind fun f =>
  (f.symbol 7 #[2, 3] 2 #[3]).toOption) == some 16

-- An inline local array can be passed by address and takes its extent from its object type.
private def fromLocal (C : CdeTop) : C.Module (CdeTop.Ref C [] .u64) := do
  let square ← C.define "square" (Kernel.square C)
  let sum ← C.define "sum_of_squares" (Kernel.sumOfSquares C square)
  C.define "from_local" <| C.procBody <|
    C.newArray (.array fun i : Fin 2 => .value (C.lit (k := .u64) (i.val.toUInt64 + 2))) fun p =>
      C.ret (sum (C.load p))

example : ((Semantics.runModule fromLocal).map (·.symbol ())) = .ok (.ok 13) := by rfl'

private def pairRead : CdeTop.Prototype := ⟨"read_pair", [.array .u64, .base .u64, .array .u64], .u64⟩
private def localPair : CdeTop.Prototype := ⟨"local_pair", [], .u64⟩
private def nestedPair : CdeTop.Prototype := ⟨"nested_pair", [], .u64⟩

/-- Two array arguments alias one caller allocation across a nullary call chain. -/
private def aliasModule : CdeTop.KernelModule [nestedPair,localPair,pairRead] :=
  .define pairRead (.of fun C _ =>
    C.argArray .read "left" fun left => C.argBase "bias" fun bias => C.argArray .read "right" fun right =>
      C.procBody <| C.ret <| C.add (C.getAtIndex left (C.index 0)) (C.add bias (C.getAtIndex right (C.index 1)))) <|
  .define localPair (.of fun C refs => C.procBody <|
    C.newArray (.array fun i : Fin 2 => .value (C.lit (k := .u64) (i.val.toUInt64 + 2))) fun p =>
      C.ret (C.call (refs .here) (C.load p) (C.lit 5) (C.load p))) <|
  .define nestedPair (.of fun C refs => C.procBody (C.ret (C.call (refs .here)))) .done

private def aliasEntry (C : CdeTop) : C.Module (CdeTop.Ref C [] .u64) :=
  aliasModule.exportProcedure (p := nestedPair) .here C

example : ((Semantics.runModule aliasEntry).map (·.symbol ())) = .ok (.ok 10) := by rfl'

-- The compiled call chain passes the same array to both read-only
-- parameters of read_pair.
private theorem aliasEntry_agrees : ∃ fs, AArch64Cde.compileModule (aliasEntry AArch64Cde.top) = .ok fs ∧
    ∃ bytes, bytes ≤ 3 * 32784 ∧ bytes % 16 = 0 ∧
      AArch64.Preservation.ModuleAgrees fs bytes "nested_pair" [] .u64 (fun _ => .ok 10) := by
  have success : (AArch64Cde.compileModule (aliasEntry AArch64Cde.top)).isOk := by rfl'
  cases h : AArch64Cde.compileModule (aliasEntry AArch64Cde.top) with
  | error msg => rw [h] at success; contradiction
  | ok fs =>
    refine ⟨fs,rfl,AArch64.compileModule_spec aliasModule (p := nestedPair) .here
      (fun refs => refs (p := nestedPair) .here) (fun _ => (10 : UInt64)) h ?_⟩
    rintro ⟨⟩
    rfl'

-- Follow the same three calls through Module.execute, including the two
-- aliased reads, with no external linking or entry-lookup assumptions.
open AArch64 in
example : ∃ fs, AArch64Cde.compileModule (aliasEntry AArch64Cde.top) = .ok fs ∧
    ∃ bytes, bytes ≤ 3 * 32784 ∧ ∀ (d : MachineData) (P : DataMem → Prop),
      Runner.Ready bytes P d → ∃ final, Finishes (fs.execute "nested_pair" d) (.ok final) ∧
        Runner.Restores bytes P d final ∧ final.regs.X0 = 10 := by
  obtain ⟨fs, compiled, _⟩ := aliasEntry_agrees
  obtain ⟨fn, linked, bytes, bound, _, run⟩ := compileModule_execute_correct aliasModule
    (q := nestedPair) .here (fun refs => refs (p := nestedPair) .here) compiled
  have value : Semantics.applyInputs nestedPair.params fn () = .ok (10 : UInt64) := by
    apply Except.ok.inj (ε := String)
    change (Except.ok (nestedPair.name, fn) : Except String _).map
      (fun p => Semantics.applyInputs nestedPair.params p.2 ()) = _
    rw [← linked]
    rfl'
  change bytes ≤ 3 * 32784 at bound
  refine ⟨fs, compiled, bytes, bound, ?_⟩
  intro d P ready
  have obs := run bytes (Nat.le_refl _) (by omega) () d P trivial ready
  rw [value] at obs
  obtain ⟨final, ⟨saved, _, result⟩, done⟩ := obs
  change Runtime.decode .u64 final.regs.X0 = (10 : UInt64) at result
  rw [Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits] at result
  exact ⟨final, done, saved, result⟩

-- The selector inlines square. The same proof also applies when the native
-- export is a record containing procedures of different signatures.
example {fs : AArch64.Module} (h : AArch64Cde.compileModule (procedures AArch64Cde.top) = .ok fs) :
    ∃ bytes, bytes ≤ 4 * 32784 ∧ bytes % 16 = 0 ∧
      AArch64.Preservation.ModuleAgrees fs bytes "square_plus_one" [.base .u64] .u64
        (fun x => .ok (Spec.squarePlusOne x)) := by
  apply AArch64.compileModule_spec procedureModule (p := plusDecl) (.there (.there .here))
    (selectExports AArch64Cde.top) Spec.squarePlusOne h
  intro x
  rfl'

/-- A call must evaluate an argument even when the callee discards its value. -/
private def checkedCall (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u64] .u64) := do
  let ignoreArg ← C.define "ignore_arg" <| C.argBase (k := .u64) "x" fun _ =>
    C.procBody (C.ret (C.lit (k := .u64) 0))
  C.define "checked_call" <| C.argArray .read "xs" fun xs =>
    C.procBody (C.ret (ignoreArg (C.getAtIndex xs (C.index 0))))

example : ((Semantics.runModule checkedCall).map (·.symbol #[])) = .ok (.error .outOfBounds) := by
  rfl'

/-- The module exports `EOF` and `main`. Parameter hints do not enter the linker namespace. -/
private def hostedMain (C : CdeTop) : C.Module (CdeTop.Ref C [] .i32) := do
  let echo ← C.define "EOF" <| C.argBase (k := .i32) "PTRDIFF_MAX" fun x =>
    C.procBody (C.ret x)
  C.define "main" (C.procBody (C.ret (echo (C.lit (-513)))))

private def wrongMainResult (C : CdeTop) : C.Proc [] .u64 := C.procBody (C.ret (C.lit 7))

#guard !(Semantics.runProc "main" wrongMainResult).isOk
#guard !(checkProc "main" (wrongMainResult AArch64Cde.top)).isOk
#guard !(Semantics.runProc "main" plusTwo).isOk
#guard !(checkProc "main" (plusTwo AArch64Cde.top)).isOk
#guard !(AArch64Cde.compileArray .u32 .u32 "main" fun _ => AArch64Cde.backend.ret (AArch64Cde.backend.u32 7)).isOk

private def shapeDecl : CdeTop.Prototype := ⟨"shape", [.array .u8, .base .u32, .array .u8], .u64⟩
private def swapDecl : CdeTop.Prototype := ⟨"swapped_dimensions", [.array .u8, .array .u8], .u64⟩

private def shapeKernel : CdeTop.Kernel shapeDecl.params .u64 :=
  .of (fun C => C.argArray .read (k := .u8) "xs" fun {n} _ => C.argBase (k := .u32) "padding" fun _ =>
      C.argArray .read (k := .u8) "ys" fun {m} _ =>
        C.procBody <| if n == .param 0 && m == .param 1 then
          C.withAccumulator (C.lit (k := .u64) 0) fun acc =>
            C.seq (C.forFin (.param 0) fun _ => C.addAssign acc (C.lit 100))
              (C.forFin (.param 1) fun _ => C.addAssign acc (C.lit 1))
        else C.ret (C.lit 0xffffffffffffffff)) (by
    intro A B R
    apply CdeTop.Operations.Derives.argArray
    intro n x y
    apply CdeTop.Operations.Derives.argBase
    intro _ _
    apply CdeTop.Operations.Derives.argArray
    intro m _ _
    apply CdeTop.Operations.Derives.procBody
    split <;> cde_derivation)

/-- The callee observes its own slots, including when a caller swaps two different lengths. -/
private def swapModule : CdeTop.KernelModule [swapDecl,shapeDecl] :=
  .define shapeDecl (shapeKernel.openIn []) <|
  .define swapDecl (.of fun C refs =>
    C.argArray .read "first" fun xs => C.argArray .read "second" fun ys =>
      C.procBody (C.ret (C.call (refs .here) ys (C.lit 0) xs))) .done

private def swappedDimensions (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8, .array .u8] .u64) :=
  swapModule.exportProcedure (p := swapDecl) .here C

private def unequalInputs : Array UInt8 × Array UInt8 := (#[0, 0, 0], #[0])

-- Distinct lengths expose a swapped dimension slot in the callee.
example : ((Semantics.runModule swappedDimensions).map
    (fun f => f.symbol unequalInputs.1 unequalInputs.2)) =
    .ok (.ok 103) := by rfl'

private def independentModule (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8] .u64) := do
  let zero := C.procBody (C.ret (C.u32 0))
  let _ ← C.define "first" zero
  C.define "probe" <| C.argArray .read "xs" fun _ =>
    let linked := (C.define "standalone" zero).run.isOk
    let reserved := (C.define "abs" (plusTwo C)).run.isOk
    C.procBody (C.ret (C.lit (if linked && !reserved then 7 else 9)))

example : ((Semantics.runModule independentModule).map (·.symbol #[1, 2])) = .ok (.ok 7) := by rfl'

-- A parameter extent is an object-language expression, including in a scalar return.
example (C : Cde) (n : Cde.Dim) : C.Exp .empty .index := by
  fail_if_success have _ : Nat := n.eval C.sizes
  fail_if_success have _ : Cde.Dim.Types := C.dimTypes
  exact C.dim n

private def arrayLength (C : CdeTop) : C.Proc [.array .u8] .u64 :=
  C.argArray .read "xs" fun xs => C.procBody (C.ret (C.sizeOps.toUInt64 (C.arrayLen xs)))

private def exportedLength (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8] .u64) := do
  let decl := C.define "array_length" (arrayLength C)
  let registered ← decl
  return decl.run.toOption.getD registered

example : ((Semantics.runModule exportedLength).map (·.symbol #[2, 4, 6])) = .ok (.ok 3) := by rfl'

example (xs : Array UInt8) :
    ((Semantics.runProc "array_length" arrayLength).map (· xs)) = .ok (.ok xs.size.toUInt64) := by
  with_unfolding_all
    apply congrArg Except.ok
    change (if h : xs.size = xs.size then _ else _) = _
    rw [dite_eq_left rfl]
    rfl

-- A separately obtained reference resolves to the same registered definition. Calls from
-- a nullary procedure and from a second array slot each supply their own extent.
private def sharedLength (C : CdeTop) :
    C.Module (CdeTop.Ref C [.array .u8, .array .u8] .u64) := do
  let length := C.define "array_length" (arrayLength C)
  let registered ← length
  let copy := length.run.toOption.getD registered
  let localLength ← C.define "local_length" <| C.procBody <|
    C.newArray (.array fun _ : Fin 2 => .value (C.lit (k := .u8) 0)) fun p =>
      C.ret (copy (C.load p))
  C.define "shared_length" <| C.argArray .read "first" fun _ => C.argArray .read "second" fun ys =>
    C.procBody (C.ret (C.add (localLength.invoke (σ := .empty)) (copy ys)))

example : ((Semantics.runModule sharedLength).map (fun f => f.symbol #[0] #[2, 4, 6])) =
    .ok (.ok 5) := by rfl'

/-- An export and a parameter may share a name. Copies of the identity function and
its caller may use different binder hints while denoting the same linked procedure. -/
private def copied (C : CdeTop) (alterLeaf alterCaller : Bool) : C.Module (CdeTop.Ref C [] .u32) :=
  let pair (hint : String) (leafChanged callerChanged : Bool) := do
    let leaf ← C.define "identity_u32" <| C.argBase hint fun x =>
      C.procBody (C.ret (if leafChanged then C.add x (C.u32 1) else x))
    C.define "through" <| C.argBase hint fun x =>
      C.procBody (C.ret (if callerChanged then x else leaf x))
  do
    let _ ← C.define "x" (C.procBody (C.ret (C.u32 0)))
    let registered ← pair "x" false false
    let copy := (pair "other" alterLeaf alterCaller).run.toOption.getD registered
    C.define "call_copy" (C.procBody (C.ret (copy (C.u32 23))))

private def wrongExport (C : CdeTop) : C.Module (CdeTop.Ref C [] .u32) := do
  let registered ← C.define "chosen" (C.procBody (C.ret (C.u32 1)))
  return (C.define "chosen" (C.procBody (C.ret (C.u32 2)))).run.toOption.getD registered

-- A custom traversal can place a registered symbol under another registered name.
private def renamedExport (C : CdeTop) : C.Module (CdeTop.Ref C [] .u32) := do
  let one ← C.define "one" (C.procBody (C.ret (C.u32 1)))
  let proc := C.procBody (C.ret (C.u32 2))
  let _ ← C.define "two" proc
  let renamed := (C.define "one" proc).linkWith fun scope _ p => C.bindProc scope "two" p
  return (renamed.map Prod.fst).toOption.getD one

private def rawExport (C : CdeTop) (outside : Bool) : C.Module (C.Symbol [] .u32) := do
  let f ← if outside then wrongExport C else C.define "chosen" (C.procBody (C.ret (C.u32 1)))
  return f.symbol

private def entryExport (C : CdeTop) (name : String) (outside : Bool) : C.Module (CdeTop.Entry C.Symbol) := do
  return ⟨name, ← rawExport C outside⟩

#guard !(Semantics.runModule (fun C => entryExport C "chosen" true)).isOk
#guard !(AArch64Cde.compileModule (some <$> entryExport AArch64Cde.top "chosen" true)).isOk
#guard !(AArch64Cde.compileModule (entryExport AArch64Cde.top "other" false)).isOk
#guard (AArch64Cde.compileModule (entryExport AArch64Cde.top "chosen" false)).isOk
#guard (Semantics.runModule (fun C => entryExport C "chosen" false)).isOk

#guard !(Semantics.runModule renamedExport).isOk
#guard !(AArch64Cde.moduleEntry (renamedExport AArch64Cde.top)).isOk
#guard !(Semantics.runModule (fun C => rawExport C true)).isOk
#guard !(AArch64Cde.compileModule (rawExport AArch64Cde.top true)).isOk
#guard !(AArch64Cde.compileModule (some <$> rawExport AArch64Cde.top true)).isOk
#guard (AArch64Cde.compileModule (rawExport AArch64Cde.top false)).isOk
example : ((Semantics.runModule (fun C => rawExport C false)).map (·.value ())) = .ok (.ok 1) := by rfl'

private def wrongPair (C : CdeTop) : C.Module (Bool × CdeTop.Ref C [] .u32) := do
  return (true, ← wrongExport C)

private def optionalExport (C : CdeTop) (outside : Bool) : C.Module (Option (CdeTop.Ref C [] .u32)) := do
  let f ← if outside then wrongExport C else C.define "chosen" (C.procBody (C.ret (C.u32 1)))
  return some f

private def groupedExports (C : CdeTop) : C.Module (List (Array (Option (CdeTop.Ref C [] .u32)))) := do
  return [#[], #[none, ← optionalExport C true]]

private def linksWrapped {α : Type} [CdeTop.CheckExport AArch64Cde.top α]
    (wrap : CdeTop.Ref AArch64Cde.top [] .u32 → α) : Bool :=
  (AArch64Cde.compileModule (wrap <$> wrongExport AArch64Cde.top)).isOk

/-- Both independently bound formals start at level zero. A nested definition
can return its own formal, while capturing the outer one would leave it unbound in the compiled function. -/
private def captureProbe (C : CdeTop) : C.Proc [.base .u32] .u32 :=
  C.argBase "outer_arg" fun x =>
    let nested (capture : Bool) := C.define "capture_probe" <| C.argBase (k := .u32) "inner_arg" fun y =>
      C.procBody (C.ret (if capture then x else y))
    let nullary := C.define "read_outer" (C.procBody (C.ret x))
    let closed := (nested false).run.isOk && !(nested true).run.isOk && !nullary.run.isOk
    C.procBody (C.ret (if closed then x else C.u32 9))

private def copyProbe (C : CdeTop) : C.Proc [] .u32 :=
  let ok := (copied C false false).run.isOk && !(copied C true false).run.isOk &&
    !(copied C false true).run.isOk && !(wrongExport C).run.isOk
  C.procBody (C.ret (C.u32 (if ok then 7 else 9)))

example : ((Semantics.runModule (fun C => copied C false false)).map (·.symbol ())) = .ok (.ok 23) := by rfl'
#guard !(Semantics.runModule (fun C => copied C true false)).isOk
#guard !(Semantics.runModule (fun C => copied C false true)).isOk
#guard !(Semantics.runModule wrongExport).isOk
#guard !(Semantics.runModule wrongPair).isOk
#guard !(AArch64Cde.compileModule (wrongPair AArch64Cde.top)).isOk
#guard !(AArch64Cde.compileModule (wrongExport AArch64Cde.top)).isOk
#guard !(AArch64Cde.moduleEntry (wrongExport AArch64Cde.top)).isOk
#guard !(Semantics.runModule (fun C => optionalExport C true)).isOk
#guard !(AArch64Cde.compileModule (optionalExport AArch64Cde.top true)).isOk
#guard !(Semantics.runModule groupedExports).isOk
#guard !(AArch64Cde.compileModule (groupedExports AArch64Cde.top)).isOk
#guard !linksWrapped (fun f => (Except.ok #v[f] : Except String _))
#guard !linksWrapped (fun f => (Except.error (Sum.inr f) : Except (Sum Unit _) Unit))
#guard linksWrapped (fun _ => (none : Option (CdeTop.Ref AArch64Cde.top [] .u32)))
example : ((Semantics.runModule (fun C => optionalExport C false)).map (fun f => f.map (·.symbol ()))) =
    .ok (some (.ok 1)) := by rfl'
example (x : UInt32) : ((Semantics.runProc "capture_probe" captureProbe).map (· x)) =
    .ok (.ok x) := by rfl'
example : ((Semantics.runProc "copy_probe" copyProbe).map (· ())) = .ok (.ok 7) := by rfl'

private def checkCopies (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let c ← NativeCall.compileModule dir runner (copied runner.compiler.top false false)
  let probe ← NativeCall.compileProc dir runner "copy_probe" (copyProbe runner.compiler.top)
  let capture ← NativeCall.compileProc dir runner "capture_probe" (captureProbe runner.compiler.top)
  let inputs := #[0, 34, 0xffffffff]
  unless (← c.invokeMany #[()]) == #[23] && (← probe.invokeMany #[()]) == #[7] &&
      (← capture.invokeMany inputs) == inputs do
    throw (IO.userError s!"Native procedure identity disagrees with the Lean examples ({runner.name})")
  return 2 + inputs.size

private abbrev Eight := [CdeTop.Param.base .u64, .base .u64, .base .u64, .base .u64,
  .base .u64, .base .u64, .base .u64, .base .u64]

-- System V passes words seven and eight on the stack. Exercise both an
-- eight-word adapter call and a nested seven-word call with alignment padding.
private def wideCall (C : CdeTop) : C.Module (CdeTop.Ref C Eight .u64) := do
  let seven ← C.define "seven" <|
    C.argBase (k := .u64) "a" fun a => C.argBase "b" fun b => C.argBase "c" fun c =>
    C.argBase "d" fun d => C.argBase "e" fun e => C.argBase "f" fun f => C.argBase "g" fun g =>
      C.procBody <| cde { return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g }
  C.define "eight" <|
    C.argBase "a" fun a => C.argBase "b" fun b => C.argBase "c" fun c => C.argBase "d" fun d =>
    C.argBase "e" fun e => C.argBase "f" fun f => C.argBase "g" fun g => C.argBase "h" fun h =>
      C.procBody <| cde { return seven a b c d e f h - g }

private def wideSpec : CdeTop.ProcArgs Eight → UInt64
  | (a, b, c, d, e, f, g, h) => a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*h - g

private def checkWide (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let program := wideCall runner.compiler.top
  let model ← IO.ofExcept (Semantics.runModule wideCall)
  let native ← NativeCall.compileModule dir runner program
  let inputs : Array (CdeTop.ProcArgs Eight) :=
    #[(1, 2, 3, 4, 5, 6, 7, 8), (9, 0, 8, 3, 0, 1, 0xffffffffffffffff, 0x8000000000000000)]
  unless (← native.invokeMany inputs) == inputs.map wideSpec do
    throw <| IO.userError s!"Incorrect eight-word call on {runner.name}"
  let fs ← IO.ofExcept (X64Cde.compileModule (wideCall X64Cde.top))
  for xs in inputs do
    let (a, b, c, d, e, f, g, h) := xs
    unless (model.symbol a b c d e f g h).toOption == some (wideSpec xs) do
      throw <| IO.userError "Incorrect eight-word call in Lean"
    let actual ← X64.execute fs { entry := "eight", args := #[a, b, c, d, e, f, g, h] }
    unless actual == .returned (wideSpec xs) #[] do
      throw <| IO.userError s!"Incorrect eight-word call in Kraken x86-64: {repr actual}"
  return inputs.size

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) : IO Nat := do
  let wide ← checkWide dir runner
  let cycles ← While.check dir runner
  let copies ← checkCopies dir runner
  let writes ← checkWritable dir runner
  let echo ← NativeCall.compileModule dir runner (namedEcho runner.compiler.top)
  let floating := #[0.0, -0.0, 7.5]
  unless (← echo.invokeMany floating).map Float.toBits == floating.map Float.toBits do
    throw (IO.userError "Incorrect result from a keyword-named Kraken export")
  let entry ← NativeCall.compileModule dir runner (hostedMain runner.compiler.top)
  unless (← entry.invokeMany #[()]) == #[-513] do
    throw (IO.userError "The compiled main procedure returned the wrong scalar")
  let checked ← NativeCall.compileModule dir runner (checkedCall runner.compiler.top)
  checkRejected checked "empty-call-argument" #[]
  let program := procedures runner.compiler.top
  let scalars := #[0, 3, 0xffffffffffffffff]
  let sq ← checkEntry dir runner config "square" (Exports.square <$> program) Spec.square id scalars
  let plus ← checkEntry dir runner config "square_plus_one" (Exports.squarePlusOne <$> program)
    Spec.squarePlusOne id scalars
  let sum ← checkEntry dir runner config "sum_of_squares" (Exports.sumOfSquares <$> program)
    Spec.sumOfSquares List.toArray #[[], [1, 2, 3], [0xffffffffffffffff, 1]]
  let localArray ← checkEntry dir runner { config with numTests := 0 } "from_local" (fromLocal runner.compiler.top)
    (fun () => 13) id #[()]
  let aliases ← checkEntry dir runner { config with numTests := 0 } "nested_pair" (aliasEntry runner.compiler.top)
    (fun () => 10) id #[()]
  let slots ← checkEntry dir runner config "swapped_dimensions" (swappedDimensions runner.compiler.top)
    (fun (xs, ys) => 100 * ys.length.toUInt64 + xs.length.toUInt64)
    (fun (xs, ys) => (xs.toArray, ys.toArray))
    (#[(List.replicate 3 0, [0]), ([4, 5], []), ([], [1, 2]), ([], [])] :
      Array (List UInt8 × List UInt8))
  let arrays : Array (List UInt8) := #[[], [2, 4, 6], List.replicate 17 1]
  let probe ← checkEntry dir runner config "probe" (independentModule runner.compiler.top)
    (fun _ => 7) List.toArray arrays
  let lengths ← checkEntry dir runner config "array_length" (exportedLength runner.compiler.top)
    (fun xs => xs.length.toUInt64) List.toArray arrays
  let shared ← checkEntry dir runner config "shared_length" (sharedLength runner.compiler.top)
    (fun (_, ys) => 2 + ys.length.toUInt64) (fun (xs, ys) => (xs.toArray, ys.toArray))
    (#[(List.replicate 3 0, [0]), ([4, 5], []), ([], [1, 2, 3])] : Array (List UInt8 × List UInt8))
  -- Generate ordinary integer gains with an exact binary32 representation.
  let _ : Plausible.Arbitrary Int16 := ⟨UInt16.toInt16 <$> Plausible.Arbitrary.arbitrary⟩
  let _ : Plausible.Shrinkable Int16 := ⟨fun x =>
    Plausible.Shrinkable.shrink x.toUInt16 |>.map UInt16.toInt16⟩
  let mixedCases ← checkEntry dir runner config "forward" (mixed runner.compiler.top)
    (fun (offset, left, gain, right_) =>
      Spec.sumOfSquares left - Spec.sumOfSquares right_ + offset.toInt64.toUInt64 + gain.toUInt64 + 3)
    (fun (offset, left, gain, right_) =>
      (offset, left.toArray, gain.toUInt32.toFloat32, right_.toArray))
    (#[(0, [], 0, []), (-3, [2, 3], 5, []), (7, [], 2, [0xffffffffffffffff])]
      : Array (Int16 × List UInt64 × UInt8 × List UInt64))
  return wide + cycles + copies + writes + floating.size + sq + plus + sum + localArray +
    aliases + slots + probe + lengths + shared + mixedCases

end LeanGenTests.Procedures
