import LeanGen.Examples.Procedures.Correctness
import LeanGen.LLVM.ModulePreservation
import LeanGenTests.While

set_option autoImplicit false

namespace LeanGenTests.Procedures

open LeanGen LeanGen.Testing LeanGen.Examples.Procedures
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
    (mode : NativeCall.CompilerMode) (config : Configuration) (name : String)
    (program : LLVMCde.top.Module (CdeTop.Ref LLVMCde.top ps .u64))
    (spec : Input → UInt64) (lower : Input → NativeCall.ProcArgs ps) (edges : Array Input) : IO Nat := do
  let compiled ← NativeCall.compileModule dir mode program
  let test : Differential Input UInt64 (NativeCall.ProcArgs ps) UInt64 := {
    spec, adapter := { lower, liftResult := .ok }, invokeMany := compiled.invokeMany }
  let report ← test.run config edges
  checkReport name compiled mode config test report

-- A scalar callee cannot be applied to an array or used as a statement.
example (C : CdeTop) (square : Unary C) (_xs : C.Exp .closed (.array 2 .u64))
    (x : C.Exp .closed .u64) : C.Stm .closed .u64 := by
  fail_if_success exact C.ret (square _xs)
  fail_if_success exact square x
  exact C.ret (square x)

example (f : LLVMCde.top.Symbol [.base .u64] .u64) : LLVMCde.top.Symbol [.base .u64] .u64 := by
  fail_if_success have _ : LLVMCde.top.Symbol [.array .u32] .u64 := f
  exact f

#guard !(LLVMCde.compileModule (do
  let _ ← LLVMCde.top.define "square" (Kernel.square LLVMCde.top)
  LLVMCde.top.define "square" (Kernel.square LLVMCde.top))).isOk

-- A reference from another module must resolve to the definition its caller used.
private def foreignCaller : Except String LLVM.Program := do
  let square ← (LLVMCde.top.define "square" (Kernel.square LLVMCde.top)).run
  LLVMCde.compileModule (do
    let _ ← LLVMCde.top.define "square" <| LLVMCde.top.argBase (k := .u64) "x" fun x =>
      LLVMCde.top.procBody (LLVMCde.top.ret x)
    LLVMCde.top.define "caller" (Kernel.squarePlusOne LLVMCde.top square))

#guard !foreignCaller.isOk
private def checkProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (proc : LLVMCde.top.Proc ps r) := LLVMCde.compileModule (LLVMCde.top.define name proc)

#guard !(checkProc "" (Kernel.square LLVMCde.top)).isOk
#guard (checkProc "return" (Kernel.square LLVMCde.top)).isOk
#guard (checkProc "PTRDIFF_MAX" (Kernel.square LLVMCde.top)).isOk

private def floatEcho (C : CdeTop) : C.Proc [.base .f64] .f64 :=
  C.argBase "DECIMAL_DIG" fun x => C.procBody (C.ret x)

-- The module exports a keyword and calls through a symbol sharing a libc naming prefix.
private def namedEcho (C : CdeTop) : C.Module (CdeTop.Ref C [.base .f64] .f64) := do
  let echo ← C.define "PTRDIFF_MAX" (floatEcho C)
  let forward ← C.define "strided_echo" (C.argBase "x" fun x => C.procBody (C.ret (echo x)))
  C.define "return" (C.argBase "x" fun x => C.procBody (C.ret (forward x)))

#guard (checkProc "DECIMAL_DIG" (floatEcho LLVMCde.top)).isOk
#guard (Semantics.runProc "DECIMAL_DIG" floatEcho).isOk
#guard !(checkProc "bad_capture" <| LLVMCde.top.argArray (k := .u32) "xs" fun xs =>
  let free := CdeTop.Link.external "unbound" (xs.lower {})
  LLVMCde.top.procBody (LLVMCde.top.ret (LLVMCde.top.getAtIndex free (LLVMCde.top.index 0)))).isOk

-- LLVM recognizes standard library calls by symbol name.
private def plusTwo (C : CdeTop) : C.Proc [.base .i32] .i32 :=
  C.argBase "x" fun x => C.procBody (C.ret (C.add x (C.lit 2)))

#guard !(checkProc "abs" (plusTwo LLVMCde.top)).isOk
#guard !(checkProc "div" (plusTwo LLVMCde.top)).isOk
#guard !(checkProc "sqrtf" (plusTwo LLVMCde.top)).isOk
#guard !(checkProc "memcpy" (plusTwo LLVMCde.top)).isOk
#guard !(Semantics.runProc "abs" plusTwo).isOk
#guard (Semantics.runProc "total" plusTwo).isOk
#guard (checkProc "abs_offset" (plusTwo LLVMCde.top)).isOk
#guard !(LLVMCde.compileArray .u32 .u32 "abs" fun _ => LLVMCde.backend.ret (LLVMCde.backend.u32 7)).isOk

private abbrev Mixed : List CdeTop.Param := [.base .i16, .array .u64, .base .f32, .array .u64]

/-- Forward two independent array bounds, a signed scalar, and a floating-point scalar.
The exported names deliberately coincide with binder hints. -/
private def mixed (C : CdeTop) : C.Module (CdeTop.Ref C Mixed .u64) := do
  let square ← C.define "x" (Kernel.square C)
  let sum ← C.define "acc" (Kernel.sumOfSquares C square)
  let bias ← C.define "bias" (C.procBody (C.ret (C.lit (k := .u64) 3)))
  let combine ← C.define "combine" <|
    C.argBase "x" fun offset => C.argArray "n" fun left =>
      C.argBase "gain" fun gain => C.argArray "acc" fun right =>
        C.procBody <| cde {
          return sum left - sum right + C.cast .u64 offset + C.cast .u64 gain + bias.invoke (σ := .closed)
        }
  C.define "forward" <|
    C.argBase "offset" fun offset => C.argArray "left" fun left =>
      C.argBase "gain" fun gain => C.argArray "right" fun right =>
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
    C.argArray "left" fun left => C.argBase "bias" fun bias => C.argArray "right" fun right =>
      C.procBody <| C.ret <| C.add (C.getAtIndex left (C.index 0)) (C.add bias (C.getAtIndex right (C.index 1)))) <|
  .define localPair (.of fun C refs => C.procBody <|
    C.newArray (.array fun i : Fin 2 => .value (C.lit (k := .u64) (i.val.toUInt64 + 2))) fun p =>
      C.ret (C.call (refs .here) (C.load p) (C.lit 5) (C.load p))) <|
  .define nestedPair (.of fun C refs => C.procBody (C.ret (C.call (refs .here)))) .done

private def aliasEntry (C : CdeTop) : C.Module (CdeTop.Ref C [] .u64) :=
  aliasModule.exportProcedure (p := nestedPair) .here C

example : ((Semantics.runModule aliasEntry).map (·.symbol ())) = .ok (.ok 10) := by rfl'

example {ir : LLVM.Program} {target : LLVM.Target} (compiled : LLVMCde.compileModule (aliasEntry LLVMCde.top) = .ok ir)
    (accepted : (ir.check target).isOk = true) :
    LLVM.Preservation.Agrees .u64 (.ok 10) (ir.lower target.width) `nested_pair {} target.width := by
  apply LLVM.Preservation.module_export_agrees aliasModule (p := nestedPair) .here (fun refs => refs .here)
    () compiled accepted
  · change (#[] : LLVM.Eval.Memory).all _ = true
    simp
  · rfl'

/-- A call must evaluate an argument even when the callee discards its value. -/
private def checkedCall (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u64] .u64) := do
  let ignoreArg ← C.define "ignore_arg" <| C.argBase (k := .u64) "x" fun _ =>
    C.procBody (C.ret (C.lit (k := .u64) 0))
  C.define "checked_call" <| C.argArray "xs" fun xs =>
    C.procBody (C.ret (ignoreArg (C.getAtIndex xs (C.index 0))))

example : ((Semantics.runModule checkedCall).map (·.symbol #[])) = .ok (.error .outOfBounds) := by
  rfl'

/-- The kernel may export EOF and main. Its parameter hint also names a stdint.h macro. -/
private def hostedMain (C : CdeTop) : C.Module (CdeTop.Ref C [] .i32) := do
  let echo ← C.define "EOF" <| C.argBase (k := .i32) "PTRDIFF_MAX" fun x =>
    C.procBody (C.ret x)
  C.define "main" (C.procBody (C.ret (echo (C.lit (-513)))))

private def wrongMainResult (C : CdeTop) : C.Proc [] .u64 := C.procBody (C.ret (C.lit 7))

#guard !(Semantics.runProc "main" wrongMainResult).isOk
#guard !(checkProc "main" (wrongMainResult LLVMCde.top)).isOk
#guard !(Semantics.runProc "main" plusTwo).isOk
#guard !(checkProc "main" (plusTwo LLVMCde.top)).isOk
#guard !(LLVMCde.compileArray .u32 .u32 "main" fun _ => LLVMCde.backend.ret (LLVMCde.backend.u32 7)).isOk

private def shapeDecl : CdeTop.Prototype := ⟨"shape", [.array .u8, .base .u32, .array .u8], .u64⟩
private def swapDecl : CdeTop.Prototype := ⟨"swapped_dimensions", [.array .u8, .array .u8], .u64⟩

private def shapeKernel : CdeTop.Kernel shapeDecl.params .u64 :=
  .of (fun C => C.argArray (k := .u8) "xs" fun {n} _ => C.argBase (k := .u32) "padding" fun _ =>
      C.argArray (k := .u8) "ys" fun {m} _ =>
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
    C.argArray "first" fun xs => C.argArray "second" fun ys =>
      C.procBody (C.ret (C.call (refs .here) ys (C.lit 0) xs))) .done

private def swappedDimensions (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8, .array .u8] .u64) :=
  swapModule.exportProcedure (p := swapDecl) .here C

private def unequalInputs : Array UInt8 × Array UInt8 := (#[0, 0, 0], #[0])

private theorem swapped_source : ((Semantics.runModule swappedDimensions).map
    (fun f => f.symbol unequalInputs.1 unequalInputs.2)) =
    .ok (.ok 103) := by rfl'

example {ir : LLVM.Program} {target : LLVM.Target}
    (compiled : LLVMCde.compileModule (swappedDimensions LLVMCde.top) = .ok ir)
    (accepted : (ir.check target).isOk = true) :
    LLVM.Preservation.Agrees .u64 (.ok 103) (ir.lower target.width) `swapped_dimensions
      (LLVM.Preservation.Invocation.ofInputs [.array .u8, .array .u8] unequalInputs {}) target.width := by
  apply LLVM.Preservation.module_export_agrees swapModule (p := swapDecl) .here (fun refs => refs .here)
    unequalInputs compiled accepted
  · simp [LLVM.Preservation.Invocation.Fits, LLVM.Preservation.Invocation.ofInputs, CdeTop.ProcArgs.foldl,
      LLVM.Preservation.Invocation.push, swapDecl, unequalInputs, LLVM.Eval.Allocation.input]
    cases target.width <;> decide
  · exact swapped_source

private def independentModule (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8] .u64) := do
  let zero := C.procBody (C.ret (C.u32 0))
  let _ ← C.define "first" zero
  C.define "probe" <| C.argArray "xs" fun _ =>
    let linked := (C.define "standalone" zero).run.isOk
    let reserved := (C.define "abs" (plusTwo C)).run.isOk
    C.procBody (C.ret (C.lit (if linked && !reserved then 7 else 9)))

example : ((Semantics.runModule independentModule).map (·.symbol #[1, 2])) = .ok (.ok 7) := by rfl'

-- A parameter extent is an object-language expression, including in a scalar return.
example (C : Cde) (n : Cde.Dim) : C.Exp .closed .index := by
  fail_if_success have _ : Nat := n.eval C.sizes
  fail_if_success have _ : Cde.Dim.Types := C.dimTypes
  exact C.dim n

private def arrayLength (C : CdeTop) : C.Proc [.array .u8] .u64 :=
  C.argArray "xs" fun xs => C.procBody (C.ret (C.sizeOps.toUInt64 (C.arrayLen xs)))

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
  C.define "shared_length" <| C.argArray "first" fun _ => C.argArray "second" fun ys =>
    C.procBody (C.ret (C.add (localLength.invoke (σ := .closed)) (copy ys)))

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
#guard !(LLVMCde.compileModule (some <$> entryExport LLVMCde.top "chosen" true)).isOk
#guard !(LLVMCde.compileModule (entryExport LLVMCde.top "other" false)).isOk
#guard (LLVMCde.compileModule (entryExport LLVMCde.top "chosen" false)).isOk
#guard (Semantics.runModule (fun C => entryExport C "chosen" false)).isOk

#guard !(Semantics.runModule renamedExport).isOk
#guard !(LLVMCde.moduleEntry (renamedExport LLVMCde.top)).isOk
#guard !(Semantics.runModule (fun C => rawExport C true)).isOk
#guard !(LLVMCde.compileModule (rawExport LLVMCde.top true)).isOk
#guard !(LLVMCde.compileModule (some <$> rawExport LLVMCde.top true)).isOk
#guard (LLVMCde.compileModule (rawExport LLVMCde.top false)).isOk
example : ((Semantics.runModule (fun C => rawExport C false)).map (·.value ())) = .ok (.ok 1) := by rfl'

private def wrongPair (C : CdeTop) : C.Module (Bool × CdeTop.Ref C [] .u32) := do
  return (true, ← wrongExport C)

private def optionalExport (C : CdeTop) (outside : Bool) : C.Module (Option (CdeTop.Ref C [] .u32)) := do
  let f ← if outside then wrongExport C else C.define "chosen" (C.procBody (C.ret (C.u32 1)))
  return some f

private def groupedExports (C : CdeTop) : C.Module (List (Array (Option (CdeTop.Ref C [] .u32)))) := do
  return [#[], #[none, ← optionalExport C true]]

private def linksWrapped {α : Type} [CdeTop.CheckExport LLVMCde.top α]
    (wrap : CdeTop.Ref LLVMCde.top [] .u32 → α) : Bool :=
  (LLVMCde.compileModule (wrap <$> wrongExport LLVMCde.top)).isOk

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
#guard !(LLVMCde.compileModule (wrongPair LLVMCde.top)).isOk
#guard !(LLVMCde.compileModule (wrongExport LLVMCde.top)).isOk
#guard !(LLVMCde.moduleEntry (wrongExport LLVMCde.top)).isOk
#guard !(Semantics.runModule (fun C => optionalExport C true)).isOk
#guard !(LLVMCde.compileModule (optionalExport LLVMCde.top true)).isOk
#guard !(Semantics.runModule groupedExports).isOk
#guard !(LLVMCde.compileModule (groupedExports LLVMCde.top)).isOk
#guard !linksWrapped (fun f => (Except.ok #v[f] : Except String _))
#guard !linksWrapped (fun f => (Except.error (Sum.inr f) : Except (Sum Unit _) Unit))
#guard linksWrapped (fun _ => (none : Option (CdeTop.Ref LLVMCde.top [] .u32)))
example : ((Semantics.runModule (fun C => optionalExport C false)).map (fun f => f.map (·.symbol ()))) =
    .ok (some (.ok 1)) := by rfl'
example (x : UInt32) : ((Semantics.runProc "capture_probe" captureProbe).map (· x)) =
    .ok (.ok x) := by rfl'
example : ((Semantics.runProc "copy_probe" copyProbe).map (· ())) = .ok (.ok 7) := by rfl'

private def checkCopies (dir : System.FilePath) (mode : NativeCall.CompilerMode) : IO Nat := do
  let c ← NativeCall.compileModule dir mode (copied LLVMCde.top false false)
  let probe ← NativeCall.compileProc dir mode "copy_probe" (copyProbe LLVMCde.top)
  let capture ← NativeCall.compileProc dir mode "capture_probe" (captureProbe LLVMCde.top)
  let inputs := #[0, 34, 0xffffffff]
  unless (← c.invokeMany #[()]) == #[23] && (← probe.invokeMany #[()]) == #[7] &&
      (← capture.invokeMany inputs) == inputs do
    throw (IO.userError s!"Native procedure identity disagrees with the Lean examples ({mode.name})")
  return 2 + inputs.size

def check (dir : System.FilePath) (mode : NativeCall.CompilerMode) (config : Configuration) : IO Nat := do
  let cycles ← While.check dir mode
  let copies ← checkCopies dir mode
  let echo ← NativeCall.compileModule dir mode (namedEcho LLVMCde.top)
  let floating := #[0.0, -0.0, 7.5]
  unless (← echo.invokeMany floating).map Float.toBits == floating.map Float.toBits do
    throw (IO.userError "Incorrect result from a keyword-named LLVM export")
  let entry ← NativeCall.compileModule dir mode (hostedMain LLVMCde.top)
  unless (← entry.invokeMany #[()]) == #[-513] do
    throw (IO.userError "The compiled main procedure returned the wrong scalar")
  let checked ← NativeCall.compileModule dir mode (checkedCall LLVMCde.top)
  checkRejected checked "empty-call-argument" #[]
  let program := procedures LLVMCde.top
  let scalars := #[0, 3, 0xffffffffffffffff]
  let sq ← checkEntry dir mode config "square" (Exports.square <$> program) Spec.square id scalars
  let plus ← checkEntry dir mode config "square_plus_one" (Exports.squarePlusOne <$> program)
    Spec.squarePlusOne id scalars
  let sum ← checkEntry dir mode config "sum_of_squares" (Exports.sumOfSquares <$> program)
    Spec.sumOfSquares List.toArray #[[], [1, 2, 3], [0xffffffffffffffff, 1]]
  let localArray ← checkEntry dir mode { config with numTests := 0 } "from_local" (fromLocal LLVMCde.top)
    (fun () => 13) id #[()]
  let aliases ← checkEntry dir mode { config with numTests := 0 } "nested_pair" (aliasEntry LLVMCde.top)
    (fun () => 10) id #[()]
  let slots ← checkEntry dir mode config "swapped_dimensions" (swappedDimensions LLVMCde.top)
    (fun (xs, ys) => 100 * ys.length.toUInt64 + xs.length.toUInt64)
    (fun (xs, ys) => (xs.toArray, ys.toArray))
    (#[(List.replicate 3 0, [0]), ([4, 5], []), ([], [1, 2]), ([], [])] :
      Array (List UInt8 × List UInt8))
  let arrays : Array (List UInt8) := #[[], [2, 4, 6], List.replicate 17 1]
  let probe ← checkEntry dir mode config "probe" (independentModule LLVMCde.top)
    (fun _ => 7) List.toArray arrays
  let lengths ← checkEntry dir mode config "array_length" (exportedLength LLVMCde.top)
    (fun xs => xs.length.toUInt64) List.toArray arrays
  let shared ← checkEntry dir mode config "shared_length" (sharedLength LLVMCde.top)
    (fun (_, ys) => 2 + ys.length.toUInt64) (fun (xs, ys) => (xs.toArray, ys.toArray))
    (#[(List.replicate 3 0, [0]), ([4, 5], []), ([], [1, 2, 3])] : Array (List UInt8 × List UInt8))
  -- Generate ordinary integer gains with an exact binary32 representation.
  let _ : Plausible.Arbitrary Int16 := ⟨UInt16.toInt16 <$> Plausible.Arbitrary.arbitrary⟩
  let _ : Plausible.Shrinkable Int16 := ⟨fun x =>
    Plausible.Shrinkable.shrink x.toUInt16 |>.map UInt16.toInt16⟩
  let mixedCases ← checkEntry dir mode config "forward" (mixed LLVMCde.top)
    (fun (offset, left, gain, right_) =>
      Spec.sumOfSquares left - Spec.sumOfSquares right_ + offset.toInt64.toUInt64 + gain.toUInt64 + 3)
    (fun (offset, left, gain, right_) =>
      (offset, left.toArray, gain.toUInt32.toFloat32, right_.toArray))
    (#[(0, [], 0, []), (-3, [2, 3], 5, []), (7, [], 2, [0xffffffffffffffff])]
      : Array (Int16 × List UInt64 × UInt8 × List UInt64))
  return cycles + copies + floating.size + sq + plus + sum + localArray + aliases + slots + probe + lengths + shared + mixedCases

end LeanGenTests.Procedures
