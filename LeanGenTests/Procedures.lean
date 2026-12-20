import LeanGen.VerifiedCCde.ModuleCorrectness
import LeanGenTests.Fixtures.Procedures.Correctness

set_option autoImplicit false

namespace LeanGenTests.Procedures

open LeanGen LeanGenTests.Fixtures.Procedures
open LeanGen.VerifiedCCde (top compileKernel compileModule compileWritable)
open scoped LeanGen.Cde

-- Applying a related callee to a computed scalar and a sized array preserves the relation.
example {A B : CdeTop.Operations} {R : CdeTop.Operations.Relation A B} {σ : Cde.Region} {n : Cde.Dim}
    {f : A.Symbol [.base .u64, .array .u8] .u64} {g : B.Symbol [.base .u64, .array .u8] .u64}
    (callee : R.symbol _ _ f g) {x y} (scalar : R.exp σ .u64 x y)
    {xs ys} (array : R.exp σ (.array n .u8) xs ys) :
    CdeTop.Operations.Derives R (.exp σ .u64) (A.call f (A.add x x) xs) (B.call g (B.add y y) ys) := by
  cde_derivation

-- A scalar callee cannot be applied to an array or used as a statement.
example (C : CdeTop) (square : Unary C) (_xs : C.Exp .empty (.array 2 .u64))
    (x : C.Exp .empty .u64) : C.Stm .empty .u64 := by
  fail_if_success exact C.ret (square _xs)
  fail_if_success exact square x
  exact C.ret (square x)

example (f : top.Symbol [.base .u64] .u64) : top.Symbol [.base .u64] .u64 := by
  fail_if_success have _ : top.Symbol [.array .u32] .u64 := f
  exact f

#guard !(compileModule (do
  let _ ← top.define "square" (Kernel.square top)
  top.define "square" (Kernel.square top))).isOk

-- A reference from another module must resolve to the definition its caller used.
private def foreignCaller : Except String VerifiedCCde.Checked := do
  let square ← (top.define "square" (Kernel.square top)).run
  compileModule (do
    let _ ← top.define "square" <| top.argBase (k := .u64) "x" fun x =>
      top.procBody (top.ret x)
    top.define "caller" (Kernel.squarePlusOne top square))

#guard !foreignCaller.isOk

private def checkProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (proc : top.Proc ps r) := compileModule (top.define name proc)

#guard !(checkProc "" (Kernel.square top)).isOk
#guard (checkProc "return" (Kernel.square top)).isOk
#guard (checkProc "PTRDIFF_MAX" (Kernel.square top)).isOk

private def floatEcho (C : CdeTop) : C.Proc [.base .f64] .f64 :=
  C.argBase "DECIMAL_DIG" fun x => C.procBody (C.ret x)

-- The module exports a keyword and calls through a symbol sharing a libc naming prefix.
private def namedEcho (C : CdeTop) : C.Module (CdeTop.Ref C [.base .f64] .f64) := do
  let echo ← C.define "PTRDIFF_MAX" (floatEcho C)
  let forward ← C.define "strided_echo" (C.argBase "x" fun x => C.procBody (C.ret (echo x)))
  C.define "return" (C.argBase "x" fun x => C.procBody (C.ret (forward x)))

#guard (compileModule (namedEcho top)).isOk
#guard (checkProc "DECIMAL_DIG" (floatEcho top)).isOk
#guard (Semantics.runProc "DECIMAL_DIG" floatEcho).isOk
#guard !(checkProc "bad_capture" <| top.argArray .read (k := .u32) "xs" fun xs =>
  let free := CdeTop.Link.external "unbound" (xs.lower {})
  top.procBody (top.ret (top.getAtIndex free (top.index 0)))).isOk

-- A scalar between two arrays consumes an argument word but no dimension slot.
private def addFirst (C : CdeTop) : C.Proc [.array .u32, .base .u32] .u32 (some .u32) :=
  C.argArray .read "xs" fun xs => C.argBase "bias" fun bias =>
    C.argArray .write "ys" fun {m} ys =>
      let i := C.checkFin m (C.index 0)
      let v := C.add (C.getAtIndex (C.weaken xs) (C.index 0)) (C.weaken bias)
      C.seq (C.arraySet ys i v) (C.ret (C.arrayGet' (C.arrayView ys) i))

#guard (compileWritable "add_first" addFirst).isOk

example : ((Semantics.runProc "add_first" addFirst).map (fun f => f #[7] 5 #[0, 9])) =
    .ok (.ok (12, #[12, 9])) := by rfl'

example (C : CdeTop) : C.Proc [.array .u32, .base .u32] .u32 (some .u32) := by
  fail_if_success have _ : C.Proc [.array .u32, .base .u32] .u32 := addFirst C
  exact addFirst C

private def badDimension (C : CdeTop) : C.Proc [] .u64 (some .u32) :=
  C.argArray .write "ys" fun _ => C.ret (C.sizeOps.toUInt64 (C.dim (.param 1)))

#guard !(Semantics.runProc "bad_dimension" badDimension).isOk
#guard !(compileWritable "bad_dimension" badDimension).isOk

#guard !(VerifiedCCde.procedure "bad_write" (show top.Proc [] .u32 (some .u32) from
  top.argArray .write "ys" fun ys =>
    let C := top
    let free := CdeTop.Link.external "unbound" (ys.pointer.lower {})
    C.ret (C.getAtIndex (C.arrayView { ys with pointer := free }) (C.index 0)))).isOk

-- Keep hosted runtime symbols available for linking.
private def plusTwo (C : CdeTop) : C.Proc [.base .i32] .i32 :=
  C.argBase "x" fun x => C.procBody (C.ret (C.add x (C.lit 2)))

#guard !(checkProc "abs" (plusTwo top)).isOk
#guard !(checkProc "div" (plusTwo top)).isOk
#guard !(checkProc "sqrtf" (plusTwo top)).isOk
#guard !(checkProc "memcpy" (plusTwo top)).isOk
#guard !(Semantics.runProc "abs" plusTwo).isOk
#guard (Semantics.runProc "total" plusTwo).isOk
#guard (checkProc "abs_offset" (plusTwo top)).isOk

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

#guard (compileModule (mixed top)).isOk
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

-- Both read-only arguments of the first call alias the same local array.
set_option maxHeartbeats 6000000 in
example : ∃ u, compileModule (aliasEntry top) = .ok u ∧
    VerifiedCCde.Preservation.ModuleAgrees u "nested_pair" [] .u64 (fun _ => .ok 10) := by
  have success : (compileModule (aliasEntry top)).isOk = true := by decide +kernel
  cases h : compileModule (aliasEntry top) with
  | error msg => rw [h] at success; contradiction
  | ok u =>
    refine ⟨u,rfl,VerifiedCCde.compileModule_spec aliasModule (p := nestedPair) .here
      (fun refs => refs (p := nestedPair) .here) h (fun _ => (10 : UInt64)) ?_⟩
    rintro ⟨⟩
    rfl'

example {u : VerifiedCCde.Checked} (ok : compileModule (procedures top) = .ok u) :
    VerifiedCCde.Preservation.ModuleAgrees u "square_plus_one" [.base .u64] .u64
      (fun x => .ok (Spec.squarePlusOne x)) := by
  apply VerifiedCCde.compileModule_spec procedureModule (p := plusDecl) (.there (.there .here))
    (selectExports top) ok Spec.squarePlusOne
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

#guard (compileModule (hostedMain top)).isOk

private def wrongMainResult (C : CdeTop) : C.Proc [] .u64 := C.procBody (C.ret (C.lit 7))

#guard !(Semantics.runProc "main" wrongMainResult).isOk
#guard !(checkProc "main" (wrongMainResult top)).isOk
#guard !(Semantics.runProc "main" plusTwo).isOk
#guard !(checkProc "main" (plusTwo top)).isOk

-- Standalone exports follow the same ABI as linked procedures. The C storage
-- type alone cannot distinguish Int32 from UInt32.
private def exitCode : CdeTop.Kernel [] .i32 := .of fun C => C.procBody (C.ret (C.lit 0))
private def echoInt : CdeTop.Kernel [.base .i32] .i32 := .of fun C =>
  C.argBase "x" fun x => C.procBody (C.ret x)

#guard (compileKernel "main" exitCode).isOk
#guard !(compileKernel "main" Kernel.pairedCursors).isOk
#guard !(compileKernel "main" echoInt).isOk
#guard !(compileKernel "abs" echoInt).isOk
#guard !(compileKernel "lean_gen_cast" echoInt).isOk
#guard (compileKernel "abs_offset" echoInt).isOk

private def dimension : Cde.Dim → CdeTop.Kernel [] .u64 := fun n =>
  .of fun C => C.procBody (C.ret (C.sizeOps.toUInt64 (C.dim n)))

-- A standalone kernel with no array parameters has no runtime dimension slots.
#guard !(Semantics.runKernel "dimension" (dimension (.param 0))).isOk
#guard !(compileKernel "dimension" (dimension (.param 0))).isOk
#guard (compileKernel "dimension" (dimension (.fixed (2^64 - 1)))).isOk
#guard !(compileKernel "dimension" (dimension (.fixed (2^64)))).isOk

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
#guard !(compileModule (some <$> entryExport top "chosen" true)).isOk
#guard !(compileModule (entryExport top "other" false)).isOk
#guard (compileModule (entryExport top "chosen" false)).isOk
#guard (Semantics.runModule (fun C => entryExport C "chosen" false)).isOk

#guard !(Semantics.runModule renamedExport).isOk
#guard !(compileModule (renamedExport top)).isOk
#guard !(Semantics.runModule (fun C => rawExport C true)).isOk
#guard !(compileModule (rawExport top true)).isOk
#guard !(compileModule (some <$> rawExport top true)).isOk
#guard (compileModule (rawExport top false)).isOk
example : ((Semantics.runModule (fun C => rawExport C false)).map (·.value ())) = .ok (.ok 1) := by rfl'

private def wrongPair (C : CdeTop) : C.Module (Bool × CdeTop.Ref C [] .u32) := do
  return (true, ← wrongExport C)

private def optionalExport (C : CdeTop) (outside : Bool) : C.Module (Option (CdeTop.Ref C [] .u32)) := do
  let f ← if outside then wrongExport C else C.define "chosen" (C.procBody (C.ret (C.u32 1)))
  return some f

private def groupedExports (C : CdeTop) : C.Module (List (Array (Option (CdeTop.Ref C [] .u32)))) := do
  return [#[], #[none, ← optionalExport C true]]

private def linksWrapped {α : Type} [CdeTop.CheckExport top α]
    (wrap : CdeTop.Ref top [] .u32 → α) : Bool :=
  (compileModule (wrap <$> wrongExport top)).isOk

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
#guard !(compileModule (wrongPair top)).isOk
#guard !(compileModule (wrongExport top)).isOk

#guard !(Semantics.runModule (fun C => optionalExport C true)).isOk
#guard !(compileModule (optionalExport top true)).isOk
#guard !(Semantics.runModule groupedExports).isOk
#guard !(compileModule (groupedExports top)).isOk
#guard !linksWrapped (fun f => (Except.ok #v[f] : Except String _))
#guard !linksWrapped (fun f => (Except.error (Sum.inr f) : Except (Sum Unit _) Unit))
#guard linksWrapped (fun _ => (none : Option (CdeTop.Ref top [] .u32)))
example : ((Semantics.runModule (fun C => optionalExport C false)).map (fun f => f.map (·.symbol ()))) =
    .ok (some (.ok 1)) := by rfl'
example (x : UInt32) : ((Semantics.runProc "capture_probe" captureProbe).map (· x)) =
    .ok (.ok x) := by rfl'
example : ((Semantics.runProc "copy_probe" copyProbe).map (· ())) = .ok (.ok 7) := by rfl'

private abbrev Eight := [CdeTop.Param.base .u64, .base .u64, .base .u64, .base .u64,
  .base .u64, .base .u64, .base .u64, .base .u64]

-- The outer call has eight arguments and forwards seven to the callee.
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

-- The Lean interpreter accepts this call. The verified compiler currently allows six parameters.
#guard match compileModule (wideCall top) with
  | .error message => message.contains "[bounds.params]"
  | .ok _ => false
#guard ((Semantics.runModule wideCall).toOption.bind fun f =>
  (f.symbol 1 2 3 4 5 6 7 8).toOption) == some (wideSpec (1, 2, 3, 4, 5, 6, 7, 8))

end LeanGenTests.Procedures
