import LeanGenTests.NativeCall

/-! Generate byte expression shapes as test data. Evaluate each case with ordinary
UInt8 operations and send the same inputs to the compiled kernel. -/

set_option autoImplicit false

namespace LeanGenTests.WordPrograms

open LeanGen LeanGen.Testing

private inductive Op where
  | add | sub | mul | div | mod | lt | and | or | xor | shl | shr
  deriving Repr

private inductive Expr where
  | x | y | literal (n : UInt8)
  | neg (a : Expr)
  | binary (op : Op) (a b : Expr)
  deriving Repr

private def Expr.eval (x y : UInt8) : Expr → UInt8
  | .x => x
  | .y => y
  | .literal n => n
  | .neg a => -(a.eval x y)
  | .binary op a b =>
    let l := a.eval x y
    let r := b.eval x y
    match op with
    | .add => l + r | .sub => l - r | .mul => l * r | .div => l / r
    | .mod => l % r | .lt => if l < r then 251 else x
    | .and => l &&& r | .or => l ||| r | .xor => l ^^^ r
    | .shl => l <<< r | .shr => l >>> r

private def Expr.emit (C : Cde) {σ : Cde.Region} (x y : C.Exp σ .u8) : Expr → C.Exp σ .u8
  | .x => x
  | .y => y
  | .literal n => C.lit n
  | .neg a => C.neg (a.emit C x y)
  | .binary op a b =>
    let l := a.emit C x y
    let r := b.emit C x y
    match op with
    | .add => C.add l r | .sub => C.sub l r | .mul => C.mul l r | .div => C.div l r
    | .mod => C.mod l r | .lt => C.cond (C.lt l r) (C.lit 251) x
    | .and => C.logAnd l r | .or => C.logOr l r | .xor => C.logXor l r
    | .shl => C.shiftLeft l r | .shr => C.shiftRight l r

private def draw (n : Nat) : Plausible.Gen Nat := do
  return (← Plausible.Gen.choose Nat 0 n (Nat.zero_le _)).val

private def leaf : Plausible.Gen Expr := do
  match ← draw 3 with
  | 0 => return .x
  | 1 => return .y
  | _ => return .literal (← Plausible.Arbitrary.arbitrary)

private def generate : Nat → Plausible.Gen Expr
  | 0 => leaf
  | d + 1 => do
    match ← draw 12 with
    | 0 => leaf
    | 1 => return .neg (← generate d)
    | n =>
      let op := match n with
        | 2 => Op.add | 3 => .sub | 4 => .mul | 5 => .div | 6 => .lt | 7 => .mod
        | 8 => .and | 9 => .or | 10 => .xor | 11 => .shl | _ => .shr
      return .binary op (← generate d) (← generate d)

private def Expr.shrink : Expr → List Expr
  | .x | .y => []
  | .literal n => (Plausible.Shrinkable.shrink n).map .literal
  | .neg a => a :: a.shrink.map .neg
  | .binary op a b => [a, b] ++ a.shrink.map (fun smaller => .binary op smaller b) ++ b.shrink.map (.binary op a)

private structure Case where
  bound : Expr
  body : Expr
  x : UInt8
  y : UInt8
  deriving Repr

private instance : Plausible.Arbitrary Case := ⟨do
  return ⟨← generate 3, ← generate 2, ← Plausible.Arbitrary.arbitrary, ← Plausible.Arbitrary.arbitrary⟩⟩

private instance : Plausible.Shrinkable Case := ⟨fun c =>
  c.bound.shrink.map (fun e => {c with bound := e}) ++ c.body.shrink.map (fun e => {c with body := e}) ++
  (Plausible.Shrinkable.shrink (c.x, c.y)).map (fun (x, y) => {c with x, y})⟩

private def Case.kernel (c : Case) (C : Cde) (xs : C.Exp .empty (.array (.param 0) .u8)) : C.Stm .empty .u8 :=
  let x := C.getAtIndex xs (C.index 0)
  let y := C.getAtIndex xs (C.index 1)
  C.letL (c.bound.emit C x y) fun z => C.ret (c.body.emit C z y)

private def runBatch (dir : System.FilePath) (runner : NativeCall.Runner) (cases : Array Case) :
    IO (Array UInt8) := do
  let kernels := cases.zipIdx.map fun (c, i) => (s!"word_{i}", c.kernel runner.compiler.backend)
  let compiled ← NativeCall.compileArray dir runner .u8 .u8 kernels
  compiled.invokeMany (cases.zipIdx.map fun (c, i) => ⟨i, #[c.x, c.y]⟩)

/-- Isolate a failing compile or run before shrinking, so the diagnostic always
belongs to the particular expression reported. Successful suites compile in one batch. -/
private def observations (dir : System.FilePath) (runner : NativeCall.Runner) (cases : Array Case) :
    IO (Array (Except String UInt8)) := do
  if cases.isEmpty then return #[]
  try return (← runBatch dir runner cases).map .ok
  catch batchError =>
    if cases.size == 1 then return #[.error (toString batchError)]
    cases.mapM fun c => do
      try
        let result ← runBatch dir runner #[c]
        return .ok result[0]!
      catch err => return .error (toString err)

private def destinations (C : Cde) : Array (String × C.Stm .empty .u8) := Id.run do
  let negOne := C.neg (C.lit (k := .u8) 1)
  return #[("return_byte", C.ret negOne),
    ("let_byte", C.letL negOne C.ret),
    ("local_byte", C.withLocal negOne fun v => C.ret (C.dref v)),
    ("store_byte", C.withLocal (C.lit (k := .u8) 0) fun v =>
      C.seq (C.assign v (C.weaken negOne)) (C.ret (C.dref v))),
    ("compound_byte", C.withLocal (C.lit (k := .u8) 0) fun v =>
      C.seq (C.addAssign v (C.weaken negOne)) (C.ret (C.dref v))),
    ("array_byte", C.newArray (.array fun _ : Fin 1 => .value negOne) fun p =>
      C.ret (C.arrayGet' (C.load p) (C.fin (0 : Fin 1))))]

private def checkPredicates (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let C := runner.compiler.backend
  let pred (which : Nat) (xs : runner.compiler.ArrayArg 0 .u8) :=
    let x := C.getAtIndex xs (C.index 0)
    let invalid := C.equal (C.getAtIndex xs (C.arrayLen xs)) (C.lit 0)
    let disjoint := C.and (C.lt x (C.lit 1)) (C.gt x (C.lit 7))
    let p := match which with
      | 0 => C.and disjoint invalid
      | 1 => C.or (C.equal x x) invalid
      | _ => C.or disjoint invalid
    C.ret (C.cond p (C.lit (k := .u8) 1) (C.lit 0))
  let stored := (destinations C).map fun (name, body) => (name, fun _ : runner.compiler.ArrayArg 0 .u8 => body)
  let compiled ← NativeCall.compileArray dir runner .u8 .u8 <|
    #[("disjoint", pred 0), ("short_or", pred 1), ("demand_right", pred 2)] ++ stored
  let bytes := (Array.range 256).map Nat.toUInt8
  let args := (bytes.map fun x => NativeCall.ArrayArgs.ofList 0 [x]) ++ (bytes.map fun x => .ofList 1 [x]) ++
    (stored.zipIdx.map fun (_, i) => .ofList (i + 3) [])
  let expected := (bytes.map fun x => if x < 1 && x > 7 then (1 : UInt8) else 0) ++
    Array.replicate bytes.size 1 ++ Array.replicate stored.size (-(1 : UInt8))
  unless (← compiled.invokeMany args) == expected do throw (IO.userError s!"Byte regression ({runner.name})")
  checkRejected compiled "demanded-right-operand" (.ofList 2 [3])
  return args.size

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) : IO Nat := do
  let fixed ← checkPredicates dir runner
  let property : Differential Case UInt8 Case (Except String UInt8) := {
    spec := fun c => c.body.eval (c.bound.eval c.x c.y) c.y
    adapter := ⟨id, id⟩
    invokeMany := observations dir runner }
  let report ← property.run config #[⟨.neg (.literal 1), .x, 0, 0⟩,
    ⟨.binary .sub .x .y, .binary .lt .x .y, 0, 255⟩]
  if let some fail := report.failure then
    throw (IO.userError s!"Generated word kernel ({runner.name}, seed {config.seed}, {report.shrinks} shrinks)\n{repr fail}")
  return fixed + report.checked

end LeanGenTests.WordPrograms
