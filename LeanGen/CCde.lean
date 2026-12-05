import LeanGen.CdeEx
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

set_option autoImplicit false

namespace LeanGen.CCde

private structure RenderState where
  names : Std.HashMap String Nat := {}
  helpers : Std.HashMap String String := {}
  largestIndex : Nat := 0
  reads : Std.HashSet String := {}

private abbrev Code := StateM RenderState String

private inductive WordOp where
  | add | sub | mul

private def WordOp.symbol : WordOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

private def WordOp.precedence : WordOp → Nat
  | .add | .sub => 11
  | .mul => 12

private inductive CExpr where
  | raw (text : String)
  | bound (name : String) (wideUnsigned : Bool := false)
  | mutableVar (name : String)
  | uint (kind : Cde.IntType) (n : Nat)
  | index (n : Nat)
  | arith (kind : Cde.IntType) (op : WordOp) (left right : CExpr)

private structure Operand where
  text : String
  precedence : Nat := 16
  wideUnsigned : Bool := false

private def Operand.atPrecedence (x : Operand) (p : Nat) : String :=
  if x.precedence < p then s!"({x.text})" else x.text

private def Operand.asUnsigned (x : Operand) : Operand :=
  if x.wideUnsigned then x
  else ⟨s!"(uintmax_t){x.atPrecedence 14}", 14, true⟩

/-- In a chain of unsigned operations the low bits suffice. One wide unsigned operand
prevents signed integer promotions. -/
private def CExpr.operand : CExpr → Operand
  | .raw text | .mutableVar text => { text }
  | .bound name wide => { text := name, wideUnsigned := wide }
  | .uint k n => { text := toString n ++ (if k == .u64 then "ULL" else "UL"), wideUnsigned := true }
  | .index n => { text := s!"((size_t)UINT64_C({n}))" }
  | .arith _ op left right =>
    let a := left.operand
    let b := right.operand
    let a := if b.wideUnsigned then a else a.asUnsigned
    let p := op.precedence
    ⟨s!"{a.atPrecedence p} {op.symbol} {b.atPrecedence (p + 1)}", p, true⟩

/-- A typed C destination performs its own conversion on initialization, assignment or return. -/
private def CExpr.stored : CExpr → String
  | .uint _ n => if n < 2 ^ 63 then toString n else s!"UINT64_C({n})"
  | .index n => if n < 2 ^ 63 then toString n else s!"UINT64_C({n})"
  | e => e.operand.text

/-- Comparisons and remainders observe the word value, including any earlier wraparound. -/
private def CExpr.exact : CExpr → String
  | e@(.arith k ..) => s!"(uint{k.width}_t)({e.operand.text})"
  | e@(.index _) => e.operand.text
  | e => e.stored

private def CExpr.assignment (e : CExpr) (name : String) : String := Id.run do
  if let .arith _ op (.mutableVar target) rhs := e then
    if target == name then
      return s!"{name} {op.symbol}= {rhs.operand.asUnsigned.text};"
  return s!"{name} = {e.stored};"

/-- A C expression with its object scope and result type. -/
structure Exp (σ α : Type) where
  private mk ::
  private base : Cde.TBase α
  private value : StateM RenderState CExpr

private def Exp.code {σ α : Type} (x : Exp σ α) : Code := do
  return (← x.value).exact

private def rawExp {σ α : Type} (base : Cde.TBase α) (src : Code) : Exp σ α :=
  ⟨base, do return .raw (← src)⟩

private def wordOp {σ : Type} (op : WordOp) (x y : Exp σ UInt32) : Exp σ UInt32 :=
  ⟨.word, do return .arith .u32 op (← x.value) (← y.value)⟩

/-- An assignable C local in scope `σ`. -/
structure Mut (σ α : Type) where
  private mk ::
  private base : Cde.TBase α
  private name : String

/-- A C statement with its object scope and result type. -/
structure Stm (σ α : Type) where
  private mk ::
  private code : Code

/-- A C array parameter and its length, indexed by element type. -/
structure ArrayView (α : Type) where
  private mk ::
  private base : Cde.TBase α
  private data : String
  private size : String

/-- The read-only array parameter of the current kernel calling convention. -/
def input : ArrayView UInt32 := ⟨.word, "input", "n"⟩

def scalarName {α : Type} : Cde.TBase α → String
  | .int k => (if k.isSigned then "int" else "uint") ++ s!"{k.width}_t"
  | .f32 => "float"
  | .f64 => "double"
  | .index => "size_t"
  | .bool => "_Bool"

private def fresh (stem : String) : Code := do
  let n ← modifyGet fun s =>
    let n := s.names[stem]?.getD 0
    (n, { s with names := s.names.insert stem (n + 1) })
  return if n == 0 then stem else s!"{stem}{n}"

private def readName (name : String) : Code := do
  modify fun s => { s with reads := s.reads.insert name }
  return name

private def RenderState.discardUnused (state : RenderState) (name : String) : String :=
  if state.reads.contains name then "" else s!"(void){name};"

private def lines (parts : List String) : String :=
  parts |>.filter (!·.isEmpty) |> String.intercalate "\n"

private def indent (s : String) : String :=
  s
    |>.splitOn "\n"
    |>.map ("  " ++ ·)
    |> String.intercalate "\n"

private def localDecl (decl name value body : String) : Code := do
  let unused := (← get) |>.discardUnused name
  return lines [s!"{decl} {name} = {value};", unused, body]

/-- Direct C interpretation with modular word arithmetic and once-only loop bounds. -/
abbrev backend : Cde where
  Exp := Exp
  Mut := Mut
  Arr := ArrayView
  Stm := Stm
  u32 x := ⟨.word, pure (.uint .u32 x.toNat)⟩
  index i _ := ⟨.index, do
    modify fun s => { s with largestIndex := max i s.largestIndex }
    return .index i⟩
  add := wordOp .add
  sub := wordOp .sub
  mul := wordOp .mul
  modConst x n _ := rawExp .word do return s!"({← x.code} % {n.toNat})"
  gt x y := rawExp .bool do return s!"{← x.code} > {← y.code}"
  logAnd x y := rawExp .word do return s!"({← x.code} & {← y.code})"
  equal x y := rawExp .bool do return s!"{← x.code} == {← y.code}"
  indexMin x y := rawExp .index do
    let a ← x.code
    let b ← y.code
    return s!"(({a}) < ({b}) ? ({a}) : ({b}))"
  indexProductUpTo x y k := rawExp .index do
    let a ← x.code
    let b ← y.code
    let cap ← k.code
    return s!"(({b}) && ({a}) > ({cap}) / ({b}) ? ({cap}) : ({a}) * ({b}))"
  indexDiv x y := rawExp .index do
    let a ← x.code
    let b ← y.code
    return s!"(({b}) ? ({a}) / ({b}) : (size_t)0)"
  indexMod x y := rawExp .index do
    let a ← x.code
    let b ← y.code
    return s!"(({b}) ? ({a}) % ({b}) : ({a}))"
  indexLt x y := rawExp .bool do return s!"{← x.code} < {← y.code}"
  and x y := rawExp .bool do return s!"({← x.code} && {← y.code})"
  or x y := rawExp .bool do return s!"({← x.code} || {← y.code})"
  indexEq x y := rawExp .bool do return s!"{← x.code} == {← y.code}"
  indexNext x k := rawExp .index do
    let a ← x.code
    let cap ← k.code
    return s!"(({a}) < ({cap}) ? ({a}) + (size_t)1 : ({cap}))"
  byteIndex x := rawExp .index do return s!"((size_t)({← x.code}))"
  arrayLen array := ⟨.index, do return .bound (← readName array.size)⟩
  arrayGet' array i := rawExp array.base do return s!"{← readName array.data}[{(← i.value).stored}]"
  dref loc := ⟨loc.base, do return .mutableVar (← readName loc.name)⟩
  assign loc value := ⟨do return (← value.value).assignment loc.name⟩
  unit := ⟨pure ""⟩
  seq p q := ⟨do return lines [← p.code, ← q.code]⟩
  if_ p yes no := ⟨do
    let condition ← p.code
    let ys ← yes.code
    let ns ← no.code
    if ns.isEmpty then
      return s!"if ({condition}) \{\n{indent ys}\n}"
    else if ys.isEmpty then
      return s!"if (!({condition})) \{\n{indent ns}\n}"
    else
      return s!"if ({condition}) \{\n{indent ys}\n} else \{\n{indent ns}\n}"⟩
  letL x body := ⟨do
    let value ← x.value
    let name ← fresh "x"
    -- Narrow arithmetic results at the declaration. Other word values already fit
    -- and can become unsigned operands for later arithmetic.
    let (typeName, wide) := match x.base, value with
      | .int k, .arith .. => (scalarName (.int k), false)
      | .int k, _ =>
        if k.isSigned then (scalarName (.int k), false)
        else (if k == .u64 then "uintmax_t" else "unsigned long", true)
      | base, _ => (scalarName base, false)
    let b ← body ⟨x.base, do return .bound (← readName name) wide⟩ |>.code
    localDecl ("const " ++ typeName) name value.stored b⟩
  newRef initial body := ⟨do
    let value ← initial.value
    let name ← fresh (match initial.base with | .index => "idx" | _ => "acc")
    let b ← body ⟨initial.base, name⟩ |>.code
    localDecl (scalarName initial.base) name value.stored b⟩
  weaken x := ⟨x.base, x.value⟩
  weakenMut x := ⟨x.base, x.name⟩
  for_ lower upper body := ⟨do
    let lowerBound ← lower.value
    let upperBound ← upper.value
    -- Stable bounds can appear in the loop test. Bind zero as well to avoid
    -- warnings from a literal unsigned comparison against zero.
    let (decls, lo, hi) ← match upperBound with
      | .bound .. | .index (_ + 1) => pure ("", lowerBound.stored, upperBound.stored)
      | _ => do
        let lo ← fresh "lo"
        let hi ← fresh "hi"
        let bounds := lines [s!"const size_t {lo} = {lowerBound.stored};",
          s!"const size_t {hi} = {upperBound.stored};"]
        pure (bounds, lo, hi)
    let i ← fresh "i"
    let b ← body ⟨.index, pure (.bound i)⟩ |>.code
    return lines [decls, s!"for (size_t {i} = {lo}; {i} < {hi}; ++{i}) \{\n{indent b}\n}"]⟩
  while_ condition body := ⟨do
    let test ← condition.code
    let statements ← body.code
    return s!"while ({test}) \{\n{indent statements}\n}"⟩
  ret value := ⟨do return s!"return {(← value.value).stored};"⟩

/-- A translation unit can contain several generated functions sharing the same helpers. -/
private def definition (name body : String) : Code := do
  modify fun s => { s with helpers := s.helpers.insert name body }
  return name

private def requireFloat : StateM RenderState Unit := do
  let _ ← definition "float_format" <| "#include <float.h>\n#include <limits.h>\n" ++
    "_Static_assert(FLT_EVAL_METHOD == 0 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 && " ++
    "FLT_MIN_EXP == -125 && " ++
    "FLT_MAX_EXP == 128 && sizeof(float) * CHAR_BIT == 32 && DBL_MANT_DIG == 53 && " ++
    "DBL_MIN_EXP == -1021 && DBL_MAX_EXP == 1024 && sizeof(double) * CHAR_BIT == 64, " ++
    "\"lean-gen requires native-precision IEEE binary32 and binary64\");"

private def helper (name result params body : String) : Code :=
  definition name s!"static inline {result} {name}({params}) \{\n{indent body}\n}"

private def fromBits (typeName : String) (width : Nat) (bits : String) : Code := do
  let name := s!"lean_gen_{typeName}_from_bits"
  let _ ← definition "include_string" "#include <string.h>"
  let f ← helper name typeName s!"uint{width}_t bits"
    s!"{typeName} value;\nmemcpy(&value, &bits, sizeof value);\nreturn value;"
  return s!"{f}({bits})"

private def literal {σ α : Type} (k : Cde.Scalar α) (x : α) : Exp σ α :=
  match k with
  | .int i =>
    if i.isSigned then rawExp (.int i) do
      let v := i.toInt x
      if v == -(2 ^ (i.width - 1) : Int) then return s!"INT{i.width}_MIN"
      if v < 0 then return s!"(-INT{i.width}_C({v.natAbs}))"
      return s!"INT{i.width}_C({v.natAbs})"
    else ⟨.int i, pure (.uint i (i.toInt x).toNat)⟩
  | k@.f32 | k@.f64 => rawExp (.scalar k) do
    requireFloat
    fromBits (scalarName (.scalar k)) k.width s!"UINT{k.width}_C({k.toBits x})"

/-- A volatile store is a rounding boundary, including under multiply-add contraction. -/
private def rounded (t expr : String) : Code := do
  requireFloat
  let f ← helper s!"lean_gen_round_{t}" t (t ++ " x") s!"volatile {t} r = x;\nreturn r;"
  return s!"{f}({expr})"

private def arithmetic {σ α : Type} (k : Cde.Scalar α) (op : WordOp)
    (x y : Exp σ α) : Exp σ α :=
  match k with
  | .int i =>
    if i.isSigned then rawExp (.int i) do
      let bits := s!"(uintmax_t)({← x.code}) {op.symbol} (uintmax_t)({← y.code})"
      fromBits (scalarName (.int i)) i.width s!"(uint{i.width}_t)({bits})"
    else ⟨.int i, do return .arith i op (← x.value) (← y.value)⟩
  | k@.f32 | k@.f64 => rawExp (.scalar k) do
    rounded (scalarName (.scalar k)) s!"({← x.code}) {op.symbol} ({← y.code})"

private def quotient {σ α : Type} (k : Cde.Scalar α) (x y : Exp σ α) : Exp σ α :=
  rawExp (.scalar k) do
    let a ← x.code
    let b ← y.code
    let t := scalarName (.scalar k)
    match k.intType? with
    | none => rounded t s!"({a}) / ({b})"
    | some i =>
      let overflow := if i.isSigned then
        s!"if (a == INT{i.width}_MIN && b == -1) return INT{i.width}_MIN;\n" else ""
      let f ← helper s!"lean_gen_div_{t}" t s!"{t} a, {t} b"
        ("if (b == 0) return 0;\n" ++ overflow ++ "return a / b;")
      return s!"{f}({a}, {b})"

private def negate {σ α : Type} (k : Cde.Scalar α) (x : Exp σ α) : Exp σ α :=
  match k with
  | .int i => arithmetic (.int i) .sub (literal (.int i) (i.ofInt 0)) x
  | k@.f32 | k@.f64 => rawExp (.scalar k) do return s!"(-({← x.code}))"

private def floatToInt (i : Cde.IntType) (expr : String) : Code := do
  requireFloat
  let t := scalarName (.int i)
  let bits := i.width - (if i.isSigned then 1 else 0)
  let lower := if i.isSigned then
    s!"if (x != x) return 0;\nif (x <= -0x1p{bits}) return INT{i.width}_MIN;"
    else "if (!(x > 0)) return 0;"
  let upper := (if i.isSigned then "INT" else "UINT") ++ s!"{i.width}_MAX"
  let f ← helper s!"lean_gen_float_to_{t}" t "double x" <|
    lower ++ s!"\nif (x >= 0x1p{bits}) return {upper};\nreturn ({t})x;"
  return s!"{f}({expr})"

private def convert {σ α β : Type} (src : Cde.Scalar α) (dst : Cde.Scalar β)
    (x : Exp σ α) : Exp σ β := rawExp (.scalar dst) do
  let a ← x.code
  let t := scalarName (.scalar dst)
  if src.sameType dst then return a
  match src.intType?, dst.intType? with
  | some _, some i =>
    if i.isSigned then fromBits t i.width s!"(uint{i.width}_t)({a})"
    else return s!"(({t})({a}))"
  | none, some i => floatToInt i a
  | _, none => rounded t s!"({t})({a})"

instance : CdeEx backend where
  num k := {
    lit := literal k
    neg := negate k
    add := arithmetic k .add
    sub := arithmetic k .sub
    mul := arithmetic k .mul
    equal := fun x y => rawExp .bool do return s!"(({← x.code}) == ({← y.code}))"
    lt := fun x y => rawExp .bool do return s!"(({← x.code}) < ({← y.code}))" }
  quotient := quotient
  convert := convert

private def isFloat {α : Type} : Cde.TBase α → Bool
  | .f32 | .f64 => true
  | _ => false

private def renderFunction {α : Type} (result : Cde.TBase α) (name : String)
    (params : List ((β : Type) × ArrayView β)) (program : backend.Stm Unit α) : String :=
  let emit := do
    if isFloat result || params.any (fun p => isFloat p.2.base) then requireFloat
    program.code
  let (body, state) := emit |>.run {}
  let check := if state.largestIndex == 0 then "" else
    s!"_Static_assert(SIZE_MAX >= UINT64_C({state.largestIndex}), \"index literal exceeds SIZE_MAX\");"
  let names := params |>.flatMap fun ⟨_, v⟩ => [v.size, v.data]
  let contents := lines ([check] ++ (names |>.map state.discardUnused) ++ [body])
  let helpers := state.helpers.toList |>.mergeSort (fun a b => a.1 ≤ b.1)
  let guards := helpers |>.map fun (key, decl) =>
    s!"#ifndef LEAN_GEN_DEFINED_{key}\n#define LEAN_GEN_DEFINED_{key}\n{decl}\n#endif\n"
  let signature := params |>.map (fun ⟨_, v⟩ => s!"size_t {v.size}, const {scalarName v.base} *{v.data}")
    |> String.intercalate ", "
  String.join guards ++ s!"{scalarName result} {name}({signature}) \{\n" ++ indent contents ++ "\n}\n"

/-- Emit a scalar-returning kernel over one read-only word array. -/
def render (name : String) (program : backend.Stm Unit UInt32) : String :=
  renderFunction .word name [⟨_, input⟩] program

/-- The input array and the result have independently chosen scalar types. -/
def renderArray {α β : Type} (element : Cde.Scalar α) (result : Cde.Scalar β) (name : String)
    (program : backend.Arr α → backend.Stm Unit β) : String :=
  let view : ArrayView α := ⟨.scalar element, "input", "n"⟩
  renderFunction (.scalar result) name [⟨_, view⟩] (program view)

private def renderTwo {α β γ : Type} (l : Cde.TBase α) (r : Cde.TBase β)
    (result : Cde.TBase γ) (name : String)
    (program : backend.Arr α → backend.Arr β → backend.Stm Unit γ) : String :=
  let left : ArrayView α := ⟨l, "left", "nl"⟩
  let right : ArrayView β := ⟨r, "right", "nr"⟩
  renderFunction result name [⟨_, left⟩, ⟨_, right⟩] (program left right)

/-- Two array parameters with independent lengths and element types. -/
def renderArrays {α β γ : Type} (left : Cde.Scalar α) (right : Cde.Scalar β)
    (result : Cde.Scalar γ) (name : String)
    (program : backend.Arr α → backend.Arr β → backend.Stm Unit γ) : String :=
  renderTwo (.scalar left) (.scalar right) (.scalar result) name program

/-- The word-returning pair convention. An empty array may be passed as a null pointer. -/
def renderPair {α : Type} (base : Cde.TBase α) (name : String) (program : Cde.PairKernel α) : String :=
  renderTwo base base .word name (program backend)

def preamble : String := "#include <stdint.h>\n#include <stddef.h>\n\n"

end LeanGen.CCde
