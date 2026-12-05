import LeanGen.Cde
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

set_option autoImplicit false

namespace LeanGen.CCde

private structure RenderState where
  names : Std.HashMap String Nat := {}
  helpers : Std.HashMap String String := {}
  dimensions : Array String := #[]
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
  | flatArray (base : String) (offset : Option String)
  | bound (name : String) (wideUnsigned : Bool := false)
  | mutableVar (name : String)
  | address (place : String)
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
  | .flatArray base none => { text := base }
  | .flatArray base (some off) => { text := s!"({base} + ({off}))" }
  | .address place => ⟨"&" ++ place, 14, false⟩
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
structure Exp (σ : Type) (t : Cde.Ty) where
  private mk ::
  private base : Cde.TBase t
  private value : StateM RenderState CExpr

private def Exp.code {σ : Type} {t : Cde.Ty} (x : Exp σ t) : Code := do
  return (← x.value).exact

private def rawExp {σ : Type} {t : Cde.Ty} (base : Cde.TBase t) (src : Code) : Exp σ t :=
  ⟨base, do return .raw (← src)⟩

/-- A C statement with its object scope and result type. -/
structure Stm (σ : Type) (t : Cde.Ty) where
  private mk ::
  private code : Code

/-- A C array parameter and its length, indexed by element type. -/
private structure ArrayParam (t : Cde.Ty) where
  base : Cde.TBase t
  data : String
  size : String

/-- Render the declarator recursively. A qualifier on a pointer binding belongs after its star. -/
def declaration {t : Cde.Ty} (base : Cde.TBase t) (name : String) (constant := false) (dims : Array String := #[]) : String :=
  let atom (spelling : String) :=
    (if constant then "const " else "") ++ spelling ++ (if name.isEmpty then "" else " " ++ name)
  match base with
  | .int k => atom ((if k.isSigned then "int" else "uint") ++ s!"{k.width}_t")
  | .scalar .f32 => atom "float"
  | .scalar .f64 => atom "double"
  | .index | .fin _ => atom "size_t"
  | .bool => atom "_Bool"
  | @Cde.TBase.array _ n elem =>
    let bound := match n with
      | .fixed k => toString k
      | .param k => dims[k]?.getD s!"lean_gen_unbound_dimension_{k}"
    declaration elem s!"{name}[{bound}]" constant dims
  | .ptr elem =>
    let ptr := (if constant then "*const " else "*") ++ name
    let ptr := match elem with | @Cde.TBase.array _ _ _ => "(" ++ ptr ++ ")" | _ => ptr
    declaration elem ptr false dims

def scalarName {t : Cde.Ty} (base : Cde.TBase t) : String := declaration base ""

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
  return lines [s!"{decl} = {value};", unused, body]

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

private def floatLiteral {σ : Type} (k : Cde.Scalar) (x : k.denote) : Exp σ (.scalar k) :=
  rawExp (.scalar k) do
    requireFloat
    fromBits (scalarName (.scalar k)) k.width s!"UINT{k.width}_C({k.toBits x})"

private def literal {σ : Type} (k : Cde.Scalar) (x : k.denote) : Exp σ (.scalar k) :=
  match k with
  | .int i =>
    if i.isSigned then rawExp (.int i) do
      let v := i.toInt x
      if v == -(2 ^ (i.width - 1) : Int) then return s!"INT{i.width}_MIN"
      if v < 0 then return s!"(-INT{i.width}_C({v.natAbs}))"
      return s!"INT{i.width}_C({v.natAbs})"
    else ⟨.int i, pure (.uint i (i.toInt x).toNat)⟩
  | .f32 | .f64 => floatLiteral _ x

/-- A volatile store is a rounding boundary, including under multiply-add contraction. -/
private def rounded (t expr : String) : Code := do
  requireFloat
  let f ← helper s!"lean_gen_round_{t}" t (t ++ " x") s!"volatile {t} r = x;\nreturn r;"
  return s!"{f}({expr})"

private def arithmetic {σ : Type} (k : Cde.Scalar) (op : WordOp)
    (x y : Exp σ (.scalar k)) : Exp σ (.scalar k) :=
  match k with
  | .int i =>
    if i.isSigned then rawExp (.int i) do
      let bits := s!"(uintmax_t)({← x.code}) {op.symbol} (uintmax_t)({← y.code})"
      fromBits (scalarName (.int i)) i.width s!"(uint{i.width}_t)({bits})"
    else ⟨.int i, do return .arith i op (← x.value) (← y.value)⟩
  | .f32 | .f64 => rawExp (.scalar _) do
    rounded (scalarName x.base) s!"({← x.code}) {op.symbol} ({← y.code})"

private def quotient {σ : Type} (k : Cde.Scalar) (x y : Exp σ (.scalar k)) : Exp σ (.scalar k) :=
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

private def negate {σ : Type} (k : Cde.Scalar) (x : Exp σ (.scalar k)) : Exp σ (.scalar k) :=
  match k with
  | .int i => arithmetic (.int i) .sub (literal (.int i) (i.ofInt 0)) x
  | .f32 | .f64 => rawExp (.scalar _) do return s!"(-({← x.code}))"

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

private def convert {σ : Type} (src dst : Cde.Scalar)
    (x : Exp σ (.scalar src)) : Exp σ (.scalar dst) := rawExp (.scalar dst) do
  let a ← x.code
  let t := scalarName (.scalar dst)
  if src == dst then return a
  match src.intType?, dst.intType? with
  | some _, some i =>
    if i.isSigned then fromBits t i.width s!"(uint{i.width}_t)({a})"
    else return s!"(({t})({a}))"
  | none, some i => floatToInt i a
  | _, none => rounded t s!"({t})({a})"

private def checkBound (index extent : String) : Code := do
  let _ ← definition "include_stdlib" "#include <stdlib.h>"
  let f ← helper "lean_gen_bound" "size_t" "size_t i, size_t n"
    "if (i >= n) abort();\nreturn i;"
  return s!"{f}({index}, {extent})"

private def boundedSize {σ : Type} (op test result : String)
    (x y limit : Exp σ .index) (overflow : Cde.SizeOverflow) : Exp σ .index := rawExp .index do
  let (suffix, onOverflow) ← match overflow with
    | .reject => do
      let _ ← definition "include_stdlib" "#include <stdlib.h>"
      pure ("", "abort();")
    | .clamp => pure ("_clamp", "return limit;")
  let f ← helper s!"lean_gen_size_{op}{suffix}" "size_t" "size_t a, size_t b, size_t limit"
    s!"if ({test}) {onOverflow}\nreturn {result};"
  return s!"{f}({← x.code}, {← y.code}, {← limit.code})"

private def sizeComparison {σ : Type} (name op : String) (x y : Exp σ .index) : Exp σ .bool :=
  rawExp .bool do
    let a ← x.code
    let b ← y.code
    -- Keep both evaluations when a self-comparison contains a bounds check. A helper
    -- also keeps a repeated local, such as the two ends of an empty span, valid under -Werror.
    if a == b then
      let f ← helper s!"lean_gen_size_{name}" "_Bool" "size_t a, size_t b" s!"return a {op} b;"
      return s!"{f}({a}, {b})"
    return s!"{a} {op} {b}"

private def emitSizes {σ : Type} : Cde.SizeOps (Exp σ) where
  add := boundedSize "add" "a > limit || b > limit - a" "a + b"
  distance start stop := rawExp .index do
    let _ ← definition "include_stdlib" "#include <stdlib.h>"
    let f ← helper "lean_gen_size_distance" "size_t" "size_t start, size_t stop"
      "if (start > stop) abort();\nreturn stop - start;"
    return s!"{f}({← start.code}, {← stop.code})"
  mul := boundedSize "mul" "b && a > limit / b" "a * b"
  div x y := rawExp .index do
    let f ← helper "lean_gen_size_div" "size_t" "size_t a, size_t b" "return b ? a / b : 0;"
    return s!"{f}({← x.code}, {← y.code})"
  mod x y := rawExp .index do
    let f ← helper "lean_gen_size_mod" "size_t" "size_t a, size_t b" "return b ? a % b : a;"
    return s!"{f}({← x.code}, {← y.code})"
  lt := sizeComparison "lt" "<"
  equal := sizeComparison "eq" "=="
  ofByte x := rawExp .index do return s!"((size_t)({← x.code}))"

private def CExpr.pointee : CExpr → String
  | .address place => place
  | e => "*" ++ e.operand.atPrecedence 14

private def pointeeType {t : Cde.Ty} {r : Cde.Region} : Cde.TBase (.ptr t r) → Cde.TBase t
  | .ptr elem => elem

private def arrayElement {t : Cde.Ty} {n} : Cde.TBase (.array n t) → Cde.TBase t
  | .array elem => elem

private def initializerCode {σ : Type} {t : Cde.Ty} : Cde.Initializer (Exp σ) t → Code
  | @Cde.Initializer.value _ _ _ x => do return (← x.value).stored
  | .array elements => do
    let items ← Vector.ofFnM fun i => initializerCode (elements i)
    return "{" ++ (items.toList |> String.intercalate ", ") ++ "}"

private def dimValue : Cde.Dim → StateM RenderState CExpr
  | .fixed n => do
    modify fun s => { s with largestIndex := max n s.largestIndex }
    return .index n
  | .param k => do
    if let some name := (← get).dimensions[k]? then return .bound (← readName name)
    let _ ← definition s!"unbound_dimension_{k}" s!"#error unbound procedure dimension {k}"
    return .index 0

/-- The stride of a flat row-major buffer is the product of its remaining dimensions. -/
private def arrayStride {t : Cde.Ty} : Cde.TBase t → Code
  | @Cde.TBase.array _ n elem => do
    let size := (← dimValue n).stored
    let inner ← arrayStride elem
    return if inner == "1" then size else s!"{size} * {inner}"
  | _ => pure "1"

private def isArray {t : Cde.Ty} : Cde.TBase t → Bool
  | .array _ => true
  | _ => false

private def subscript {σ : Type} {n} {t : Cde.Ty}
    (xs : Exp σ (.array n t)) (i : Exp σ (.fin n)) : Exp σ t :=
  let elem := arrayElement xs.base
  ⟨elem, do
    let base ← xs.value
    let idx := (← i.value).stored
    match base with
    | .flatArray name offset =>
      let addOffset (term : String) := offset.elim term (fun off => s!"{off} + {term}")
      if isArray elem then
        return .flatArray name (some (addOffset s!"{idx} * {← arrayStride elem}"))
      return .raw s!"{name}[{addOffset idx}]"
    | _ => return .raw s!"{base.stored}[{idx}]"⟩

/-- Direct C interpretation with modular word arithmetic and once-only loop bounds. -/
abbrev backend : Cde where
  Exp := Exp
  Stm := Stm
  num k {_} := {
    lit := literal k
    neg := negate k
    add := arithmetic k .add
    sub := arithmetic k .sub
    mul := arithmetic k .mul
    div := quotient k
    equal := fun x y => rawExp .bool do return s!"{← x.code} == {← y.code}"
    lt := fun x y => rawExp .bool do return s!"{← x.code} < {← y.code}"
    gt := fun x y => rawExp .bool do return s!"{← x.code} > {← y.code}" }
  sizeOps {_} := emitSizes
  convert := convert
  modConst x n _ := rawExp .word do return s!"({← x.code} % {n.toNat})"
  logAnd x y := rawExp .word do return s!"({← x.code} & {← y.code})"
  and x y := rawExp .bool do return s!"({← x.code} && {← y.code})"
  or x y := rawExp .bool do return s!"({← x.code} || {← y.code})"
  cond p yes no := rawExp yes.base do
    return s!"(({← p.code}) ? ({← yes.code}) : ({← no.code}))"
  check p x := rawExp x.base do
    let _ ← definition "include_stdlib" "#include <stdlib.h>"
    let f ← helper "lean_gen_check" "void" "_Bool ok" "if (!ok) abort();"
    return s!"({f}({← p.code}), ({← x.code}))"
  dim n := ⟨.index, dimValue n⟩
  fin { _ n } i := ⟨.fin (.fixed n), dimValue (.fixed i.val)⟩
  checkFin n i := rawExp (.fin n) do checkBound (← i.value).stored (← dimValue n).stored
  forFin n body := ⟨do
    let hi ← dimValue n
    let i ← fresh "i"
    let b ← (body ⟨.fin n, pure (.bound i)⟩).code
    let (decl, limit) ← match hi with
      | .index 0 => do
        let bound ← fresh "hi"
        pure (s!"const size_t {bound} = 0;", bound)
      | _ => pure ("", hi.stored)
    return lines [decl, s!"for (size_t {i} = 0; {i} < {limit}; ++{i}) \{\n{indent b}\n}"]⟩
  arrayGet' := subscript
  borrow p := ⟨.ptr (pointeeType p.base), p.value⟩
  load p := ⟨pointeeType p.base, do
    let e ← p.value
    match e with
    | .address place => return .mutableVar place
    | _ => return .raw (if isArray (pointeeType p.base) then s!"({e.pointee})" else e.pointee)⟩
  store p x := ⟨do
    let before := (← get).reads
    let target ← p.value
    -- A direct assignment alone does not count as a read of the local in C.
    if let .address name := target then
      unless before.contains name do modify fun s => { s with reads := s.reads.erase name }
    return (← x.value).assignment target.pointee⟩
  elementAddr p i := ⟨.ptr (arrayElement (pointeeType p.base)), do
    let e ← p.value
    let array := match e with | .address place => place | _ => "(" ++ e.pointee ++ ")"
    return .address s!"{array}[{(← i.value).stored}]"⟩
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
    let dims := (← get).dimensions
    -- Narrow arithmetic results at the declaration. Other word values already fit
    -- and can become unsigned operands for later arithmetic.
    let (decl, wide) : String × Bool := match x.base, value with
      | .int k, .arith .. => (declaration (.int k) name true, false)
      | .int k, _ =>
        if k.isSigned then (declaration (.int k) name true, false)
        else ("const " ++ (if k == .u64 then "uintmax_t" else "unsigned long") ++ " " ++ name, true)
      | base, _ => (declaration base name true dims, false)
    let b ← body ⟨x.base, do return .bound (← readName name) wide⟩ |>.code
    localDecl decl name value.stored b⟩
  newRef initial body := ⟨do
    let value ← initial.value
    let name ← fresh (match initial.base with | .index => "idx" | _ => "acc")
    let b ← body ⟨.ptr initial.base, do return .address (← readName name)⟩ |>.code
    let decl := declaration initial.base name (dims := (← get).dimensions)
    localDecl decl name value.stored b⟩
  newArray {_ _ _ n} _ _ _ _ base initial body := ⟨do
    let name ← fresh "array"
    let values ← initializerCode initial
    let b ← (body ⟨.ptr (.array base), do return .address (← readName name)⟩).code
    let decl := declaration (.array (n := .fixed n) base) name (dims := (← get).dimensions)
    localDecl decl name values b⟩
  weaken x := ⟨x.base, x.value⟩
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

/-- The array expression for a parameter whose length occupies this ABI slot. -/
abbrev ArrayArg (slot : Nat) (t : Cde.Ty) := backend.Exp Unit (.array (.param slot) t)

private def ArrayParam.input {t : Cde.Ty} (p : ArrayParam t) (slot : Nat) : ArrayArg slot t :=
  ⟨.array p.base, do return .bound (← readName p.data)⟩

private def wordParam : ArrayParam .u32 := ⟨.word, "input", "n"⟩

def input : ArrayArg 0 .u32 := wordParam.input 0

private def isFloat {t : Cde.Ty} : Cde.TBase t → Bool
  | .scalar .f32 | .scalar .f64 => true
  | _ => false

private def renderFunction {t : Cde.Ty} (result : Cde.TBase t) (name : String)
    (params : List ((u : Cde.Ty) × ArrayParam u)) (program : backend.Stm Unit t)
    (indices : List String := []) : String :=
  let emit := do
    if isFloat result || params.any (fun p => isFloat p.2.base) then requireFloat
    program.code
  let dimensions := ((params.map fun p => p.2.size) ++ indices).toArray
  let (body, state) := emit |>.run { dimensions }
  let check := if state.largestIndex == 0 then "" else
    s!"_Static_assert(SIZE_MAX >= UINT64_C({state.largestIndex}), \"index literal exceeds SIZE_MAX\");"
  let names := (params |>.flatMap fun ⟨_, v⟩ => [v.size, v.data]) ++ indices
  let contents := lines ([check] ++ (names |>.map state.discardUnused) ++ [body])
  let helpers := state.helpers.toList |>.mergeSort (fun a b => a.1 ≤ b.1)
  let guards := helpers |>.map fun (key, decl) =>
    s!"#ifndef LEAN_GEN_DEFINED_{key}\n#define LEAN_GEN_DEFINED_{key}\n{decl}\n#endif\n"
  let arrays := params |>.map fun ⟨_, v⟩ =>
    let ptr := match v.base with | @Cde.TBase.array _ _ _ => "(*" ++ v.data ++ ")" | _ => "*" ++ v.data
    s!"size_t {v.size}, {declaration v.base ptr true dimensions}"
  let signature := (arrays ++ (indices |>.map ("size_t " ++ ·))) |> String.intercalate ", "
  String.join guards ++ s!"{scalarName result} {name}({signature}) \{\n" ++ indent contents ++ "\n}\n"

/-- Emit a scalar-returning kernel over one read-only word array. -/
def render (name : String) (program : backend.Stm Unit .u32) : String :=
  renderFunction .word name [⟨_, wordParam⟩] program

/-- The input array and the result have independently chosen scalar types. -/
def renderArray (element result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar element) → backend.Stm Unit (.scalar result)) : String :=
  let view : ArrayParam (.scalar element) := ⟨.scalar element, "input", "n"⟩
  renderFunction (.scalar result) name [⟨_, view⟩] (program (view.input 0))

private def indexNames (count : Nat) := Vector.ofFn fun i : Fin count => s!"arg{i.val}"

private def indexArgs {count : Nat} (names : Vector String count) : Vector (Exp Unit .index) count :=
  names.map fun arg => ⟨.index, do return .bound (← readName arg)⟩

/-- A read-only array followed by a fixed number of independent runtime size_t parameters. -/
def renderIndexedArray (element result : Cde.Scalar) {count : Nat} (name : String)
    (program : ArrayArg 0 (.scalar element) → Vector (backend.Exp Unit .index) count →
      backend.Stm Unit (.scalar result)) : String :=
  let view : ArrayParam (.scalar element) := ⟨.scalar element, "input", "n"⟩
  let names := indexNames count
  renderFunction (.scalar result) name [⟨_, view⟩] (program (view.input 0) (indexArgs names)) names.toList

/-- Row and column extents supplied by specialization or by the C caller. -/
inductive MatrixShape where
  | fixed (rows cols : Nat)
  | dynamic

def MatrixShape.rows : MatrixShape → Cde.Dim
  | .fixed r _ => .fixed r
  | .dynamic => .param 1

def MatrixShape.cols : MatrixShape → Cde.Dim
  | .fixed _ c => .fixed c
  | .dynamic => .param 2

def MatrixShape.indexCount : MatrixShape → Nat
  | .fixed .. => 2
  | .dynamic => 4

abbrev MatrixKernel (C : Cde) (shape : MatrixShape) (element result : Cde.Scalar) :=
  C.Exp Unit (.array shape.rows (.array shape.cols (.scalar element))) →
    C.Exp Unit (.fin shape.rows) → C.Exp Unit (.fin shape.cols) → C.Stm Unit (.scalar result)

/-- Establish the matrix and coordinate bounds once when crossing the flat-buffer ABI. -/
def renderMatrix (element result : Cde.Scalar) (shape : MatrixShape) (name : String)
    (kernel : MatrixKernel backend shape element result) : String :=
  let data : ArrayParam (.scalar element) := ⟨.scalar element, "input", "n"⟩
  let (rowArg, colArg, args) := match shape with
    | .fixed .. => ("row_index", "col_index", ["row_index", "col_index"])
    | .dynamic => ("row_index", "col_index", ["rows", "cols", "row_index", "col_index"])
  renderFunction (.scalar result) name [⟨_, data⟩] ⟨do
    let _ ← definition "include_stdlib" "#include <stdlib.h>"
    let check ← helper "lean_gen_matrix_bounds" "void" "size_t n, size_t rows, size_t cols"
      "if (rows && cols > n / rows) abort();"
    let rows := (← dimValue shape.rows).stored
    let cols := (← dimValue shape.cols).stored
    let capacity ← readName data.size
    let row ← fresh "row"
    let col ← fresh "col"
    let checkRow ← checkBound (← readName rowArg) rows
    let checkCol ← checkBound (← readName colArg) cols
    let body ← (kernel ⟨.array (.array data.base), do return .flatArray (← readName data.data) none⟩
      ⟨.fin shape.rows, do return .bound (← readName row)⟩
      ⟨.fin shape.cols, do return .bound (← readName col)⟩).code
    let boundCol ← localDecl s!"const size_t {col}" col checkCol body
    let boundRow ← localDecl s!"const size_t {row}" row checkRow boundCol
    return lines [s!"{check}({capacity}, {rows}, {cols});", boundRow]⟩ args

private def renderTwo {α β γ : Cde.Ty} (l : Cde.TBase α) (r : Cde.TBase β)
    (result : Cde.TBase γ) (name : String)
    (program : ArrayArg 0 α → ArrayArg 1 β → backend.Stm Unit γ) (indices : List String := []) : String :=
  let left : ArrayParam α := ⟨l, "left", "nl"⟩
  let right : ArrayParam β := ⟨r, "right", "nr"⟩
  renderFunction result name [⟨_, left⟩, ⟨_, right⟩] (program (left.input 0) (right.input 1)) indices

/-- Two array parameters with independent lengths and element types. -/
def renderArrays (left right result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar left) → ArrayArg 1 (.scalar right) →
      backend.Stm Unit (.scalar result)) : String :=
  renderTwo (.scalar left) (.scalar right) (.scalar result) name program

/-- Two input buffers and independent runtime index parameters. -/
def renderIndexedArrays {α β : Cde.Ty} (left : Cde.TBase α) (right : Cde.TBase β)
    (result : Cde.Scalar) {count : Nat} (name : String)
    (program : ArrayArg 0 α → ArrayArg 1 β →
      Vector (backend.Exp Unit .index) count → backend.Stm Unit (.scalar result)) : String :=
  let names := indexNames count
  renderTwo left right (.scalar result) name
    (fun l r => program l r (indexArgs names)) names.toList

/-- The word-returning pair convention. An empty array may be passed as a null pointer. -/
def renderPair {α : Cde.Ty} (base : Cde.TBase α) (name : String) (program : Cde.PairKernel α) : String :=
  renderTwo base base .word name (program backend)

def preamble : String := "#include <stdint.h>\n#include <stddef.h>\n\n"

end LeanGen.CCde
