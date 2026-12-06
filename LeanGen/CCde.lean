import LeanGen.CdeTop.Link
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

set_option autoImplicit false

namespace LeanGen.CCde

private structure EmittedFunction (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  name : String
  source : String

private structure RenderState where
  names : Std.HashMap String Nat := {}
  occupied : Std.HashSet String := {}
  formals : Std.HashMap String String := {}
  helpers : Std.HashMap String String := {}
  dimensions : Array String := #[]
  largestIndex : Nat := 0
  reads : Std.HashSet String := {}
  statements : Array String := #[]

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
  | flatArray (base : String) (slice : Option (String × String))
  | bound (name : String) (wideUnsigned : Bool := false)
  | mutableVar (name : String)
  | address (place : String)
  | uint (n : Nat)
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

/-- In a chain of unsigned operations the low bits suffice. A uintmax_t operand keeps
the operation unsigned even when unsigned long is narrower than a decimal literal. -/
private def CExpr.operand : CExpr → Operand
  | .raw text | .mutableVar text => { text }
  | .flatArray base none => { text := base }
  | .flatArray base (some (offset, stride)) =>
    -- Forward an empty row without doing arithmetic on a possibly null buffer.
    -- Its outer index expression must still run, including any bounds check.
    { text := s!"(({stride}) ? {base} + ({offset}) : ((void)({offset}), {base}))" }
  | .address place => ⟨"&" ++ place, 14, false⟩
  | .bound name wide => { text := name, wideUnsigned := wide }
  | .uint n => { text := s!"UINTMAX_C({n})", wideUnsigned := true }
  | .index n => { text := s!"((size_t)UINT64_C({n}))" }
  | .arith _ op left right =>
    let a := left.operand
    let b := right.operand
    let a := if b.wideUnsigned then a else a.asUnsigned
    let p := op.precedence
    ⟨s!"{a.atPrecedence p} {op.symbol} {b.atPrecedence (p + 1)}", p, true⟩

/-- Narrow a completed unsigned operation at a typed destination. The operands inside
the operation still use unsigned arithmetic wide enough to avoid signed promotion. -/
private def CExpr.stored : CExpr → String
  | .uint n => if n < 2 ^ 63 then toString n else s!"UINT64_C({n})"
  | .index n => if n < 2 ^ 63 then toString n else s!"UINT64_C({n})"
  | e@(.arith k ..) => s!"(uint{k.width}_t)({e.operand.text})"
  | e => e.operand.text

/-- Comparisons and remainders observe the word value, including any earlier wraparound. -/
private def CExpr.exact : CExpr → String
  | e@(.index _) => e.operand.text
  | e => e.stored

private def CExpr.assignment (e : CExpr) (name : String) : String := Id.run do
  if let .arith _ op (.mutableVar target) rhs := e then
    if target == name then
      return s!"{name} {op.symbol}= {rhs.operand.asUnsigned.text};"
  return s!"{name} = {e.stored};"

/-- A C expression with its object scope and result type. -/
private structure EmittedExp (σ : Type) (t : Cde.Ty) where
  [isBase : Cde.IsBase t]
  value : StateM RenderState CExpr

private def EmittedExp.code {σ : Type} {t : Cde.Ty} (x : EmittedExp σ t) : Code := do
  return (← x.value).exact

private def rawExp {σ : Type} {t : Cde.Ty} [Cde.IsBase t] (src : Code) : EmittedExp σ t :=
  ⟨do return .raw (← src)⟩

/-- A C statement with its object scope and result type. -/
private structure EmittedStm (σ : Type) (t : Cde.Ty) where
  render : Code

/-- The element type and C names of an array parameter and its length. -/
private structure ArrayParam where
  element : Cde.Ty
  [isBase : Cde.IsBase element]
  data : String
  size : String
  flat : Bool := false

private def isArray : Cde.Ty → Bool
  | .array .. => true
  | _ => false

/-- Render the declarator recursively. A qualifier on a pointer binding belongs after its star. -/
def declaration (t : Cde.Ty) [h : Cde.IsBase t] (name : String)
    (constant := false) (dims : Array String := #[]) : String :=
  let atom (spelling : String) :=
    (if constant then "const " else "") ++ spelling ++ (if name.isEmpty then "" else " " ++ name)
  match t, h with
  | .scalar (.int k), _ => atom ((if k.isSigned then "int" else "uint") ++ s!"{k.width}_t")
  | .scalar .f32, _ => atom "float"
  | .scalar .f64, _ => atom "double"
  | .index, _ | .fin _, _ => atom "size_t"
  | .bool, _ => atom "_Bool"
  | .unit, h => nomatch h
  | .array n elem, h =>
    haveI := h.element
    let bound := match n with
      | .fixed k => toString (max 1 k)
      | .param k =>
        let size := dims[k]?.getD s!"lean_gen_unbound_dimension_{k}"
        -- C requires positive VLA bounds even for pointers. Logical bounds
        -- are still the original dimension at every object-language access.
        s!"({size} ? {size} : 1)"
    declaration elem s!"{name}[{bound}]" constant dims
  | .ptr elem _, h =>
    haveI := h.pointee
    let ptr := (if constant then "*const " else "*") ++ name
    let ptr := if isArray elem then "(" ++ ptr ++ ")" else ptr
    declaration elem ptr false dims
termination_by structural t

def scalarName (t : Cde.Ty) [Cde.IsBase t] : String := declaration t ""

private def fresh (stem : String) : Code := do
  let state ← get
  let mut n := state.names[stem]?.getD 0
  repeat
    let name := if n == 0 then stem else s!"{stem}{n}"
    n := n + 1
    unless state.occupied.contains name do
      set { state with names := state.names.insert stem n, occupied := state.occupied.insert name }
      return name

private def readName (name : String) : Code := do
  modify fun s => { s with reads := s.reads.insert name }
  return name

private def RenderState.formal (state : RenderState) (key : String) : String :=
  state.formals[key]?.getD key

private def readFormal (key : String) : Code := do readName ((← get).formal key)

private def RenderState.discardUnused (state : RenderState) (name : String) : String :=
  if state.reads.contains name then "" else s!"(void){name};"

private def lines (parts : List String) : String :=
  parts |>.filter (!·.isEmpty) |> String.intercalate "\n"

private def indent (s : String) : String :=
  s
    |>.splitOn "\n"
    |>.map ("  " ++ ·)
    |> String.intercalate "\n"

/-- Evaluate an expression's statements at its use site, in emission order. -/
private def emitStatement (stmt : String) : StateM RenderState Unit :=
  modify fun s => { s with statements := s.statements.push stmt }

/-- Isolate a statement block while retaining its fresh names, reads and helper definitions. -/
private def block {α : Type} (action : StateM RenderState α) : StateM RenderState (String × α) := do
  let outer ← modifyGet fun s => (s.statements, { s with statements := #[] })
  let result ← action
  let stmts ← modifyGet fun s => (s.statements, { s with statements := outer })
  return (String.intercalate "\n" stmts.toList, result)

private def EmittedStm.code {σ : Type} {t : Cde.Ty} (stmt : EmittedStm σ t) : Code := do
  let (before, body) ← block stmt.render
  return lines [before, body]

/-- Finish a potentially faulting or divergent operation before rendering the next operand. -/
private def bindValue (t : Cde.Ty) [Cde.IsBase t] (value : String) : StateM RenderState CExpr := do
  let name ← fresh "value"
  let decl := declaration t name true (← get).dimensions
  emitStatement s!"{decl} = {value};"
  return .bound name

private def conditional {σ : Type} {t : Cde.Ty} (p : EmittedExp σ .bool)
    (yes no : EmittedExp σ t) (inlineCode : String → String → String → String) : EmittedExp σ t :=
  haveI := yes.isBase
  ⟨do
    let test ← p.code
    let (ys, y) ← block yes.code
    let (ns, n) ← block no.code
    if ys.isEmpty && ns.isEmpty then return .raw (inlineCode test y n)
    let name ← fresh "choice"
    emitStatement (declaration t name (dims := (← get).dimensions) ++ ";")
    let thenBody := lines [ys, s!"{name} = {y};"]
    let elseBody := lines [ns, s!"{name} = {n};"]
    emitStatement s!"if ({test}) \{\n{indent thenBody}\n} else \{\n{indent elseBody}\n}"
    return .bound name⟩

/-- In C11 a dynamic loop test permits assuming that the loop terminates, even
when its body calls a divergent procedure. Check the bound inside a constant loop. -/
private def countedLoop (i lower upper body : String) : String :=
  let iteration := lines [s!"if ({i} >= {upper}) break;", body]
  s!"for (size_t {i} = {lower}; ; ++{i}) \{\n{indent iteration}\n}"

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

private def floatLiteral {σ : Type} (k : Cde.Scalar) (x : k.denote) : EmittedExp σ (.scalar k) :=
  rawExp do
    requireFloat
    fromBits (scalarName (.scalar k)) k.width s!"UINT{k.width}_C({k.toBits x})"

private def literal {σ : Type} (k : Cde.Scalar) (x : k.denote) : EmittedExp σ (.scalar k) :=
  match k with
  | .int i =>
    if i.isSigned then rawExp do
      let v := i.toInt x
      if v == -(2 ^ (i.width - 1) : Int) then return s!"INT{i.width}_MIN"
      if v < 0 then return s!"(-INT{i.width}_C({v.natAbs}))"
      return s!"INT{i.width}_C({v.natAbs})"
    else ⟨pure (.uint (i.toInt x).toNat)⟩
  | .f32 | .f64 => floatLiteral _ x

/-- A volatile store is a rounding boundary, including under multiply-add contraction. -/
private def rounded (t expr : String) : Code := do
  requireFloat
  let f ← helper s!"lean_gen_round_{t}" t (t ++ " x") s!"volatile {t} r = x;\nreturn r;"
  return s!"{f}({expr})"

private def arithmetic {σ : Type} (k : Cde.Scalar) (op : WordOp)
    (x y : EmittedExp σ (.scalar k)) : EmittedExp σ (.scalar k) :=
  match k with
  | .int i =>
    if i.isSigned then rawExp do
      let bits := s!"(uintmax_t)({← x.code}) {op.symbol} (uintmax_t)({← y.code})"
      fromBits (scalarName (.scalar (.int i))) i.width s!"(uint{i.width}_t)({bits})"
    else ⟨do return .arith i op (← x.value) (← y.value)⟩
  | .f32 | .f64 => rawExp do
    rounded (scalarName (.scalar k)) s!"({← x.code}) {op.symbol} ({← y.code})"

private def quotient {σ : Type} (k : Cde.Scalar) (x y : EmittedExp σ (.scalar k)) : EmittedExp σ (.scalar k) :=
  rawExp do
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

private def negate {σ : Type} (k : Cde.Scalar) (x : EmittedExp σ (.scalar k)) : EmittedExp σ (.scalar k) :=
  match k with
  | .int i => arithmetic (.int i) .sub (literal (.int i) (i.ofInt 0)) x
  | .f32 | .f64 => rawExp do return s!"(-({← x.code}))"

private def floatToInt (i : Cde.IntType) (expr : String) : Code := do
  requireFloat
  let t := scalarName (.scalar (.int i))
  let bits := i.width - (if i.isSigned then 1 else 0)
  let lower := if i.isSigned then
    s!"if (x != x) return 0;\nif (x <= -0x1p{bits}) return INT{i.width}_MIN;"
    else "if (!(x > 0)) return 0;"
  let upper := (if i.isSigned then "INT" else "UINT") ++ s!"{i.width}_MAX"
  let f ← helper s!"lean_gen_float_to_{t}" t "double x" <|
    lower ++ s!"\nif (x >= 0x1p{bits}) return {upper};\nreturn ({t})x;"
  return s!"{f}({expr})"

private def convert {σ : Type} (src dst : Cde.Scalar)
    (x : EmittedExp σ (.scalar src)) : EmittedExp σ (.scalar dst) := rawExp do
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
    (x y limit : EmittedExp σ .index) (overflow : Cde.SizeOverflow) : EmittedExp σ .index := ⟨do
  let (suffix, onOverflow) ← match overflow with
    | .reject => do
      let _ ← definition "include_stdlib" "#include <stdlib.h>"
      pure ("", "abort();")
    | .clamp => pure ("_clamp", "return limit;")
  let f ← helper s!"lean_gen_size_{op}{suffix}" "size_t" "size_t a, size_t b, size_t limit"
    s!"if ({test}) {onOverflow}\nreturn {result};"
  let call := s!"{f}({← x.code}, {← y.code}, {← limit.code})"
  match overflow with
  | .reject => bindValue .index call
  | .clamp => return .raw call⟩

private def comparison {σ : Type} {t : Cde.Ty} [Cde.IsBase t]
    (name op : String) (x y : EmittedExp σ t) : EmittedExp σ .bool :=
  rawExp do
    let a ← x.code
    let b ← y.code
    -- Keep comparisons composable under strict C diagnostics. Logical connectives
    -- short-circuit the calls, including any checks in their arguments.
    let ty := scalarName t
    let f ← helper s!"lean_gen_{name}_{ty}" "_Bool" s!"{ty} a, {ty} b" s!"return a {op} b;"
    return s!"{f}({a}, {b})"

private def emitSizes {σ : Type} : Cde.SizeOps (EmittedExp σ) where
  add := boundedSize "add" "a > limit || b > limit - a" "a + b"
  distance start stop := ⟨do
    let _ ← definition "include_stdlib" "#include <stdlib.h>"
    let f ← helper "lean_gen_size_distance" "size_t" "size_t start, size_t stop"
      "if (start > stop) abort();\nreturn stop - start;"
    bindValue .index s!"{f}({← start.code}, {← stop.code})"⟩
  mul := boundedSize "mul" "b && a > limit / b" "a * b"
  div x y := rawExp do
    let f ← helper "lean_gen_size_div" "size_t" "size_t a, size_t b" "return b ? a / b : 0;"
    return s!"{f}({← x.code}, {← y.code})"
  mod x y := rawExp do
    let f ← helper "lean_gen_size_mod" "size_t" "size_t a, size_t b" "return b ? a % b : a;"
    return s!"{f}({← x.code}, {← y.code})"
  lt := comparison "lt" "<"
  equal := comparison "eq" "=="
  ofByte x := rawExp do return s!"((size_t)({← x.code}))"
  toUInt64 x := rawExp do return s!"((uint64_t)({← x.code}))"

private def CExpr.pointee : CExpr → String
  | .address place => place
  | e => "*" ++ e.operand.atPrecedence 14

private def initializerCode {σ : Type} {t : Cde.Ty} : Cde.Initializer (EmittedExp σ) t → Code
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
private def arrayStride : Cde.Ty → Code
  | .array n elem => do
    let size := (← dimValue n).exact
    let inner ← arrayStride elem
    return if inner == "1" then size else s!"{size} * {inner}"
  | _ => pure "1"

private def rowDimensions : Cde.Ty → List Cde.Dim
  | .array n elem => n :: rowDimensions elem
  | _ => []

private def mayBeEmpty (t : Cde.Ty) : Bool :=
  (rowDimensions t).any fun | .fixed n => n == 0 | .param _ => true

private def subscript {σ : Type} {n} {t : Cde.Ty}
    (xs : EmittedExp σ (.array n t)) (i : EmittedExp σ (.fin n)) : EmittedExp σ t :=
  haveI := xs.isBase.element
  ⟨do
    let base ← xs.value
    let index ← i.value
    match base with
    | .flatArray name slice =>
      let idx := index.exact
      let addOffset (term : String) := slice.elim term (fun (off, _) => s!"{off} + {term}")
      if isArray t then
        let stride ← arrayStride t
        return .flatArray name (some (addOffset s!"{idx} * {stride}", stride))
      return .raw s!"{name}[{addOffset idx}]"
    | _ =>
      let cell := s!"{base.stored}[{index.stored}]"
      if mayBeEmpty t then
        -- A null pointer constant takes the native row pointer's type in C.
        let empty := s!"({← arrayStride t}) == 0 && ((void)({base.stored}), (void)({index.stored}), 1)"
        return .raw s!"(({empty}) ? 0 : {cell})"
      return .raw cell⟩

/-- Direct C interpretation with modular word arithmetic and once-only loop bounds. -/
private abbrev emitter : Cde where
  Exp := EmittedExp
  Stm := EmittedStm
  num k {_} := {
    lit := literal k
    neg := negate k
    add := arithmetic k .add
    sub := arithmetic k .sub
    mul := arithmetic k .mul
    div := quotient k
    equal := comparison "eq" "=="
    lt := comparison "lt" "<"
    gt := comparison "gt" ">" }
  sizeOps {_} := emitSizes
  convert := convert
  modConst x n _ := rawExp do return s!"({← x.code} % {n.toNat})"
  logAnd x y := rawExp do return s!"({← x.code} & {← y.code})"
  and x y := conditional x y ⟨pure (.uint 0)⟩ fun p yes _ => s!"({p} && {yes})"
  or x y := conditional x ⟨pure (.uint 1)⟩ y fun p _ no => s!"({p} || {no})"
  cond p yes no := conditional p yes no fun test y n => s!"(({test}) ? ({y}) : ({n}))"
  check p x :=
    haveI := x.isBase
    ⟨do
      let _ ← definition "include_stdlib" "#include <stdlib.h>"
      let f ← helper "lean_gen_check" "void" "_Bool ok" "if (!ok) abort();"
      emitStatement s!"{f}({← p.code});"
      x.value⟩
  dim n := ⟨dimValue n⟩
  fin i := ⟨dimValue (.fixed i.val)⟩
  checkFin n i := ⟨do bindValue (.fin n) (← checkBound (← i.value).stored (← dimValue n).stored)⟩
  forFin n body := ⟨do
    let hi ← dimValue n
    let i ← fresh "i"
    let b ← (body ⟨pure (.bound i)⟩).code
    let (decl, limit) ← match hi with
      | .index 0 => do
        let bound ← fresh "hi"
        pure (s!"const size_t {bound} = 0;", bound)
      | _ => pure ("", hi.stored)
    return lines [decl, countedLoop i "0" limit b]⟩
  arrayGet' := subscript
  borrow p :=
    haveI := p.isBase.pointee
    ⟨p.value⟩
  load {_ t _} _ p :=
    haveI := p.isBase.pointee
    ⟨do
      let e ← p.value
      match e with
      | .address place => return .mutableVar place
      | _ => return .raw (if isArray t then s!"({e.pointee})" else e.pointee)⟩
  store {_ t r} _ _ p x :=
    haveI := p.isBase
    ⟨do
      let before := (← get).reads
      let target ← p.value
      if let .address localName := target then
        -- A direct assignment alone does not count as a read of the local in C.
        unless before.contains localName do modify fun s => { s with reads := s.reads.erase localName }
        return (← x.value).assignment localName
      -- A C assignment can evaluate its right operand first. Finish evaluating the
      -- destination (including its checks) before starting the value to store.
      let name ← fresh "dest"
      let decl := declaration (.ptr t r) name true (← get).dimensions
      emitStatement s!"{decl} = {target.stored};"
      return (← x.value).assignment ("*" ++ name)⟩
  elementAddr p i :=
    haveI := p.isBase.pointee.element
    ⟨do
      let e ← p.value
      let array := match e with | .address place => place | _ => "(" ++ e.pointee ++ ")"
      return .raw s!"(&{array}[{(← i.value).stored}])"⟩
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
  letL {_ t _} _ x body :=
    haveI := x.isBase
    ⟨do
      let value ← x.value
      let name ← fresh "x"
      let dims := (← get).dimensions
      -- Narrow arithmetic results at the declaration. Other word values already fit
      -- and can become unsigned operands for later arithmetic.
      let (decl, wide) : String × Bool := Id.run do
        if let .scalar (.int k) := t then
          if !k.isSigned && !(value matches .arith ..) then
            return (s!"const uintmax_t {name}", true)
        return (declaration t name true dims, false)
      let b ← body ⟨do return .bound (← readName name) wide⟩ |>.code
      localDecl decl name value.stored b⟩
  newRef {_ t _} _ _ _ _ initial body :=
    haveI := initial.isBase
    ⟨do
      let value ← initial.value
      let name ← fresh (match t with | .index => "idx" | _ => "acc")
      let b ← body ⟨do return .address (← readName name)⟩ |>.code
      let decl := declaration t name (dims := (← get).dimensions)
      localDecl decl name value.stored b⟩
  newArray {_ t _ n} _ _ _ _ _ initial body := ⟨do
    let name ← fresh "array"
    let values ← initializerCode initial
    let b ← (body ⟨do return .address (← readName name)⟩).code
    let decl := declaration (.array (.fixed n) t) name (dims := (← get).dimensions)
    localDecl decl name values b⟩
  weaken x :=
    haveI := x.isBase
    ⟨x.value⟩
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
    let b ← body ⟨pure (.bound i)⟩ |>.code
    return lines [decls, countedLoop i lo hi b]⟩
  while_ condition body := ⟨do
    let (before, test) ← block condition.code
    let statements ← body.code
    -- An omitted controlling expression is constant under C11 6.8.5. This loop
    -- may diverge even when its only effects are updates to ordinary locals.
    let iteration := lines [before, s!"if (!({test})) break;", statements]
    return s!"for (;;) \{\n{indent iteration}\n}"⟩
  ret value := ⟨do return s!"return {(← value.value).stored};"⟩

private def variables : CdeTop.Link.Variables emitter where
  input := ⟨pure (.bound "lean_gen_unbound_variable")⟩
  address x :=
    haveI := x.isBase
    ⟨pure (.bound "lean_gen_unbound_address")⟩

/-- Direct C operations carry their binder-normalized identity when used in a procedure. -/
abbrev backend := CdeTop.Link.backend emitter variables
abbrev Exp := backend.Exp
abbrev Stm := backend.Stm

private def external {σ : Type} {t : Cde.Ty} [Cde.IsBase t] (name : String) (value : StateM RenderState CExpr) :
    Exp σ t :=
  CdeTop.Link.external name (⟨value⟩ : EmittedExp σ t)

/-- The array expression for a parameter whose length occupies this ABI slot. -/
abbrev ArrayArg (slot : Nat) (t : Cde.Ty) := backend.Exp Unit (.array (.param slot) t)

private def ArrayParam.input {σ : Type} (p : ArrayParam) (slot : Nat) : Exp σ (.array (.param slot) p.element) :=
  haveI := p.isBase
  external p.data (do
    let name ← readFormal p.data
    return if p.flat then .flatArray name none else .bound name)

private def wordParam : ArrayParam := ⟨.u32, "input", "n", false⟩

def input : ArrayArg 0 .u32 := wordParam.input 0

private def isFloat : Cde.Ty → Bool
  | .scalar .f32 | .scalar .f64 => true
  | _ => false

private def flatDeclarator (name : String) (dims : Array String) (t : Cde.Ty) [h : Cde.IsBase t] :
    String :=
  match t, h with
  | .array _ elem, h => flatDeclarator name dims elem (h := h.element)
  | t, h => declaration t ("*" ++ name) true dims (h := h)

private def ArrayParam.capacity (p : ArrayParam) := p.size ++ "_capacity"

/-- Flattening removes leading rectangular dimensions. A bound behind a pointer
still occurs in the C declarator, including for a table of row pointers. -/
private def declaratorDimensions (flat : Bool) : Cde.Ty → List Cde.Dim
  | .array d t =>
    let inner := declaratorDimensions flat t
    if flat then inner else d :: inner
  | .ptr t _ => declaratorDimensions false t
  | _ => []

private def calledNames : CdeTop.Link.Term → Std.HashSet String → Std.HashSet String
  | .reference name .., names => names.insert name
  | .app f x, names => calledNames x (calledNames f names)
  | _, names => names

/-- Check a rectangular shape by division, including products larger than SIZE_MAX.
Any zero extent makes the required storage zero. -/
private def checkCapacity (capacity outer : String) (inner : List String) : Code := do
  let _ ← definition "include_stdlib" "#include <stdlib.h>"
  let prefixDims := (List.range inner.length).map fun i => s!"d{i}"
  let last := s!"d{inner.length}"
  let ds := prefixDims ++ [last]
  let params := ("size_t capacity" :: ds.map ("size_t " ++ ·)) |> String.intercalate ", "
  let quotient := ("capacity" :: prefixDims) |> String.intercalate " / "
  let guard := prefixDims ++ [s!"{last} > {quotient}"] |> String.intercalate " && "
  let f ← helper s!"lean_gen_shape_{ds.length}" "void" params s!"if ({guard}) abort();"
  return s!"{f}({String.intercalate ", " (capacity :: outer :: inner)});"

private def functionSource (result name signature body : String) (names : List String)
    (state : RenderState) : String :=
  let check := if state.largestIndex == 0 then "" else
    s!"_Static_assert(SIZE_MAX >= UINT64_C({state.largestIndex}), \"index literal exceeds SIZE_MAX\");"
  let contents := lines ([check] ++ (names |>.map state.discardUnused) ++ [body])
  let helpers := state.helpers.toList |>.mergeSort (fun a b => a.1 ≤ b.1)
  let guards := helpers |>.map fun (key, decl) =>
    s!"#ifndef LEAN_GEN_DEFINED_{key}\n#define LEAN_GEN_DEFINED_{key}\n{decl}\n#endif\n"
  String.join guards ++ s!"{result} {name}({signature}) \{\n" ++ indent contents ++ "\n}\n"

private def renderFunction {σ : Type} {t : Cde.Ty} [Cde.IsBase t] (name : String)
    (params : List ArrayParam) (program : Stm σ t)
    (indices : List String := []) (prepare : Code → Code := id) : String := Id.run do
  unless (C11.validateProcedure name (isNullaryInt32 := false)).isOk do
    return "#error invalid C entry point for an array kernel\n"
  let flatParams := params.filter ArrayParam.flat
  let shapeArgs := flatParams.map ArrayParam.size ++ indices
  let lengthKey (p : ArrayParam) := if p.flat then p.capacity else p.size
  let keys := (params.flatMap fun p => [lengthKey p, p.data]) ++ shapeArgs
  let emit : Code := do
    let formals ← keys.mapM fun key => do return (key, ← fresh key)
    modify fun s => { s with formals := .ofList formals }
    let state ← get
    let dimensions := (params.map (·.size) ++ indices).map state.formal
    modify fun s => { s with dimensions := dimensions.toArray }
    if isFloat t || params.any (fun p => isFloat p.element) then requireFloat
    let checks ← flatParams.mapM fun (p : ArrayParam) => do
      let inner ← (rowDimensions p.element).mapM fun d => do return (← dimValue d).exact
      checkCapacity (← readFormal p.capacity) (← readFormal p.size) inner
    return lines (checks ++ [← prepare (program.lower {}).code])
  let occupied := calledNames (program.describe {}) ({name} : Std.HashSet String)
  let (body, state) := emit.run { occupied }
  let sizeArg (key : String) := "size_t " ++ state.formal key
  let lengths := params.map fun p => sizeArg (lengthKey p)
  let pointers := params.map fun (p : ArrayParam) =>
    let data := state.formal p.data
    if p.flat then
      flatDeclarator data state.dimensions p.element (h := p.isBase)
    else
      let ptr := if isArray p.element then "(*" ++ data ++ ")" else "*" ++ data
      declaration p.element (h := p.isBase) ptr true state.dimensions
  let needsLaterSize := params.zipIdx.any fun (p, slot) =>
    (declaratorDimensions p.flat p.element).any fun
      | .param k => k > slot || (params[k]?.any ArrayParam.flat)
      | .fixed _ => false
  let sizes := shapeArgs.map sizeArg
  let args := if needsLaterSize then lengths ++ sizes ++ pointers
    else (lengths.zipWith (fun len ptr => s!"{len}, {ptr}") pointers) ++ sizes
  return functionSource (scalarName t) name (String.intercalate ", " args) body (keys.map state.formal) state

/-- Emit a scalar-returning kernel over one read-only word array. -/
def render (name : String) (program : backend.Stm Unit .u32) : String :=
  renderFunction name [wordParam] program

/-- The input array and the result have independently chosen scalar types. -/
def renderArray (element result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar element) → backend.Stm Unit (.scalar result)) : String :=
  let view : ArrayParam := ⟨.scalar element, "input", "n", false⟩
  renderFunction name [view] (program (view.input 0))

private def indexNames (count : Nat) := Vector.ofFn fun i : Fin count => s!"arg{i.val}"

private def indexArgs {count : Nat} (names : Vector String count) : Vector (Exp Unit .index) count :=
  names.map fun arg => external arg (do return .bound (← readFormal arg))

/-- A read-only array followed by a fixed number of independent runtime size_t parameters. -/
def renderIndexedArray (element result : Cde.Scalar) {count : Nat} (name : String)
    (program : ArrayArg 0 (.scalar element) → Vector (backend.Exp Unit .index) count →
      backend.Stm Unit (.scalar result)) : String :=
  let view : ArrayParam := ⟨.scalar element, "input", "n", false⟩
  let names := indexNames count
  renderFunction name [view] (program (view.input 0) (indexArgs names)) names.toList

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
  let data : ArrayParam := ⟨.scalar element, "input", "n", false⟩
  let args := match shape with
    | .fixed .. => ["row_index", "col_index"]
    | .dynamic => ["rows", "cols", "row_index", "col_index"]
  let matrix := external data.data (do return .flatArray (← readFormal data.data) none)
  let row := "lean_gen_row"
  let col := "lean_gen_col"
  let i := external row (do return .bound (← readName row))
  let j := external col (do return .bound (← readName col))
  renderFunction name [data] (kernel matrix i j) args fun emit => do
    let rows := (← dimValue shape.rows).stored
    let cols := (← dimValue shape.cols).stored
    let capacity ← readFormal data.size
    let check ← checkCapacity capacity rows [cols]
    let checkRow ← checkBound (← readFormal "row_index") rows
    let checkCol ← checkBound (← readFormal "col_index") cols
    let body ← emit
    let boundCol ← localDecl s!"const size_t {col}" col checkCol body
    let boundRow ← localDecl s!"const size_t {row}" row checkRow boundCol
    return lines [check, boundRow]

private def renderTwo {σ : Type} {α β γ : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β] [Cde.IsBase γ] (name : String)
    (program : Exp σ (.array (.param 0) α) → Exp σ (.array (.param 1) β) → Stm σ γ)
    (indices : List String := []) : String :=
  let needsFlat (slot : Nat) (t : Cde.Ty) := (rowDimensions t).any fun
    | .fixed n => n == 0
    | .param k => k > slot
  let flat := needsFlat 0 α || needsFlat 1 β
  let left : ArrayParam := { element := α, data := "left", size := "nl", flat := flat && isArray α }
  let right : ArrayParam := { element := β, data := "right", size := "nr", flat := flat && isArray β }
  renderFunction name [left, right] (program (left.input 0) (right.input 1)) indices

/-- Two array parameters with independent lengths and element types. -/
def renderArrays (left right result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar left) → ArrayArg 1 (.scalar right) →
      backend.Stm Unit (.scalar result)) : String :=
  renderTwo name program

/-- Use the same rectangular buffer convention as `renderPair`. Independent runtime
indices follow all buffer and shape arguments, unless a pointer declarator needs
a later dimension. In that case all sizes and indices precede the pointers. -/
def renderIndexedArrays {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β]
    {result : Cde.Scalar} {count : Nat} (name : String)
    (program : ArrayArg 0 α → ArrayArg 1 β →
      Vector (backend.Exp Unit .index) count → backend.Stm Unit (.scalar result)) : String :=
  let names := indexNames count
  renderTwo name
    (fun l r => program l r (indexArgs names)) names.toList

/-- The word-returning pair convention. An empty buffer may be null. If a row
has fixed width zero or depends on a later parameter, rectangular inputs use
flat leaf buffers. Each flat buffer takes its leaf capacity and data pointer.
Their logical outer lengths follow the two buffers in parameter order. If a
pointer declarator needs a later bound, all sizes precede the data pointers. -/
def renderPair {α : Cde.Ty} [Cde.IsBase α] (name : String) (program : Cde.PairKernel α) : String :=
  renderTwo name (program backend)

private structure Formal where
  name : String
  declaration : String

/-- The binders record formals in source order while rendering the body in their scope. -/
private structure EmittedProc (ps : List CdeTop.Param) (r : Cde.Scalar) where
  emit : StateM RenderState (List Formal × String)

private def formalName (hint : String) : Code :=
  fresh (if C11.usableIdentifier hint then hint else "arg")

private def bindFunction {ps : List CdeTop.Param} {r : Cde.Scalar}
    (scopeNames : List String) (name : String) (proc : EmittedProc ps r) :
    EmittedFunction ps r := Id.run do
  let emit := do
    if isFloat (.scalar r) || ps.any (fun | .base k | .array k => isFloat (.scalar k)) then requireFloat
    if name == "main" then
      let _ ← definition "hosted_main" <| "#include <limits.h>\n" ++
        "_Static_assert(INT_MIN <= INT32_MIN && INT_MAX >= INT32_MAX, \"main must represent Int32\");"
    proc.emit
  let ((formals, body), state) := emit.run { occupied := .ofList (name :: scopeNames) }
  let signature := if formals.isEmpty then "void" else
    formals |>.map (·.declaration) |> String.intercalate ", "
  let result := if name == "main" then "int" else scalarName (.scalar r)
  let source := functionSource result name signature body (formals.map (·.name)) state
  return ⟨name, source⟩

private def callFunction {σ : Type} {r : Cde.Scalar} (name : String) (ps : List CdeTop.Param)
    (args : List Code) : CdeTop.Call (EmittedExp σ) r ps :=
  match ps with
  | [] => ⟨do
    let actuals ← args.reverse.mapM id
    bindValue (.scalar r) s!"{name}({String.intercalate ", " actuals})"⟩
  | .base _ :: rest => fun x => callFunction name rest (x.code :: args)
  | .array _ :: rest => fun {n} x =>
    callFunction name rest (x.code :: (do return (← dimValue n).stored) :: args)

/-- A named array argument lowers to its length followed by a pointer to read-only elements. -/
private abbrev target : CdeTop where
  toCde := emitter
  Proc := EmittedProc
  Symbol := EmittedFunction
  procBody stmt := ⟨do return ([], ← stmt.code)⟩
  argBase {k _ _} hint next := ⟨do
    let name ← formalName hint
    let (params, body) ← (next ⟨do return .bound (← readName name)⟩).emit
    return (⟨name, declaration (.scalar k) name⟩ :: params, body)⟩
  argArray {k _ _} hint next := ⟨do
    let len ← fresh "n"
    let name ← formalName hint
    let slot := (← get).dimensions.size
    modify fun s => { s with dimensions := s.dimensions.push len }
    let (params, body) ← (next (n := .param slot) ⟨do return .bound (← readName name)⟩).emit
    let data := declaration (.scalar k) ("*" ++ name) true
    return (⟨len, s!"size_t {len}"⟩ :: ⟨name, data⟩ :: params, body)⟩
  bindProc scope name p := pure (bindFunction (scope.toList.map (·.name)) name p)
  call {ps _ _} f := callFunction f.name ps []

/-- Link typed definitions before choosing C local names. -/
abbrev top := CdeTop.Link.top target variables fun scope defn p =>
  pure (bindFunction (scope.toList.map (·.name)) defn.name p)

abbrev Function := top.Symbol
abbrev Proc := top.Proc

private def moduleSource (entries : Array (CdeTop.Entry top.Symbol)) : String :=
  entries.toList |>.map (·.symbol.value.source) |> String.intercalate "\n"

/-- Emit the module's functions in definition order. -/
def ppModule {α : Type} (program : top.Module α) [CdeTop.CheckExport top α] : Except String String := do
  let (_, entries) ← program.link
  return moduleSource entries

/-- Render one standalone definition with the supplied external name. -/
def ppProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String) (p : top.Proc ps r) :
    Except String String := ppModule (top.define name p)

/-- Render a complete module and select the typed entry point to invoke. -/
def moduleEntry {ps : List CdeTop.Param} {r : Cde.Scalar} (program : top.Module (CdeTop.Ref top ps r)) :
    Except String (String × String) := do
  let (f, entries) ← program.link
  return (f.name, moduleSource entries)

def preamble : String := "#include <stdint.h>\n#include <stddef.h>\n\n"

end LeanGen.CCde
