import LeanCFrontend.Ast.Program
import LeanGen.Cde

/-! Constructors for the elaborated LP64 C tree. Conversions, lvalue reads, operand widths
and function types are explicit. Signed Cde values use their unsigned representation at
the storage boundary so that overflow in addition, subtraction and multiplication wraps. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend LeanCFrontend.Ast

def loc : SrcPos := { file := "<cde>", line := 1, col := 1 }

def qual (t : CType) : QualType := .mk t {} none
def ptr (t : QualType) := qual (.pointer t)
def word := qual (.int .ulong)
def signed := qual (.int .long)
def flag := qual (.int .int)

def integer (bits : Nat) (isSigned := false) : QualType :=
  qual (.int (match bits, isSigned with
    | 8, false => .uchar | 8, true => .schar
    | 16, false => .ushort | 16, true => .short
    | 32, false => .uint | 32, true => .int
    | _, false => .ulong | _, true => .long))

def scalar (k : Cde.Scalar) := integer k.width

def value (t : QualType) (e : ExprNode) : Expr := .mk e t .rvalue loc
def lval (t : QualType) (e : ExprNode) : Expr := .mk e t .lvalue loc
def varExpr (v : LocalVar) := lval v.type (.var (.local v.name))
def read (x : Expr) := value x.ty (.conv .lvalue x false false)
def address (x : Expr) := value (ptr x.ty) (.addrOf x)

def deref (p : Expr) : Except String Expr :=
  match p with
  | .mk (.addrOf x) .. => pure x
  | .mk _ (.mk (.pointer t) ..) .. => pure (lval t (.deref p false))
  | _ => throw "Cde dereference requires a C pointer"

def literal (n : Nat) := value word (.intConst n)
def boolean (b : Bool) := value flag (.intConst (if b then 1 else 0))

def cast (t : QualType) (x : Expr) : Expr :=
  if t.same x.ty then x else value t (.conv .cast x true false)

def arith (op : ArithOp) (x y : Expr) : Expr :=
  value word (.arith op (.unsigned 64) (cast word x) (cast word y) false)

def cmp (op : CmpOp) (x y : Expr) : Expr :=
  value flag (.cmp op (.unsigned 64) (cast word x) (cast word y) false)

def isSigned (k : Cde.Scalar) := k.intType?.any (·.isSigned)

/-- The only signed widening used by the integer operations. -/
def signExtend (k : Cde.Scalar) (x : Expr) := cast signed (cast (integer k.width true) x)

def compare (op : CmpOp) (k : Cde.Scalar) (x y : Expr) : Expr :=
  if isSigned k then
    value flag (.cmp op (.signed 64) (signExtend k x) (signExtend k y) false)
  else cmp op x y

def conditional (p x y : Expr) := value x.ty (.cond p x y)

/-- Keep division by zero and signed minimum divided by -1 out of the evaluated C branch. -/
def divide (k : Cde.Scalar) (rem : Bool) (x y : Expr) : Expr :=
  let op := if rem then ArithOp.rem else .div
  let zero := literal 0
  let atZero := if rem then cast word x else zero
  let normal :=
    if isSigned k then
      let special := value flag (.logAnd (cmp .eq x (literal (2 ^ (k.width - 1))))
        (cmp .eq y (literal (2 ^ k.width - 1))))
      let quotient := value signed (.arith op (.signed 64) (signExtend k x) (signExtend k y) false)
      conditional special (if rem then zero else cast word x) (cast word quotient)
    else arith op x y
  cast (scalar k) (conditional (cmp .eq y zero) atZero normal)

def bits {k : Cde.IntType} (op : Cde.BitOp k) (x y : Expr) : Expr :=
  let count := arith .bitAnd y (literal 63)
  cast (scalar (.int k)) (match op with
    | .and => arith .bitAnd x y
    | .or => arith .bitOr x y
    | .xor => arith .bitXor x y
    | .shl => arith .shl x count
    | .shr => arith .shr x count
    | .sar => value signed (.arith .shr (.signed 64) (cast signed x) count false))

def assign (lhs rhs : Expr) := Stmt.expr (value lhs.ty (.assign lhs rhs))

def callExpr (name : String) (ty : FunType) (args : Array Expr) : Expr :=
  let t := qual (.function ty)
  let fn := lval t (.var (.global name))
  value ty.ret (.call (value (ptr t) (.conv .functionDecay fn false false)) args ty false)

def declaration (name : String) (ty : FunType) (body : Option FunctionBody := none) :
    FunctionDecl where
  name
  symbol := name
  type := ty
  linkage := .external
  definition := if body.isSome then .external else .none
  isInline := false
  noreturn := false
  loc
  body

end LeanGen.VerifiedCCde
