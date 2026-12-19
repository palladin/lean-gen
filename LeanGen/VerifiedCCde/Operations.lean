import LeanGen.VerifiedCCde.Storage
import LeanGen.Runtime

/-! Interpret the final operations as a C function body. Expressions may emit a prelude
of statements, but the expression they return has no calls or writes left in it. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend.Ast

def helperType := FunType.mk word [word, word, word] false true

def helperExpr (name : String) (a b c : Expr) :=
  callExpr name helperType #[cast word a, cast word b, cast word c]

def helper (name : String) (a b c : Expr) : Build Expr := do
  requireFunction name helperType
  snapshot (helperExpr name a b c)

def floating (k : Cde.Scalar) (op : Runtime.FloatOp) (x y : Expr) : Build Expr := do
  let bits ← helper (if k.width == 32 then "lean_gen_f32" else "lean_gen_f64")
    (literal op.tag) x y
  match op with
  | .lt | .gt | .eq => return cast flag bits
  | _ => return cast (scalar k) bits

def convert (src dst : Cde.Scalar) (x : Expr) : Build Expr := do
  if src == dst then return x
  if src.intType?.isSome && dst.intType?.isSome then
    let extended := if isSigned src && src.width < dst.width then signExtend src x else x
    return cast (scalar dst) extended
  let y ← helper "lean_gen_cast" (literal (Runtime.scalarTag src)) (literal (Runtime.scalarTag dst)) x
  return cast (scalar dst) y

def numeric {σ : Cde.Region} (k : Cde.Scalar) : Cde.Num (Exp σ) k :=
  let binary (op : ArithOp) (f : Runtime.FloatOp)
      (x y : Exp σ (.scalar k)) : Exp σ (.scalar k) := ⟨do
    let a ← x.run
    let b ← y.run
    if k.intType?.isNone then floating k f a b
    else if op == .div then return divide k false a b
    else return cast (scalar k) (arith op a b)⟩
  let comparison (op : CmpOp) (f : Runtime.FloatOp) (x y : Exp σ (.scalar k)) : Exp σ .bool := ⟨do
    let a ← x.run
    let b ← y.run
    if k.intType?.isNone then floating k f a b else return compare op k a b⟩
  { lit := fun x => ⟨pure (cast (scalar k) (literal (k.toBits x)))⟩
    neg := fun x => ⟨do
      let v ← x.run
      let result := if k.intType?.isSome then arith .sub (literal 0) v
        else arith .bitXor v (literal (2 ^ (k.width - 1)))
      return cast (scalar k) result⟩
    add := binary .add .add
    sub := binary .sub .sub
    mul := binary .mul .mul
    div := binary .div .div
    equal := comparison .eq .eq
    lt := comparison .lt .lt
    gt := comparison .gt .gt }

def sizeGuard (multiply : Bool) (x y limit : Expr) : Expr :=
  if multiply then
    value flag (.logOr (cmp .eq y (literal 0)) (cmp .le x (arith .div limit y)))
  else
    value flag (.logAnd (cmp .le x limit) (cmp .le y (arith .sub limit x)))

def bounded (multiply : Bool) (x y limit : Expr) (policy : Cde.SizeOverflow) :
    Build Expr := do
  let fits := sizeGuard multiply x y limit
  let result := arith (if multiply then .mul else .add) x y
  match policy with
  | .reject => ensure fits; return result
  | .clamp => return conditional fits result limit

def sizes {σ : Cde.Region} : Cde.SizeOps (Exp σ) where
  add a b lim p := ⟨do bounded false (← a.run) (← b.run) (← lim.run) p⟩
  mul a b lim p := ⟨do bounded true (← a.run) (← b.run) (← lim.run) p⟩
  distance a b := ⟨do
    let x ← a.run
    let y ← b.run
    ensure (cmp .le x y)
    return arith .sub y x⟩
  div a b := ⟨do return divide .u64 false (← a.run) (← b.run)⟩
  mod a b := ⟨do return divide .u64 true (← a.run) (← b.run)⟩
  lt a b := ⟨do return cmp .lt (← a.run) (← b.run)⟩
  equal a b := ⟨do return cmp .eq (← a.run) (← b.run)⟩
  ofByte a := ⟨do return cast word (← a.run)⟩
  toUInt64 a := ⟨a.run⟩

/-- An assignment copies a complete Cde value. In particular a pointer
must keep the same pointee layout when copied into a mutable cell. -/
def storeValue (t : Cde.Ty) (lhs rhs : Expr) : Build Unit :=
  match t with
  | .ptr .. =>
    if lhs.ty = rhs.ty then emit (assign lhs rhs)
    else throw "Cde pointer assignment requires matching layouts"
  | _ => emit (assign lhs rhs)

abbrev backend : Cde where
  Exp := Exp
  Stm := Stm
  num k {_} := numeric k
  sizeOps {_} := sizes
  convert src dst x := ⟨do convert src dst (← x.run)⟩
  mod {_ k} x y := ⟨do return divide (.int k) true (← x.run) (← y.run)⟩
  math {_ k} _ op x y := ⟨do floating k (.math op) (← x.run) (← y.run)⟩
  bitwise op x y := ⟨do return bits op (← x.run) (← y.run)⟩
  and a b := ⟨do choose (← a.run) b.run (pure (boolean false))⟩
  or a b := ⟨do choose (← a.run) (pure (boolean true)) b.run⟩
  cond p x y := ⟨do choose (← p.run) x.run y.run⟩
  check p x := ⟨do ensure (← p.run); x.run⟩
  dim n := ⟨dimension n⟩
  fin i := ⟨dimension (.fixed i.val)⟩
  checkFin n i := ⟨do
    let x ← i.run
    ensure (cmp .lt x (← dimension n))
    return x⟩
  forFin n body := ⟨counted (pure (literal 0)) (dimension n) fun i => (body ⟨pure i⟩).run⟩
  arrayGet' {_ _ t} a i := ⟨do load t (← arrayElement t (← a.run) (← i.run))⟩
  borrow p := ⟨p.run⟩
  load {_ t _} _ p := ⟨do load t (← p.run)⟩
  store {_ t _} _ _ p x := ⟨do
    let lhs ← ofExcept (deref (← p.run))
    storeValue t lhs (← x.run)⟩
  elementAddr {_ t _ _} p i := ⟨do arrayElement t (← p.run) (← i.run)⟩
  fieldAddr p f := ⟨do field (← p.run) f.index⟩
  unit := ⟨pure ()⟩
  seq a b := ⟨a.run *> b.run⟩
  if_ p x y := ⟨do branch (← p.run) x.run y.run⟩
  letL x body := ⟨do
    let v ← snapshot (← x.run)
    (body ⟨pure v⟩).run⟩
  newRef x body := ⟨do
    let v ← x.run
    let cell ← declare v.ty #[.store #[] v] true
    (body ⟨pure (address cell)⟩).run⟩
  newStorage init body := ⟨do
    let p ← storage init
    (body ⟨pure p⟩).run⟩
  weaken x := ⟨x.run⟩
  for_ lo hi body := ⟨counted lo.run hi.run fun i => (body ⟨pure i⟩).run⟩
  while_ p body := ⟨loop p.run body.run⟩
  ret x := ⟨do emit (.ret (some (← x.run)))⟩

end LeanGen.VerifiedCCde
