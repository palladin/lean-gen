import Lean.Parser.Do
import Lean.Elab.SyntheticMVars
import Lean.Meta.Transform
import LeanGen.Cde.Record

/-! Scoped notation for tagless-final kernels. Enable with `open scoped LeanGen.Cde`.
The expected `C.Stm` selects the backend for a `cde { … }` block. -/

set_option autoImplicit false

namespace LeanGen.Cde

scoped instance (C : Cde) {σ : Region} {k : Scalar} : Add (C.Exp σ (.scalar k)) := ⟨C.add⟩
scoped instance (C : Cde) {σ : Region} {k : Scalar} : Mul (C.Exp σ (.scalar k)) := ⟨C.mul⟩
scoped instance (C : Cde) {σ : Region} {k : Scalar} : Sub (C.Exp σ (.scalar k)) := ⟨C.sub⟩
scoped instance (C : Cde) {σ : Region} {k : Scalar} : Neg (C.Exp σ (.scalar k)) := ⟨C.neg⟩
scoped instance (C : Cde) {σ : Region} {k : Scalar} : Div (C.Exp σ (.scalar k)) := ⟨C.div⟩

section
variable (C : Cde) {σ : Region} {k : IntType}

scoped instance : Mod (C.Exp σ (.scalar (.int k))) := ⟨C.mod⟩
scoped instance : AndOp (C.Exp σ (.scalar (.int k))) := ⟨C.logAnd⟩
scoped instance : OrOp (C.Exp σ (.scalar (.int k))) := ⟨C.logOr⟩
scoped instance : XorOp (C.Exp σ (.scalar (.int k))) := ⟨C.logXor⟩
scoped instance : Complement (C.Exp σ (.scalar (.int k))) := ⟨C.logNot⟩
scoped instance : ShiftLeft (C.Exp σ (.scalar (.int k))) := ⟨C.shiftLeft⟩
scoped instance : ShiftRight (C.Exp σ (.scalar (.int k))) := ⟨C.shiftRight⟩

end

scoped infix:25 " += " => Cde.addAssign _

namespace Block

universe u

/-- A path from a local's defining scope to the scope in which it is used. -/
private class Scope (outer inner : Region) where
  exp (C : Cde) {t : Ty} : C.Exp outer t → C.Exp inner t
  loc (C : Cde) {t : Ty} : C.Local outer t → C.Local inner t

private instance {σ : Region} : Scope σ σ := ⟨fun _ => id, fun _ => id⟩

private instance (priority := low) {σ τ : Region} {β : Ty} [s : Scope σ τ] : Scope σ (.local β τ) :=
  ⟨fun C {_} x => C.weaken (s.exp C x), fun C {_} x => C.weakenLocal (s.loc C x)⟩

-- Both endpoint types are known at each use. These coercions apply only inside a block.
scoped instance (C : Cde) {σ τ : Region} {t : Ty} [s : Scope σ τ] [ByValue t] (x : C.Local σ t) :
    CoeDep (C.Local σ t) x (C.Exp τ t) := ⟨C.dref (s.loc C x)⟩

scoped instance (C : Cde) {σ τ : Region} {β : Ty} {t : Ty} [s : Scope σ τ] (x : C.Local σ t) :
    CoeDep (C.Local σ t) x (C.Local (.local β τ) t) := ⟨C.weakenLocal (s.loc C x)⟩

scoped instance (C : Cde) {σ τ : Region} {β : Ty} {t : Ty} [s : Scope σ τ] (x : C.Exp σ t) :
    CoeDep (C.Exp σ t) x (C.Exp (.local β τ) t) := ⟨C.weaken (s.exp C x)⟩

/-- The source determines the element type even for an unannotated local binding. -/
private class Value (C : Cde) (σ : Region) (source : Type u) (t : outParam Ty) where
  read : source → C.Exp σ t

private instance (C : Cde) {σ τ : Region} {t : Ty} [s : Scope σ τ] [ByValue t] : Value C τ (C.Local σ t) t :=
  ⟨fun x => C.dref (s.loc C x)⟩

private instance (C : Cde) {σ τ : Region} {n : Dim} {t : Ty} [s : Scope σ τ] :
    Value C τ (C.Local σ (.array n t)) (.array n t) := ⟨fun xs => C.arrayView (s.loc C xs)⟩

private instance (C : Cde) {σ τ : Region} {t : Ty} [s : Scope σ τ] : Value C τ (C.Exp σ t) t :=
  ⟨s.exp C⟩

private abbrev read (C : Cde) {σ : Region} {source : Type u} {t : Ty} [v : Value C σ source t] (x : source) : C.Exp σ t :=
  v.read x

private abbrev target (C : Cde) {σ τ : Region} {t : Ty} [s : Scope σ τ] (x : C.Local σ t) : C.Local τ t :=
  s.loc C x

scoped instance (C : Cde) {σ : Region} {k : Scalar} (n : Nat) :
    OfNat (C.Exp σ (.scalar k)) n := ⟨C.lit (k.ofNat n)⟩

scoped instance (C : Cde) {σ : Region} {k : Scalar} [OfScientific k.denote] :
    OfScientific (C.Exp σ (.scalar k)) := ⟨fun m s e => C.lit (OfScientific.ofScientific m s e)⟩

-- Every supported target can represent these index literals. Larger indices use C.index with a proof.
scoped instance (C : Cde) {σ : Region} (n : Nat) [NeZero (2^32 - n)] : OfNat (C.Exp σ .index) n :=
  ⟨C.index n (Nat.lt_of_lt_of_le (Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero (NeZero.ne _)))
    USize.le_size)⟩

private class Comparison (C : Cde) (t : Ty) where
  equal {σ : Region} : C.Exp σ t → C.Exp σ t → C.Exp σ .bool
  lt {σ : Region} : C.Exp σ t → C.Exp σ t → C.Exp σ .bool
  gt {σ : Region} : C.Exp σ t → C.Exp σ t → C.Exp σ .bool
  le {σ : Region} : C.Exp σ t → C.Exp σ t → C.Exp σ .bool
  ge {σ : Region} : C.Exp σ t → C.Exp σ t → C.Exp σ .bool

private instance (C : Cde) {k : Scalar} : Comparison C (.scalar k) := ⟨C.equal, C.lt, C.gt, C.le, C.ge⟩
private instance (C : Cde) : Comparison C .index := ⟨C.indexEq, C.indexLt,
  (fun x y => C.indexLt y x), (fun x y => C.not (C.indexLt y x)), fun x y => C.not (C.indexLt x y)⟩

open Lean Parser.Term

/-- Erase the notation's typeclass plumbing so ordinary proofs see the final combinators. -/
private def eraseHelpers (code : Expr) : MetaM Expr :=
  let helper := fun n => (`LeanGen.Cde.Block).isPrefixOf (privateToUserName n)
  let transparent := fun n => helper n || n == ``OfNat.ofNat || n == ``id
  Meta.withCanUnfoldPred (fun _ d => pure (transparent d.name)) <|
    Meta.transform code (pre := fun e => do
      let .const n _ := e.getAppFn | return .continue
      let literal := e.isAppOfArity ``OfNat.ofNat 3 && e.appArg!.getAppFn.constName?.any helper
      if helper n || literal then
        let v ← Meta.whnf e
        if v != e then return .visit v
      return .continue) (skipConstInApp := true)

scoped syntax (name := blockArg) "cdeArg%(" term ")" : term

/-- In a call to a Lean helper, its signature determines which arguments are object expressions. -/
private def arguments (e : Term) : MacroM Term := do
  match e with
  | `($f $args:term*) =>
    let args ← args.mapM fun arg => do
      if arg.raw.isOfKind ``ellipsis then return arg
      if arg.raw.isOfKind ``namedArgument then
        let v : Term := ⟨arg.raw[3]⟩
        let v ← `(cdeArg%($v))
        return ⟨arg.raw.setArg 3 v.raw⟩
      `(cdeArg%($arg))
    `($f $args*)
  | _ => pure e

/-- Translate object expressions at statement and expression argument boundaries. -/
private partial def value (e : Term) : MacroM Term := withRef e do
  match e with
  | `(($x)) => value x
  | `($x + $y) => `(Cde.add _ $(← value x) $(← value y))
  | `($x - $y) => `(Cde.sub _ $(← value x) $(← value y))
  | `($x * $y) => `(Cde.mul _ $(← value x) $(← value y))
  | `($x / $y) => `(Cde.div _ $(← value x) $(← value y))
  | `(- $x) => `(Cde.neg _ $(← value x))
  | `($x % $y) => `(Cde.mod _ $(← value x) $(← value y))
  | `($x &&& $y) => `(Cde.logAnd _ $(← value x) $(← value y))
  | `($x ||| $y) => `(Cde.logOr _ $(← value x) $(← value y))
  | `($x ^^^ $y) => `(Cde.logXor _ $(← value x) $(← value y))
  | `(~~~ $x) => `(Cde.logNot _ $(← value x))
  | `($x <<< $y) => `(Cde.shiftLeft _ $(← value x) $(← value y))
  | `($x >>> $y) => `(Cde.shiftRight _ $(← value x) $(← value y))
  | `(true) => `(Cde.bool _ true)
  | `(false) => `(Cde.bool _ false)
  | `(! $x) => `(Cde.not _ $(← value x))
  | `($x != $y) => `(Cde.not _ (Comparison.equal (C := _) $(← value x) $(← value y)))
  | `($x ≤ $y) | `($x <= $y) => `(Comparison.le (C := _) $(← value x) $(← value y))
  | `($x ≥ $y) | `($x >= $y) => `(Comparison.ge (C := _) $(← value x) $(← value y))
  | `($x == $y) => `(Comparison.equal (C := _) $(← value x) $(← value y))
  | `($x < $y) => `(Comparison.lt (C := _) $(← value x) $(← value y))
  | `($x > $y) => `(Comparison.gt (C := _) $(← value x) $(← value y))
  | `($x && $y) => `(Cde.and _ $(← value x) $(← value y))
  | `($x || $y) => `(Cde.or _ $(← value x) $(← value y))
  | `($xs[$i]) =>
    let idx ← match i with
      | `($n:num) => `(Cde.fin _ ⟨$n, by decide⟩)
      | _ => value i
    `(Cde.arrayGet' _ $(← value xs) $idx)
  | `($x:ident) => `(read _ cdeRef%($x))
  | _ => arguments e

open Elab Term in
@[term_elab blockArg] private def elabArg : TermElab := fun stx expectedType? => do
  let arg : Term := ⟨stx[1]⟩
  if let some ty := expectedType? then
    if (← Meta.withReducible <| Meta.whnfUntil ty ``Cde.Exp).isSome then
      return ← elabTerm (← liftMacroM <| value arg) expectedType?
  if let `($x:ident) := arg then
    return ← elabTerm (← `(cdeRef%($x))) expectedType?
  elabTerm arg expectedType?

/-- Resolve names once and evaluate the initializers in declaration order. -/
private partial def recordInit (ty : Expr) (e : Term) : Elab.Term.TermElabM Term := withRef e do
  let fields ← recordFields ty
  if fields.isEmpty then return ← `(Cde.Initializer.value $(← Elab.liftMacroM <| value e))
  let `({ $items:structInstField,* }) := e
    | throwErrorAt e "expected a record initializer for {ty}"
  let mut given : Array (String × Term) := #[]
  for item in items.getElems do
    let `(structInstField| $id:ident := $v) := item
      | throwErrorAt item "expected a field assignment"
    let name := id.getId.eraseMacroScopes.toString
    unless fields.any (·.1 == name) do throwErrorAt id "unknown field '{name}' in {ty}"
    if given.any (·.1 == name) then throwErrorAt id "duplicate field '{name}'"
    given := given.push (name, v)
  let mut result := none
  for (name, t) in fields.reverse do
    let some (_, v) := given.find? (·.1 == name)
      | throwErrorAt e "missing field '{name}' in {ty}"
    let head ← recordInit t v
    result ← match result with
      | none => pure (some (← `(Cde.Initializer.last $head)))
      | some rest => pure (some (← `(Cde.Initializer.cons $head $rest)))
  return result.get!

scoped syntax (name := blockRecord) "cdeRecord%(" term "," term ")" : term

open Elab Term in
@[term_elab blockRecord] private def elabRecord : TermElab := fun stx expectedType? => do
  let ty : Term := ⟨stx[1]⟩
  let obj ← elabTermEnsuringType ty (some (mkConst ``Ty))
  let init ← recordInit obj ⟨stx[3]⟩
  elabTerm (← `(($init : Cde.Initializer (Cde.Exp _ _) $ty))) expectedType?

/-- Lower a sequence directly to final combinators. Only the enclosing kernel may return a value. -/
private partial def sequence (statements : List DoElem) (mayReturn : Bool) : MacroM Term := do
  let first :: rest := statements | `(Cde.unit _)
  let body (seq : DoSeq) := sequence (getDoElems seq).toList false
  let next (stmt : Term) : MacroM Term := do
    if rest.isEmpty then return stmt
    `(Cde.seq _ $stmt $(← sequence rest mayReturn))
  let initializer (ty : Option Term) (v : Term) : MacroM Term := do
    let v ← value v
    match ty with
    | some t => `(($v : Cde.Exp _ _ $t))
    | none => pure v
  withRef first do
    match first with
    | `(doElem| let mut $x:ident $[: $ty]? := $v) =>
      if let some t := ty then
        if v.raw.isOfKind ``Parser.Term.structInst then
          return ← `(Cde.withRecord _ cdeRecord%($t, $v) fun $x => $(← sequence rest mayReturn))
      `(Cde.withLocal _ $(← initializer ty v) fun $x => $(← sequence rest mayReturn))
    | `(doElem| let $x:ident $[: $ty]? := $v) =>
      `(Cde.letL _ $(← initializer ty v) fun $x => $(← sequence rest mayReturn))
    | `(doElem| let $x:ident ← $action:term) =>
      `($(← arguments action) fun $x => $(← sequence rest mayReturn))
    | `(doElem| $xs:ident[$i] := $v) =>
      let idx ← match i with
        | `($n:num) => `(Cde.fin _ ⟨$n, by decide⟩)
        | _ => value i
      next (← `(Cde.arraySet _ (target _ $xs) $idx $(← value v)))
    | `(doElem| $x:ident := $v) => next (← `(Cde.assign _ (target _ cdeRef%($x)) $(← value v)))
    | `(doElem| $x:ident += $v) => next (← `(Cde.addAssign _ (target _ cdeRef%($x)) $(← value v)))
    | `(doElem| for $x in $input do $loopBody) =>
      let loopBody ← body loopBody
      match input with
      | `([:$hi]) => next (← `(Cde.for_ _ (Cde.index _ 0) $(← value hi) fun $x => $loopBody))
      | `([$lo : $hi]) => next (← `(Cde.for_ _ $(← value lo) $(← value hi) fun $x => $loopBody))
      | _ => next (← `(Cde.forArray _ $(← value input) fun $x => $loopBody))
    | `(doElem| do $actions) => next (← body actions)
    | `(doElem| if $cond then $yes $[else if $conds then $branches]* $[else $no]?) =>
      let mut alt ← match no with | some actions => body actions | none => `(Cde.unit _)
      for (c, branch) in (conds.zip branches).reverse do
        alt ← `(Cde.if_ _ $(← value c) $(← body branch) $alt)
      next (← `(Cde.if_ _ $(← value cond) $(← body yes) $alt))
    | `(doElem| unless $cond do $actions) =>
      next (← `(Cde.if_ _ $(← value cond) (Cde.unit _) $(← body actions)))
    | `(doElem| while $cond do $actions) =>
      next (← `(Cde.while_ _ $(← value cond) $(← body actions)))
    | `(doElem| return $v) =>
      unless mayReturn && rest.isEmpty do
        Macro.throwErrorAt first "`return` must be the final statement of the enclosing cde block"
      `(Cde.ret _ $(← value v))
    | `(doElem| $stmt:term) => next (← arguments stmt)
    | _ => Macro.throwErrorAt first "unsupported cde statement"

end Block

/-- Imperative kernel notation. The expected statement type selects the backend.
`let x := e` snapshots an expression with `letL`. For a continuation-taking operation,
`let x ← op` passes the rest of the block to `op` as `fun x => …`. -/
scoped syntax (name := cdeBlock) "cde" "{" (Lean.Parser.Term.doSeqIndent)? "}" : term

open Lean Elab Term in
@[term_elab cdeBlock] private def elabCdeBlock : TermElab := fun stx expectedType? => do
  let actions := stx[2].getOptional?.elim #[] fun seq => Parser.Term.getDoElems ⟨seq⟩
  let code ← liftMacroM <| Block.sequence actions.toList true
  pushScope
  try
    activateScoped `LeanGen.Cde.Block
    let term ← withSynthesize <| elabTerm code expectedType?
    Block.eraseHelpers (← instantiateMVars term)
  finally
    popScope

end LeanGen.Cde
