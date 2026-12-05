import Lean.Parser.Do
import Lean.Elab.SyntheticMVars
import Lean.Meta.Transform
import LeanGen.CdeEx

/-! Scoped notation for tagless-final kernels. Enable with `open scoped LeanGen.Cde`.
The expected `B.Stm` selects the backend for a `cde { … }` block. -/

set_option autoImplicit false

namespace LeanGen.Cde

scoped instance (B : Cde) {σ α : Type} [n : CdeEx.Num B α] : Add (B.Exp σ α) where
  add := n.add

scoped instance (B : Cde) {σ α : Type} [n : CdeEx.Num B α] : Mul (B.Exp σ α) where
  mul := n.mul

scoped instance (B : Cde) {σ α : Type} [n : CdeEx.Num B α] : Sub (B.Exp σ α) where
  sub := n.sub

scoped instance (B : Cde) {σ α : Type} [n : CdeEx.Num B α] : Neg (B.Exp σ α) := ⟨n.neg⟩

scoped instance (B : Cde) [CdeEx B] {σ α : Type} [HasScalar α] : Div (B.Exp σ α) :=
  ⟨CdeEx.div B⟩

-- Base-only kernels reduce directly to the original word combinators.
scoped instance (B : Cde) {σ : Type} : Add (B.Exp σ UInt32) := ⟨B.add⟩
scoped instance (B : Cde) {σ : Type} : Sub (B.Exp σ UInt32) := ⟨B.sub⟩
scoped instance (B : Cde) {σ : Type} : Mul (B.Exp σ UInt32) := ⟨B.mul⟩

scoped infix:25 " += " => CdeEx.Num.addAssign inferInstance

namespace Block

/-- A path from a local's defining scope to the scope in which it is used. -/
private class Scope (outer inner : Type) where
  exp (B : Cde) {α : Type} : B.Exp outer α → B.Exp inner α
  loc (B : Cde) {α : Type} : B.Mut outer α → B.Mut inner α

private instance {σ : Type} : Scope σ σ := ⟨fun _ => id, fun _ => id⟩

private instance (priority := low) {σ τ β : Type} [s : Scope σ τ] : Scope σ (β × τ) :=
  ⟨fun B {_} x => B.weaken (s.exp B x), fun B {_} x => B.weakenMut (s.loc B x)⟩

-- Both endpoint types are known at each use. These coercions apply only inside a block.
scoped instance (B : Cde) {σ τ α : Type} [s : Scope σ τ] (x : B.Mut σ α) :
    CoeDep (B.Mut σ α) x (B.Exp τ α) := ⟨B.dref (s.loc B x)⟩

scoped instance (B : Cde) {σ τ β α : Type} [s : Scope σ τ] (x : B.Mut σ α) :
    CoeDep (B.Mut σ α) x (B.Mut (β × τ) α) := ⟨B.weakenMut (s.loc B x)⟩

scoped instance (B : Cde) {σ τ β α : Type} [s : Scope σ τ] (x : B.Exp σ α) :
    CoeDep (B.Exp σ α) x (B.Exp (β × τ) α) := ⟨B.weaken (s.exp B x)⟩

/-- The source determines the element type even for an unannotated local binding. -/
private class Value (B : Cde) (σ source : Type) (α : outParam Type) where
  read : source → B.Exp σ α

private instance (B : Cde) {σ τ α : Type} [s : Scope σ τ] : Value B τ (B.Mut σ α) α :=
  ⟨fun x => B.dref (s.loc B x)⟩

private instance (B : Cde) {σ τ α : Type} [s : Scope σ τ] : Value B τ (B.Exp σ α) α :=
  ⟨s.exp B⟩

private abbrev read (B : Cde) {σ source α : Type} [v : Value B σ source α] (x : source) : B.Exp σ α :=
  v.read x

private abbrev target (B : Cde) {σ τ α : Type} [s : Scope σ τ] (x : B.Mut σ α) : B.Mut τ α :=
  s.loc B x

scoped instance (B : Cde) {σ α : Type} [ops : CdeEx.Num B α] (n : Nat) [OfNat α n] :
    OfNat (B.Exp σ α) n := ⟨ops.lit (OfNat.ofNat n)⟩

scoped instance (B : Cde) {σ α : Type} [ops : CdeEx.Num B α] [OfScientific α] :
    OfScientific (B.Exp σ α) := ⟨fun m s e => ops.lit (OfScientific.ofScientific m s e)⟩

-- Every supported target can represent these index literals. Larger indices use B.index with a proof.
scoped instance (B : Cde) {σ : Type} (n : Nat) [NeZero (2^32 - n)] : OfNat (B.Exp σ Nat) n :=
  ⟨B.index n (Nat.lt_of_lt_of_le (Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero (NeZero.ne _)))
    USize.le_size)⟩

private class Accumulate (B : Cde) (α : Type) where
  update {σ : Type} : B.Mut σ α → B.Exp σ α → B.Stm σ Unit

private instance (priority := low) (B : Cde) {α : Type} [n : CdeEx.Num B α] : Accumulate B α :=
  ⟨n.addAssign⟩
private instance (B : Cde) : Accumulate B UInt32 := ⟨B.addAssign⟩

private class Comparison (B : Cde) (α : Type) where
  equal {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ Bool
  lt {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ Bool

private instance (B : Cde) {α : Type} [n : CdeEx.Num B α] : Comparison B α := ⟨n.equal, n.lt⟩
private instance (B : Cde) : Comparison B Nat := ⟨B.indexEq, B.indexLt⟩

open Lean Parser.Term

/-- Erase the notation's typeclass plumbing so ordinary proofs see the final combinators. -/
private def eraseHelpers (code : Expr) : MetaM Expr :=
  let helper := fun n => (`LeanGen.Cde.Block).isPrefixOf (privateToUserName n)
  let numeric := fun n => `LeanGen.CdeEx.Num |>.isPrefixOf n
  let transparent := fun n => helper n || numeric n || n == ``CdeEx.instNumUInt32 ||
    n == ``OfNat.ofNat || n == ``id
  Meta.withCanUnfoldPred (fun _ d => pure (transparent d.name)) <|
    Meta.transform code (pre := fun e => do
      let .const n _ := e.getAppFn | return .continue
      let literal := e.isAppOfArity ``OfNat.ofNat 3 && e.appArg!.getAppFn.constName?.any helper
      let word := numeric n && e.getAppArgs[2]?.any (·.isAppOf ``CdeEx.instNumUInt32)
      if helper n || literal || word then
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
  | `($x + $y) => `(CdeEx.Num.add (B := _) $(← value x) $(← value y))
  | `($x - $y) => `(CdeEx.Num.sub (B := _) $(← value x) $(← value y))
  | `($x * $y) => `(CdeEx.Num.mul (B := _) $(← value x) $(← value y))
  | `($x / $y) => `(CdeEx.div _ $(← value x) $(← value y))
  | `(- $x) => `(CdeEx.Num.neg (B := _) $(← value x))
  | `($x % $n:num) => `(Cde.modConst _ $(← value x) $n)
  | `($x == $y) => `(Comparison.equal (B := _) $(← value x) $(← value y))
  | `($x < $y) => `(Comparison.lt (B := _) $(← value x) $(← value y))
  | `($x > $y) => `(Comparison.lt (B := _) $(← value y) $(← value x))
  | `($x && $y) => `(Cde.and _ $(← value x) $(← value y))
  | `($x || $y) => `(Cde.or _ $(← value x) $(← value y))
  | `($xs[$i]) => `(Cde.arrayGet' _ $xs $(← value i))
  | `($x:ident) => `(read _ $x)
  | _ => arguments e

open Elab Term in
@[term_elab blockArg] private def elabArg : TermElab := fun stx expectedType? => do
  let arg : Term := ⟨stx[1]⟩
  if let some ty := expectedType? then
    if (← Meta.withReducible <| Meta.whnfUntil ty ``Cde.Exp).isSome then
      return ← elabTerm (← liftMacroM <| value arg) expectedType?
  elabTerm arg expectedType?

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
      `(Cde.newRef _ $(← initializer ty v) fun $x => $(← sequence rest mayReturn))
    | `(doElem| let $x:ident $[: $ty]? := $v) =>
      `(Cde.letL _ $(← initializer ty v) fun $x => $(← sequence rest mayReturn))
    | `(doElem| $x:ident := $v) => next (← `(Cde.assign _ (target _ $x) $(← value v)))
    | `(doElem| $x:ident += $v) => next (← `(Accumulate.update (target _ $x) $(← value v)))
    | `(doElem| for $x in $input do $loopBody) =>
      let loopBody ← body loopBody
      match input with
      | `([:$hi]) => next (← `(Cde.for_ _ (Cde.index _ 0) $(← value hi) fun $x => $loopBody))
      | `([$lo : $hi]) => next (← `(Cde.for_ _ $(← value lo) $(← value hi) fun $x => $loopBody))
      | _ => next (← `(Cde.forArray _ $input fun $x => $loopBody))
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

/-- Imperative kernel notation. Local bindings, loops, writes and reads elaborate directly to `Cde`.
The expected statement type selects the backend. -/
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
