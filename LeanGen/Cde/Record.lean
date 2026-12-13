import Lean.Elab.Term
import LeanGen.Cde

/-! Record declarations describe object storage. Field selection is resolved during
elaboration, so the generated kernel contains no string lookup. -/

set_option autoImplicit false

namespace LeanGen.Cde

open Lean

/-- Declare a record in the object type universe and a typed path for each field. -/
scoped syntax "cde_struct " ident " where " many1Indent(ppLine ident " : " term) : command

private def fieldPath {m : Type → Type} [Monad m] [MonadQuotation m] (index : Nat) : m Term := do
  let mut path ← `(Cde.Field.here)
  for _ in [:index] do path ← `(Cde.Field.there $path)
  pure path

macro_rules
  | `(cde_struct $name:ident where $[$fields:ident : $tys:term]*) => do
    let mut keys := #[]
    let mut entries := #[]
    let mut paths := #[]
    for field in fields, ty in tys, i in [:fields.size] do
      let key := field.getId.eraseMacroScopes
      unless key.isAtomic do Macro.throwErrorAt field "expected a field name"
      if keys.contains key then Macro.throwErrorAt field s!"duplicate field '{key}'"
      keys := keys.push key
      let str := Syntax.mkStrLit key.toString
      entries := entries.push (← `(($str, $ty)))
      let id := mkIdentFrom field (name.getId ++ key.appendAfter "Field")
      paths := paths.push (← `(def $id : Cde.Field $name $ty := $(← fieldPath i)))
    let decl ← `(abbrev $name : Cde.Ty := Cde.Ty.record [$entries,*])
    let valid ← `(example : Cde.IsBase $name := by infer_instance)
    pure (mkNullNode (#[decl.raw, valid.raw] ++ paths.map (·.raw)))

namespace Block

/-- Read the shape from the type itself, including through user abbreviations. -/
partial def recordFields (ty : Expr) : MetaM (Array (String × Expr)) := do
  let ty ← Meta.whnf ty
  unless ty.isAppOfArity ``Ty.member 3 do return #[]
  let args := ty.getAppArgs
  let .lit (.strVal name) ← Meta.whnf args[0]!
    | throwError "expected a static record field name"
  return #[(name, args[1]!)] ++ (← recordFields args[2]!)

scoped syntax (name := blockRef) "cdeRef%(" ident ")" : term

open Elab Term in
@[term_elab blockRef] private def elabRef : TermElab := fun stx expectedType? => do
  let id := stx[1]
  let plain := elabTerm id expectedType?
  let view := extractMacroScopes id.getId
  let root :: rest := view.name.components | return ← plain
  if rest.isEmpty then return ← plain
  let binder := { view with name := root }.review
  let some localDecl := (← getLCtx).findFromUserName? binder | return ← plain
  let some place ← Meta.whnfUntil localDecl.type ``Place | return ← plain
  let mut ty := place.appArg!
  let mut expr : Term := ⟨.ident id.getHeadInfo root.toString.toRawSubstring binder []⟩
  for key in rest do
    let fields ← recordFields ty
    if fields.isEmpty then return ← plain
    let some i := fields.findIdx? (fun p => p.1 == key.toString)
      | throwErrorAt id "unknown field '{key}' in {ty}"
    ty := fields[i]!.2
    expr ← `(Cde.field _ $expr $(← fieldPath i))
  elabTerm expr expectedType?

end Block
end LeanGen.Cde
