import LeanGen.VerifiedCCde.Preservation.Storage

/-! Preservation for every Cde statement and initializer. Expression preservation is applied at each use with the current lexical environment. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives Form)
variable {env : Dim.Env} {R : Relation env}

def StatementCase (R : Relation env) :
    (q : Form) → q.denote (Semantics.kernelOperations env) → q.denote target.toOperations → Prop
  | .stm _ _, a, b => Statement R a b
  | .init _ _, a, b => Initial R a b
  | _, _, _ => True

set_option maxHeartbeats 850000 in
theorem statements {q : Form} {a b} (d : Derives R q a b) : StatementCase R q a b := by
  induction d with
  | unit => exact Statement.unit
  | seq a b first last => exact Statement.seq a b first last
  | if_ p l r _ yes no => exact Statement.branch p l r yes no
  | while_ p a _ body => exact Statement.whileLoop p a body
  | ret a _ => exact Statement.ret a
  | @store _ _ _ _ _ path _ _ _ _ lhs rhs _ _ => exact Statement.store path lhs rhs
  | @forFin _ _ n f g body ih => exact Statement.forFin (n := n) (f := f) (g := g) @body @ih
  | @for_ _ _ _ _ _ _ f g l r body _ _ ih =>
    exact Statement.for_ (f := f) (g := g) l r @body @ih
  | @letL _ _ _ _ _ _ _ f g arg body _ ih =>
    exact Statement.letL (f := f) (g := g) arg @body @ih
  | @newRef _ _ _ _ _ _ _ _ _ f g arg body _ ih =>
    exact Statement.newRef (f := f) (g := g) arg @body @ih
  | initValue a _ => exact Initial.value a
  | @initLast _ _ name _ _ _ _ _ arg => exact Initial.last (name := name) arg
  | @initCons _ _ name _ _ _ _ _ _ _ _ _ a b l r => exact Initial.cons (name := name) a b l r
  | @initArray _ _ t n a b all each =>
    exact Initial.array (a := a) (b := b) (t := t) (n := n) all each
  | @newStorage _ _ _ _ _ _ _ _ _ f g arg body start ih =>
    exact Statement.newStorage (f := f) (g := g) arg @body start @ih
  | _ => trivial

theorem statement_correct {ρ : Region} {t : Ty} {a b}
    (d : Derives R (.stm ρ t) a b) : Statement R a b := statements d

end LeanGen.VerifiedCCde.Preservation
