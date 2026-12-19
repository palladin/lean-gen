import LeanGen.VerifiedCCde.Preservation.Binding
import LeanGen.VerifiedCCde.Preservation.Kernel

/-! A function boundary with one writable scalar. The input is copied into a
fresh block and the input cell is preserved, independently of loop behavior. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C

abbrev LocalBody (k r : Cde.Scalar) :=
  (C : Cde) → C.Local (.local (.scalar k) .empty) (.scalar k) →
    C.Stm (.local (.scalar k) .empty) (.scalar r)

variable {k r : Cde.Scalar}

def withCopy (fn : LocalBody k r) (C : CdeTop.Operations) : C.Proc [.base k] r :=
  C.argBase "x" fun x => C.procBody (C.withLocal x (fn C))

def localSource (fn : LocalBody k r) (env : Cde.Dim.Env) :=
  fn (Source env) (.here (fun _ => .ok Cde.Location.fst))

def localTarget (fn : LocalBody k r) (p : Expr) :=
  (fn backend (.here ⟨pure p⟩)).run

abbrev cellOf (k : Cde.Scalar) := scalarLocal (singleArg k) k

/-- Body agreement under a stable outer invariant, valid for any fresh block. -/
def LocalBody.Preserves (fn : LocalBody k r) : Prop :=
  ∀ (env : Cde.Dim.Env) (w : World), LP64 w → ∀ (P : Invariant Unit) b, Stable P b →
    let inner := extended w P (cellOf k) b k
    Fragment w inner (localSource fn env) (localTarget fn (address (varExpr (cellOf k))))
      (returned r inner)

theorem local_eval {p : CdeTop.Kernel [.base k] r} {fn : LocalBody k r}
    (form : p.build = withCopy fn) (x : k.denote) :
    Semantics.evalKernel p x =
      (localSource fn (Native.dimensions [.base k] x) (x, ())).map Prod.fst := by
  let env := Native.dimensions [.base k] x
  change p.build (Semantics.kernelOperations env) 0 x = _
  rw [form]
  change ((do
    let (a, _, rest) ← localSource fn env (x, ())
    pure (a, rest)) : Except Semantics.Fault _).map Prod.fst = _
  cases localSource fn env (x, ()) <;> rfl

theorem LocalBody.Preserves.compileKernel {p : CdeTop.Kernel [.base k] r}
    {fn : LocalBody k r} (proof : fn.Preserves) (form : p.build = withCopy fn)
    {name : String} {u : Checked} (compiled : VerifiedCCde.compileKernel name p = .ok u) :
    ∃ c, (p target).run {} = .ok ((), c) ∧
      u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ (x : k.denote) (E : EnvSpec) (f : Store),
        f.act.body = functionBody c → Input f 0 k x →
        f.act.locals (scalarAt 0 k).name ≠ some f.mem.next →
        f.act.localVar (cellOf k).name = some (cellOf k) → Room f (cellOf k) k →
        BodyRuns ⟨u.source, E⟩ (functionBody c) f (Semantics.evalKernel p x) r id
          (fun _ d => Input d 0 k x) := by
  obtain ⟨c, built, tree⟩ := compileKernel_body compiled
  refine ⟨c, built, tree, ?_⟩
  intro x E f _ input old decl room
  change (p.build target.toOperations).run {} = _ at built
  rw [form] at built
  change (parameter (scalar k) {} >>= fun pair =>
    bindRef (pure pair.1) (localTarget fn) pair.2) = _ at built
  rw [scalar_parameter] at built
  rw [local_eval form x]
  have lp : LP64 ⟨u.source, E⟩ := rfl
  exact singleLocal_body lp rfl (operand := read (varExpr (scalarAt 0 k)))
    (next := localTarget fn) built input old decl room x
    (fun _ h => h.value lp) (proof _ _ lp _ _ unaryFrame.stable)

end LeanGen.VerifiedCCde.Preservation
