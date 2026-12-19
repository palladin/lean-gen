import LeanGen.VerifiedCCde.Preservation.Inputs

/-! Procedure rules for bodies that need no new declarations in the outer
block. The conclusion uses the actual parameter builder and the source's
curried application, starting with the same argument tuple. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open CdeTop (Param ProcArgs)
open VerifiedCC.C

abbrev parameters (args : List Native.Actual) : Invariant Unit := fun _ f => Inputs f 0 args

def ProcedureCode {env : Cde.Dim.Env} {ps : List Param} {r : Cde.Scalar}
    (w : World) (P : Invariant Unit) (s : Context) (xs : ProcArgs ps)
    (a : (Semantics.kernelOperations env).Proc ps r) (b : Procedure ps r none) : Prop :=
  ∀ c, b.run s = .ok ((), c) → c.block.names = s.block.names ∧
    ∃ code, Appends s c code ∧ Segment w P code
      (fun _ => (Semantics.applyBody ps (a s.dimensions.size) xs).map fun x => (x, ()))
      (returned r P)

variable {env : Cde.Dim.Env} {ps : List Param} {k r : Cde.Scalar}
    {w : World} {P : Invariant Unit} {s : Context}

theorem ProcedureCode.bodyAt {a : (Source env).Stm .empty (.scalar r)}
    {b : Stm .empty (.scalar r)} (h : ∀ c, b.run s = .ok ((), c) → c.block.names = s.block.names ∧
      ∃ code, Appends s c code ∧ Segment w P code a (returned r P)) :
    ProcedureCode (env := env) (ps := []) w P s ()
      ((Semantics.kernelOperations env).procBody a) (target.toOperations.procBody b) := by
  intro c ok
  obtain ⟨names, code, app, seg⟩ := h c ok
  refine ⟨names, code, app, ?_⟩
  have eq : (fun _ : Unit => ((a ()).map Prod.fst).map fun x => (x, ())) = a := by
    funext u
    cases u
    cases a () with
    | error err => rfl
    | ok pair => cases pair; rfl
  change Segment w P code (fun _ : Unit => ((a ()).map Prod.fst).map fun x => (x, ())) _
  rw [eq]; exact seg

theorem ProcedureCode.body {a : (Source env).Stm .empty (.scalar r)}
    {b : Stm .empty (.scalar r)} (h : Fragment w P a b.run (returned r P)) :
    ProcedureCode (env := env) (ps := []) w P s ()
      ((Semantics.kernelOperations env).procBody a) (target.toOperations.procBody b) :=
  bodyAt (a := a) (b := b) (h s)

theorem ProcedureCode.argBase {xs : ProcArgs (.base k :: ps)} {hint : String}
    {a : (Source env).Exp .empty (.scalar k) → (Semantics.kernelOperations env).Proc ps r}
    {b : Exp .empty (.scalar k) → Procedure ps r none}
    (h : let pair := ProcArgs.uncons (.base k) ps xs
         let v := scalarAt s.params.size k
         ProcedureCode (env := env) w P (pushParam s v) pair.2
           (a (fun _ => .ok pair.1)) (b (paramExpr v))) :
    ProcedureCode (env := env) w P s xs ((Semantics.kernelOperations env).argBase hint a)
      (target.toOperations.argBase hint b) := by
  intro c ok
  change (parameter (scalar k) s >>= fun x => (b ⟨pure x.1⟩).run x.2) = _ at ok
  rw [scalar_parameter] at ok
  rw [Semantics.applyBody_cons]
  exact h c ok

theorem ProcedureCode.argArray {xs : ProcArgs (.array k :: ps)} {hint : String}
    {a : {n : Cde.Dim} → (Source env).Exp .empty (.array n (.scalar k)) →
      (Semantics.kernelOperations env).Proc ps r}
    {b : {n : Cde.Dim} → Exp .empty (.array n (.scalar k)) → Procedure ps r none}
    (size : (ProcArgs.uncons (.array k) ps xs).1.size = env s.dimensions.size)
    (h : let pair := ProcArgs.uncons (.array k) ps xs
         let v := formal (pushParam s (formal s word 8)) (ptr (scalar k)) 8
         ProcedureCode (env := env) w P (pushArray s k) pair.2
           (a (n := .param s.dimensions.size) (fun _ => .ok (pair.1.toVector.cast size)))
           (b (n := .param s.dimensions.size) (paramExpr v))) :
    ProcedureCode (env := env) w P s xs ((Semantics.kernelOperations env).argArray .read hint @a)
      (target.toOperations.argArray .read hint @b) := by
  intro c ok
  have inc : (pushArray s k).dimensions.size = s.dimensions.size + 1 := by simp [pushArray]
  rw [Semantics.applyBody_cons, Semantics.kernel_argArray (length := size), ← inc]
  exact h c ok

/-- Proof for a kernel, after opening its parameter binders. -/
def Proved {ps : List Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) : Prop :=
  ∀ (w : World), LP64 w → ∀ xs : ProcArgs ps,
    ProcedureCode (env := Native.dimensions ps xs) w (parameters (Native.actuals ps xs))
      {} xs (p.build (Semantics.kernelOperations (Native.dimensions ps xs))) (p target)

theorem ProcedureCode.runs {p : CdeTop.Kernel ps r} {c : Context} {xs : ProcArgs ps}
    (h : ProcedureCode (env := Native.dimensions ps xs) w P {} xs
      (p.build (Semantics.kernelOperations (Native.dimensions ps xs))) (p target))
    (built : (p target).run {} = .ok ((), c)) {f : Store} (pre : P () f)
    (keep : ∀ d, P () d → Inputs d 0 (Native.actuals ps xs)) :
    BodyRuns w (functionBody c) f (Semantics.evalKernel p xs) r id
      (fun _ d => Inputs d 0 (Native.actuals ps xs)) := by
  obtain ⟨names, code, app, seg⟩ := h c built
  have generated : c.block.statements.toList = code := app
  have alloc : AllocLocals w.program f.act f.mem c.block.names.toList f.act f.mem [] := by
    rw [names]; exact .nil
  change Segment w P code (fun _ => (Semantics.evalKernel p xs).map fun x => (x, ()))
    (returned r P) at seg
  rw [← generated] at seg
  have core := Segment.function (s := ()) (P := P) alloc pre seg Prod.fst id
    (fun _ d => Inputs d 0 (Native.actuals ps xs)) (fun _ d hp => ⟨rfl, keep d hp⟩)
  change BodyRuns w (functionBody c) f
    (((Semantics.evalKernel p xs).map fun x => (x, ())).map Prod.fst) _ _ _ at core
  cases hx : Semantics.evalKernel p xs <;> rw [hx] at core <;> exact core

theorem Proved.body {p : CdeTop.Kernel ps r} (h : Proved p) {c : Context}
    (built : (p target).run {} = .ok ((), c)) (target : LP64 w) (xs : ProcArgs ps)
    {f : Store} (args : Inputs f 0 (Native.actuals ps xs)) :
    BodyRuns w (functionBody c) f (Semantics.evalKernel p xs) r id
      (fun _ d => Inputs d 0 (Native.actuals ps xs)) :=
  (h w target xs).runs (p := p) built args (fun _ arg => arg)

end LeanGen.VerifiedCCde.Preservation
