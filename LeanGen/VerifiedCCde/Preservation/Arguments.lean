import LeanGen.Arguments
import LeanGen.Semantics.Proc
import LeanGen.VerifiedCCde.Preservation.Entry

/-! Specializing both interpretations to the same actual arguments. Every scalar
consumes one C parameter. Each array consumes a length and a pointer, and advances
the dimension environment exactly once. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open CdeTop (Param ProcArgs)
open CdeTop.Operations (Derives)
open Native (Actual actuals dimensions)
open LeanCFrontend.Ast (Expr QualType LocalVar)

abbrev Relation (env : Cde.Dim.Env) :=
  CdeTop.Operations.Relation (Semantics.kernelOperations env) target.toOperations

def empty (env : Cde.Dim.Env) : Relation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol _ _ _ _ := False

def formal (s : Context) (ty : QualType) (align : Nat) : LocalVar :=
  { name := s!"a{s.params.size}", type := ty, align, loc }

def pushParam (s : Context) (v : LocalVar) : Context :=
  { s with params := s.params.push { var := v, incoming := v.type } }

def pushArray (s : Context) (k : Cde.Scalar) : Context :=
  let n := formal s word 8
  let t := pushParam s n
  let u := pushParam t (formal t (ptr (scalar k)) 8)
  { u with dimensions := s.dimensions.push (read (varExpr n)) }

def paramExpr {t : Cde.Ty} (v : LocalVar) : Exp .empty t := ⟨pure (read (varExpr v))⟩

theorem scalar_parameter (s : Context) (k : Cde.Scalar) :
    let v := formal s (scalar k) (k.width / 8)
    parameter (scalar k) s = .ok (read (varExpr v), pushParam s v) := by
  cases k with
  | int i => cases i <;> rfl
  | f32 | f64 => rfl

inductive Formals (env : Cde.Dim.Env) :
    Relation env → Context → List Actual → Relation env → Context → Prop where
  | nil {R s} : Formals env R s [] R s
  | scalar {R S : Relation env} {s t : Context} {k : Cde.Scalar} {x : k.denote} {rest} :
    (let v := formal s (scalar k) (k.width / 8)
     Formals env (R.bind (σ := .empty) (t := .scalar k) (fun _ => .ok x) (paramExpr v))
       (pushParam s v) rest S t) →
    Formals env R s (.scalar k x :: rest) S t
  | array {R S : Relation env} {s t : Context} {k : Cde.Scalar} {xs : Array k.denote} {rest}
      (size : xs.size = env s.dimensions.size) :
    (let v := formal (pushParam s (formal s word 8)) (ptr (scalar k)) 8
     Formals env (R.bind (σ := .empty) (t := .array (.param s.dimensions.size) (.scalar k))
       (fun _ => .ok (xs.toVector.cast size)) (paramExpr v)) (pushArray s k) rest S t) →
    Formals env R s (.array k xs :: rest) S t

structure Entry (env : Cde.Dim.Env) (r : Cde.Scalar) (R : Relation env)
    (s : Context) (args : List Actual) (value : Except Semantics.Fault r.denote) (final : Context) :
    Prop where
  opened : ∃ (S : Relation env) (t : Context)
    (a : (Semantics.kernelOperations env).Stm .empty (.scalar r)) (b : Stm .empty (.scalar r)),
    Formals env R s args S t ∧ Derives S (.stm .empty (.scalar r)) a b ∧
    value = Semantics.executeWith env a ∧ b.run t = .ok ((), final)

theorem specialize {env : Cde.Dim.Env} {r : Cde.Scalar}
    (ps : List Param) (xs : ProcArgs ps) (initial : Array Nat) {s : Context}
    (dims : s.dimensions.size = initial.size)
    (sizes : ∀ i, env i = (ProcArgs.sizes ps xs initial)[i]?.getD 0)
    {R : Relation env} {a : (Semantics.kernelOperations env).Proc ps r}
    {b : Procedure ps r none} (h : Derives R (.proc ps r) a b)
    {final : Context} (built : b.run s = .ok ((), final)) :
    Entry env r R s (actuals ps xs) (Semantics.applyBody ps (a s.dimensions.size) xs) final := by
  induction ps generalizing s initial R with
  | nil => cases h with | procBody statement => exact ⟨_, _, _, _, .nil, statement, rfl, built⟩
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    rw [Semantics.applyBody_cons]
    unfold ProcArgs.sizes at sizes
    rw [ProcArgs.foldl_cons] at sizes
    cases p with
    | base k =>
      cases h with | argBase hint next =>
        let v := formal s (scalar k) (k.width / 8)
        rename_i f g
        have rest : (g (paramExpr v)).run (pushParam s v) = .ok ((), final) := by
          change (parameter (scalar k) s >>= fun x => (g ⟨pure x.1⟩).run x.2) = _ at built
          rw [scalar_parameter] at built
          exact built
        have tail := ih pair.2 initial (s := pushParam s v) dims sizes
          (next (x := fun _ => .ok pair.1) (y := paramExpr v)) rest
        obtain ⟨S, t, a, b, steps, rel, src, code⟩ := tail.opened
        exact ⟨S, t, a, b, .scalar steps, rel, src, code⟩
    | array k =>
      cases h with | argArray hint next =>
        let arr := pair.1
        have len : arr.size = env s.dimensions.size := by
          rw [sizes, dims]
          change arr.size = (ProcArgs.sizes ps pair.2 (initial.push arr.size))[initial.size]?.getD 0
          rw [Native.sizes_preserved ps pair.2 (initial.push arr.size) (Array.getElem?_push_size ..)]
          rfl
        let v := formal (pushParam s (formal s word 8)) (ptr (scalar k)) 8
        have inc : (pushArray s k).dimensions.size = s.dimensions.size + 1 := by simp [pushArray]
        have dim' : (pushArray s k).dimensions.size = (initial.push arr.size).size := by
          rw [inc, dims, Array.size_push]
        have tail := ih pair.2 (initial.push arr.size) dim' sizes
          (next (.param s.dimensions.size) (x := fun _ => .ok (arr.toVector.cast len))
            (y := paramExpr v)) built
        obtain ⟨S, t, a, b, steps, rel, src, code⟩ := tail.opened
        rw [Semantics.kernel_argArray (length := len), ← inc]
        exact ⟨S, t, a, b, .array len steps, rel, src, code⟩

/-- All standalone kernels, with arbitrarily many scalar and array arguments. -/
theorem kernel_entry {ps : List Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    {name : String} {u : Checked} (h : compileKernel name p = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      ∀ xs, Entry (dimensions ps xs) r (empty _) {} (actuals ps xs) (Semantics.evalKernel p xs) c := by
  obtain ⟨c, run, ast⟩ := compileKernel_body h
  refine ⟨c, ast, fun xs => ?_⟩
  exact specialize ps xs #[] (s := {}) rfl (fun _ => rfl)
    (p.construction _ _ (empty (dimensions ps xs))) run

abbrev bufferType (k : Cde.Scalar) := Cde.Ty.array (.param 0) (.scalar k)
abbrev bufferScope (k : Cde.Scalar) := Cde.Region.local (bufferType k) .empty

def bufferPtr (k : Cde.Scalar) : Exp (bufferScope k) (.ptr (bufferType k) (bufferScope k)) :=
  let v := formal (pushParam {} (formal {} word 8)) (ptr (scalar k)) 8
  ⟨pure (read (varExpr v))⟩

abbrev bufferEnv {α : Type} (xs : Array α) : Cde.Dim.Env :=
  fun i => if i = 0 then xs.size else 0

def bufferLocation (k : Cde.Scalar) (env : Cde.Dim.Env) :
    (Semantics.kernelOperations env).Exp (bufferScope k) (.ptr (bufferType k) (bufferScope k)) :=
  fun _ => .ok Cde.Location.fst

theorem mutable_entry {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r}
    {name : String} {u : Checked} (h : compileMutArray name p = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites ∧
      (p.body backend (.here (bufferPtr k))).run (pushArray {} k) = .ok ((), c) ∧
      ∀ xs : Array k.denote,
        let env := bufferEnv xs
        let a := p.body (Semantics.backendWith env) (.here (bufferLocation k env))
        Derives ((empty env).bind (bufferLocation k env) (bufferPtr k))
            (.stm (bufferScope k) (.scalar r)) a (p.body backend (.here (bufferPtr k))) ∧
          Semantics.runMutArray p xs =
            (a (xs.toVector, ())).map (fun (v, ys, _) => (v, ys.toArray)) := by
  obtain ⟨c, run, ast⟩ := compileMutArray_body h
  refine ⟨c, ast, ?_, fun _ => ⟨p.construction _ _ (empty _) _ _ _ _, rfl⟩⟩
  let scope : CdeTop.Link.Scope := { level := 1, arrays := 1 }
  change ((p.body top (.here (CdeTop.Link.bound 0 (bufferPtr k)))).lower scope).run
    (pushArray {} k) = _ at run
  unfold top at run
  rw [CdeTop.Link.lower_mutArrayBody] at run
  exact run

end LeanGen.VerifiedCCde.Preservation
