import LeanGen.VerifiedCCde.Preservation.Arguments

/-! Open the read-only parameters of a writable procedure first. Its last
parameter introduces the output block and the last dimension slot. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation

open CdeTop (Param ProcArgs ArrayScope)
open Native (Actual actuals)
open Cde (Dim)
open CdeTop.Operations (Writes Derives)
open Semantics (kernelOperations applyWritable)

abbrev outputLocation (env : Dim.Env) (k : Cde.Scalar) (n : Dim) :
    (kernelOperations env).Exp (ArrayScope k n) (.ptr (.array n (.scalar k)) (ArrayScope k n)) :=
  fun _ => .ok Cde.Location.fst

abbrev outputPtr (s : Context) (k : Cde.Scalar) :=
  let n := Dim.param s.dimensions.size
  let v := formal (pushParam s (formal s word 8)) (ptr (scalar k)) 8
  (⟨pure (read (varExpr v))⟩ :
    Exp (ArrayScope k n) (.ptr (.array n (.scalar k)) (ArrayScope k n)))

def WritableEntry (env : Dim.Env) (k r : Cde.Scalar) (R : Relation env)
    (s : Context) (args : List Actual) (ys : Array k.denote)
    (out : Except Semantics.Fault (r.denote × Array k.denote)) (final : Context) :=
  ∃ (S : Relation env) (t : Context), Formals env R s args S t ∧
    ∃ (size : ys.size = env t.dimensions.size),
    let n := Dim.param t.dimensions.size
    ∃ (a : (kernelOperations env).Stm (ArrayScope k n) (.scalar r))
      (b : Stm (ArrayScope k n) (.scalar r)),
      Derives (S.bind (outputLocation env k n) (outputPtr t k)) (.stm (ArrayScope k n) (.scalar r)) a b ∧
      out = (a (ys.toVector.cast size, ())).map (fun (v, zs, _) => (v, zs.toArray)) ∧
      b.run (pushArray t k) = .ok ((), final)

theorem openWritable {env : Dim.Env} {k r : Cde.Scalar}
    (ps : List Param) (xs : ProcArgs ps) (ys : Array k.denote) (initial : Array Nat) {s : Context}
    (dims : s.dimensions.size = initial.size)
    (sizes : ∀ i, env i = ((ProcArgs.sizes ps xs initial).push ys.size)[i]?.getD 0)
    {R : Relation env} {a : (kernelOperations env).Proc ps r (some k)}
    {b : Procedure ps r (some k)} (h : Writes R ps a b)
    {final : Context} (built : b.run s = .ok ((), final)) :
    WritableEntry env k r R s (actuals ps xs) ys (applyWritable ps (a s.dimensions.size) xs ys) final := by
  induction ps generalizing s initial R with
  | nil =>
    cases h with
    | output hint body =>
      rename_i f g
      have len : ys.size = env s.dimensions.size := by
        rw [sizes,dims]
        change ys.size = (initial.push ys.size)[initial.size]?.getD 0
        rw [Array.getElem?_push_size]; rfl
      let n := Dim.param s.dimensions.size
      refine ⟨_,s,.nil,len,@f n (.here (outputLocation env k n)),@g n (.here (outputPtr s k)),
        body n _ .here,?_,built⟩
      change (if h : ys.size = env s.dimensions.size then _ else _) = _
      rw [dite_eq_left len]
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    rw [applyWritable]
    unfold ProcArgs.sizes at sizes
    rw [ProcArgs.foldl_cons] at sizes
    cases p with
    | base j =>
      cases h with | scalar hint next =>
        let v := formal s (scalar j) (j.width / 8)
        rename_i f g
        have rest : (g (paramExpr v)).run (pushParam s v) = .ok ((), final) := by
          change (parameter (scalar j) s >>= fun x => (g ⟨pure x.1⟩).run x.2) = _ at built
          rw [scalar_parameter] at built
          exact built
        obtain ⟨S,t,steps,tail⟩ := ih pair.2 initial (s := pushParam s v) dims sizes
          (next (x := fun _ => .ok pair.1) (y := paramExpr v)) rest
        exact ⟨S,t,.scalar steps,tail⟩
    | array j =>
      cases h with | array hint next =>
        let arr := pair.1
        have len : arr.size = env s.dimensions.size := by
          rw [sizes,dims]
          let rest := ProcArgs.sizes ps pair.2 (initial.push arr.size)
          have atSlot : rest[initial.size]? = some arr.size :=
            Native.sizes_preserved ps pair.2 _ (Array.getElem?_push_size ..)
          change arr.size = (rest.push ys.size)[initial.size]?.getD 0
          obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atSlot
          rw [Array.getElem?_push_lt lt,eq]
          rfl
        let v := formal (pushParam s (formal s word 8)) (ptr (scalar j)) 8
        have inc : (pushArray s j).dimensions.size = s.dimensions.size + 1 := by simp [pushArray]
        have dim' : (pushArray s j).dimensions.size = (initial.push arr.size).size := by
          rw [inc, dims, Array.size_push]
        obtain ⟨S,t,steps,tail⟩ := ih pair.2 (initial.push arr.size) dim' sizes
          (next (.param s.dimensions.size) (x := fun _ => .ok (arr.toVector.cast len))
            (y := paramExpr v)) built
        refine ⟨S,t,.array len steps,?_⟩
        dsimp only
        rw [dite_eq_left len,← inc]
        exact tail

end LeanGen.VerifiedCCde.Preservation
