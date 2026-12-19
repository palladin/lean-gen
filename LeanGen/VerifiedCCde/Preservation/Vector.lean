import LeanGen.VerifiedCCde.Preservation.Empty

/-! Read-only scalar slices, including interior rows of a larger allocation.
The offset is in bytes and the dimension in elements. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {n i base : Nat} {e a idx : Expr} {s t : Context}
    {k : Cde.Scalar} {xs : Array k.denote} {P : Assertion}

def Slice (w : World) (k : Cde.Scalar) (n : Nat) : ValueRel (Vector k.denote n) :=
  fun f a xs => ∃ data off, PointerValue w f a k data off ∧ f.mem.isAlive data ∧
    ∀ j : Fin n, ∃ z, Represents k xs[j] z ∧
      Encoded f.mem data (off + j.val * bytes k) (.int (bytes k) false) (bytes k) (.int z)

theorem ArrayInput.slice {b : Nat} (h : ArrayInput f i k xs b) (lp : LP64 w) (size : xs.size = n) :
    Slice w k n f (read (varExpr (arrayVar (i+1) k))) (xs.toVector.cast size) := by
  subst n
  refine ⟨b, 0, h.2.2.1.value lp, ?_, ?_⟩
  · obtain ⟨_,blk,hb,live,_⟩ := h.2.2.2
    exact ⟨blk,hb,live⟩
  intro j
  obtain ⟨z, rep, enc⟩ := h.2.2.2.atIndex j.val j.isLt
  rw [Nat.zero_add]
  exact ⟨z, rep, enc⟩

theorem Slice.get {v : Vector k.denote n} (lp : LP64 w) (h : Slice w k n f a v)
    {j : Fin n} (index : SizeValue w f idx j.val) :
    ScalarValue w f (read (elementLval a idx k)) k v[j] := by
  obtain ⟨_, _, ptr, _, cell⟩ := h
  obtain ⟨_, rep, enc⟩ := cell j
  exact ptr.element lp index rep enc

theorem ofExcept_ok {α : Type} {val : Except String α} {x : α}
    (h : (ofExcept val : Build α) s = .ok (x,t)) : s = t ∧ val = .ok x := by
  cases val with
  | error err => contradiction
  | ok v =>
    obtain ⟨rfl,rfl⟩ := pure_ok (a := v) h
    exact ⟨rfl,rfl⟩

theorem sizeof_ok (ty : QualType) (h : sizeof ty s = .ok (n,t)) : s = t := by
  have get_s : (get : Build Context) s = .ok (s,s) := rfl
  simp only [sizeof, StateT.bind, bind, get_s, Except.bind] at h
  cases hh : LeanCFrontend.Check.sizeOfTy .x86_64_linux (program #[] s.composites) ty.ty <;>
    simp only [hh] at h <;> cases h
  rfl

theorem element_context (h : element a idx s = .ok (e,t)) : s = t := by
  unfold element at h
  cases ty : a.ty.ty <;> simp only [ty] at h <;> try contradiction
  · obtain ⟨z, _, size, ret⟩ := bind_ok h
    exact (sizeof_ok _ size).trans (pure_ok ret).2

theorem arrayElement_context {ty : Cde.Ty}
    (h : arrayElement ty a idx s = .ok (e,t)) : s = t := by
  unfold arrayElement at h
  obtain ⟨_, _, val, ret⟩ := bind_ok h
  exact (ofExcept_ok val).1.trans (element_context ret)

theorem load_context {ty : Cde.Ty} (h : load ty a s = .ok (e,t)) : s = t := by
  unfold load at h
  split at h
  all_goals first
    | exact (pure_ok h).2
    | obtain ⟨_, _, val, ret⟩ := bind_ok h
      exact (ofExcept_ok val).1.trans (pure_ok ret).2

theorem Rule.arrayGet {env : Cde.Dim.Env} {ρ : Cde.Region} {st : ρ.denoteIn env}
    {dim : Cde.Dim} {x : (Source env).Exp ρ (.array dim (.scalar k))}
    {a : Exp ρ (.array dim (.scalar k))}
    {i : (Source env).Exp ρ (.fin dim)} {b : Exp ρ (.fin dim)}
    (lp : LP64 w) (l : Rule w base P s (x st) a.run (Slice w k (dim.eval env)))
    (r : FiniteIndex w base P s st i b) :
    Numeric w base P s st ((Source env).arrayGet' x i) (backend.arrayGet' a b) := by
  intro o t e vis ok
  change (do load (.scalar k) (← arrayElement (.scalar k) (← a.run) (← b.run)) : Build Expr) o = _ at ok
  obtain ⟨arr, m, first, rest⟩ := bind_ok ok
  obtain ⟨idx, d, second, rest⟩ := bind_ok rest
  obtain ⟨p, _, ptr, ld⟩ := bind_ok rest
  cases arrayElement_context ptr
  cases load_context ld
  obtain ⟨left, ha⟩ := l vis first
  obtain ⟨right, hb⟩ := r (vis.advance left) second
  refine ⟨left.trans right, fun res =>
    (ha (res.left right)).pair (hb (res.right left)) (fun v j => v[j]) ?_⟩
  intro f v j view fin
  obtain ⟨_, _, pointer, cell⟩ := view
  rw [scalarElement_ok pointer.type] at ptr
  cases ptr
  rw [scalarLoad_ok pointer.type] at ld
  cases ld
  exact Slice.get lp ⟨_, _, pointer, cell⟩ fin

end LeanGen.VerifiedCCde.Preservation
