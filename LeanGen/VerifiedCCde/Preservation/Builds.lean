import LeanGen.VerifiedCCde.Preservation.Growth
import LeanGen.VerifiedCCde.Preservation.ObjectWrite

/-! Monotonicity of the primitive builders, including layout registration. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Storage
variable {s t : Context} {a b d : Expr} {x y : Build Expr} {p q : Build Unit}

theorem layout_registered (cs : Array Composite) (c : Composite) :
    List.IsPrefix cs.toList (recordTable cs c).toList ∧
    (recordTable cs c)[recordId cs c]? = some c := by
  unfold recordTable recordId
  have le := Array.findIdx_le_size (xs := cs) (p := fun d => decide (d = c))
  split
  · rename_i eq
    rw [beq_iff_eq.mp eq]
    exact ⟨⟨[c],by simp⟩,by simp⟩
  · rename_i ne
    have lt := Nat.lt_of_le_of_ne le (mt beq_iff_eq.mpr ne)
    refine ⟨List.prefix_refl _,?_⟩
    rw [Array.getElem?_eq_getElem lt]
    have h := (Array.findIdx_eq lt).mp rfl
    exact congrArg some (of_decide_eq_true h.1)

theorem recordInit_ok {fields : List ObjectInit} {obj : ObjectInit}
    (h : recordInit fields s = .ok (obj,t)) :
    ∃ r, layout s.composites 0 0 fields = .ok r ∧
      let id := recordId s.composites r.record
      obj = ⟨qual (.composite id), recordStores id 0 fields⟩ ∧
      t = {s with composites := recordTable s.composites r.record} := by
  unfold recordInit at h
  obtain ⟨_,_,first,rest⟩ := bind_ok h
  cases first
  obtain ⟨r,_,plan,last⟩ := bind_ok rest
  obtain ⟨rfl,ok⟩ := ofExcept_ok plan
  cases last
  exact ⟨r,ok,rfl,rfl⟩

namespace Builds

theorem finish (init : Init) : Builds init.finish := by
  cases init with
  | object => exact pure _
  | fields fields =>
    intro s obj t ok
    obtain ⟨r,_,_,rfl⟩ := recordInit_ok ok
    refine ⟨rfl,rfl,List.prefix_refl _,(layout_registered ..).1,List.prefix_refl _,
      fun _ h => h,.same rfl,?_⟩
    intro i le v get
    simp [Array.getElem?_eq_none le] at get

theorem dim (n : Cde.Dim) : Builds (dimension n) := by
  apply expr
  intro s t e ok
  cases n with
  | fixed => exact (fixed_ok ok).2.2
  | param i =>
    have get_s : (get : Build Context) s = .ok (s,s) := rfl
    simp only [dimension, StateT.bind, Bind.bind, get_s, Except.bind] at ok
    cases hx : s.dimensions[i]? <;> rw [hx] at ok <;> cases ok
    rfl

theorem ensure (a : Expr) : Builds (VerifiedCCde.ensure a) := by
  rintro _ ⟨⟩ _ ok
  exact (Extends.ensure ok).1.growth

theorem helper (name : String) (a b c : Expr) : Builds (VerifiedCCde.helper name a b c) :=
  by intro _ _ _ ok; exact (Extends.helper ok).1.growth

theorem floating (k : Cde.Scalar) (op : LeanGen.Runtime.FloatOp) (a b : Expr) :
    Builds (VerifiedCCde.floating k op a b) := by
  rw [floating_eq]
  exact (helper ..).bind fun _ => pure _

theorem convert (k l : Cde.Scalar) (a : Expr) : Builds (VerifiedCCde.convert k l a) := by
  unfold VerifiedCCde.convert
  split
  · exact pure _
  split
  · exact pure _
  exact (helper ..).bind fun _ => pure _

theorem bounded (mul : Bool) (x y z : Expr) (policy : Cde.SizeOverflow) :
    Builds (VerifiedCCde.bounded mul x y z policy) := by
  cases policy with
  | clamp => exact pure _
  | reject => exact (ensure _).bind fun _ => pure _

theorem choice (p : Expr) (left : Builds x) (right : Builds y) : Builds (choose p x y) := by
  intro s e t ok
  obtain ⟨a,b,d,m,l,r,_,_,shape⟩ := choose_ok ok
  have first := (left l).restore
  have second : Growth (restored s d) (restored s m) :=
    Growth.restore (s := restored s d) (t := m) (right r)
  have both := first.trans second
  rcases shape with ⟨_,_,_,rfl⟩ | ⟨al,_,_,rfl⟩
  · exact both
  · let v := localVar m a.ty al false
    exact (both.trans (Growth.declare (s := restored s m) (v := v) rfl #[])).trans
      (Extends.emit (stmt := pick v p a b d m) rfl).growth

theorem store (t : Cde.Ty) (a b : Expr) : Builds (storeValue t a b) := by
  rintro _ ⟨⟩ _ ok
  exact (Extends.emit (storeValue_ok ok).2).growth

theorem branch (a : Expr) (l : Builds p) (r : Builds q) :
    Builds (VerifiedCCde.branch a p q) :=
  l.capture.bind fun _ => r.capture.bind fun _ => emit _

theorem loop (test : Builds x) (body : Builds p) : Builds (VerifiedCCde.loop x p) := by
  unfold VerifiedCCde.loop
  refine test.capture.bind fun ⟨_,g⟩ => body.capture.bind fun ⟨_,step⟩ => ?_
  dsimp only
  split <;> exact emit _

theorem counted {body : Expr → Build Unit} (lo : Builds x) (hi : Builds y)
    (step : ∀ i, Builds (body i)) : Builds (VerifiedCCde.counted x y body) :=
  lo.bind fun _ => (declare ..).bind fun _ =>
    hi.bind fun _ => (snapshot _).bind fun _ =>
      ((step _).bind fun _ => emit _).capture.bind fun _ => emit _

end Builds

end LeanGen.VerifiedCCde.Preservation
