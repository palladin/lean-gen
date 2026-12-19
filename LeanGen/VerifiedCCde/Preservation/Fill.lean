import LeanGen.VerifiedCCde.Preservation.Schema

/-! Execute an initializer list inside a surrounding object. The continuation sees the exact bytes of the initialized value. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Storage
open Cde (Ty Dim ByValue)

def Writes (w : World) (f : Store) (b off : Nat) (root : QualType) (stores : Stores)
    (Q : Assertion) : Prop :=
  ∀ ⦃α : Type⦄ ⦃out : Except Semantics.Fault α⦄ ⦃post : α → Config → Prop⦄
    (i : Nat) (rest : List InitStep) (k : Cont) (stk : List Frame),
    (∀ g, Wrote b off f g → Q g →
      Runs w out post (g.atStmt .null (.initRest b root rest k) stk)) →
    Runs w out post (f.atStmt .null (.initRest b root (steps i stores ++ rest) k) stk)

def Fill {env : Dim.Env} (M : Session) (Γ : Atlas) (cut : Nat) (f : Store)
    (t : Ty) (x : t.denoteIn env) (obj : ObjectInit) (d : Extent) : Prop :=
  ∀ ⦃g b off root wrap⦄, Keeps M.base cut f g → ¬Protected M.base cut g b →
    M.world.program.comps g.act.unit = Γ.layouts →
    Space g b off d.size d.align → d.size < 2 ^ 64 → PathMap Γ.layouts root obj.ty off wrap →
    Writes M.world g b off root (embed wrap obj.stores)
      (fun h => Contents env Γ M.world h.mem t x ⟨b,off,d.leaf⟩ d.size)

def Prepared {env : Dim.Env} (M : Session) (Γ : Atlas) (cut : Nat) (f : Store)
    (t : Ty) (x : t.denoteIn env) (obj : ObjectInit) : Prop :=
  obj.stores ≠ [] ∧ ∃ d, Schema Γ t obj.ty d ∧ Fill (env := env) M Γ cut f t x obj d

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {cut : Nat} {f g : Store}
    {t : Ty} {x : t.denoteIn env} {w : World} {b off j : Nat} {root : QualType}
    {xs ys : Stores} {P Q S : Assertion} {e : Expr} {obj : ObjectInit} {d : Extent}

theorem steps_append (i : Nat) (xs ys : Stores) :
    steps i (xs ++ ys) = steps i xs ++ steps (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [steps]
  | cons head _ ih =>
    cases head
    simp [steps,ih,Nat.add_comm,Nat.add_left_comm]

theorem embed_embed (l r : Path → Path) (xs : Stores) :
    embed l (embed r xs) = embed (l ∘ r) xs := by simp [embed,Function.comp_def]

theorem Writes.empty (p : P f) : Writes w f b off root [] P :=
  fun ⦃_ _ _⦄ _ _ _ _ next => next f .start p

theorem Writes.map (h : Writes w f b off root xs P) (le : j ≤ off)
    (post : ∀ g, Wrote b off f g → P g → Q g) : Writes w f b j root xs Q := by
  intro _ _ _ i rest k stk next
  exact h i rest k stk fun g changes pre => next g (changes.before le) (post g changes pre)

theorem Writes.append (h : Writes w f b off root xs P) (le : off ≤ j)
    (tail : ∀ g, Wrote b off f g → P g → Writes w g b j root ys Q) :
    Writes w f b off root (xs ++ ys) Q := by
  intro _ _ _ i rest k stk next
  rw [steps_append,List.append_assoc]
  refine h _ _ k stk ?_
  intro g first p
  exact tail g first p _ _ k stk fun last other q => next last (first.trans other le) q

theorem Prepared.agree (h : Prepared (env := env) M Γ cut f t x obj)
    (shape : Schema Γ t obj.ty d) : Fill (env := env) M Γ cut f t x obj d := by
  obtain ⟨_,_,plan,run⟩ := h
  cases shape.unique plan
  exact run

theorem Prepared.atom (plain : ByValue t)
    (val : ∀ g, Keeps M.base cut f g → MeaningOf env Γ M.world t g e x) :
    Prepared (env := env) M Γ cut f t x ⟨e.ty,[([],e)]⟩ := by
  obtain ⟨_,_,_,_,img,data,_⟩ := image_of_value M.lp plain (val f (.refl ..))
  have shape := img.schema M.lp data
  refine ⟨by simp,_,shape,?_⟩
  intro g b off root wrap keep _ unit area _ path
  obtain ⟨z,c,al,bytes,img',dt,enc,ev⟩ := image_of_value M.lp plain (val g keep)
  have size := shape.unique (img'.schema M.lp dt)
  change Extent.single _ _ _ = Extent.single _ _ _ at size
  simp only [Extent.single,Extent.mk.injEq,true_and] at size
  obtain ⟨width,align,_⟩ := size
  have cell : Writable g.mem b off c al := by
    simp only [Extent.single,width,align] at area
    exact area
  have get := path [] 0 _ img'.leaf rfl
  have sub : subobject M.world.program.target (M.world.program.comps g.act.unit)
      root (wrap []).toArray.toList = some (off,e.ty) := by
    rw [show M.world.program.target = .x86_64_linux from M.lp,unit,List.toList_toArray]
    exact get
  intro _ _ _ i rest k stk next
  refine cell.initialiseStep dt enc sub ?_ (ev.occurrence i) (next _ (.write .start (Nat.le_refl _) bytes) ?_)
  · rw [show M.world.program.target = .x86_64_linux from M.lp,unit] at sub ⊢
    exact no_bitfield sub
  · simp only [Extent.single,width]
    exact .atom img' dt (cell.written enc)

end LeanGen.VerifiedCCde.Preservation
