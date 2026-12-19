import LeanGen.VerifiedCCde.Preservation.Fill

/-! Each row is initialized once at its linear offset. All previous rows remain readable, including rows of records. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Storage
open Cde (Ty Dim)

theorem embed_append (l : Path → Path) (xs ys : Stores) :
    embed l (xs ++ ys) = embed l xs ++ embed l ys := by simp [embed]

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {cut : Nat} {f g : Store}
    {t : Ty} {n start b off : Nat} {root ty : QualType}
    {rows : List ObjectInit} {d : Extent} {wrap : Path → Path}

def Row (env : Dim.Env) (M : Session) (Γ : Atlas) (t : Ty)
    (xs : Vector (t.denoteIn env) n) (b off : Nat) (d : Extent) (start : Nat) : Assertion :=
  fun h => ∀ j : Fin n, start ≤ j.val →
    Contents env Γ M.world h.mem t xs[j] ⟨b,off + j.val * d.size,d.leaf⟩ d.size

theorem rowWrites {xs : Vector (t.denoteIn env) n}
    (shape : Schema Γ t ty d) (len : start + rows.length = n)
    (each : ∀ i obj, rows[i]? = some obj → ∃ j : Fin n, j.val = start+i ∧
      obj.ty = ty ∧ Prepared (env := env) M Γ cut f t xs[j] obj)
    (keep : Keeps M.base cut f g) (new : ¬Protected M.base cut g b)
    (unit : M.world.program.comps g.act.unit = Γ.layouts)
    (space : Space g b off (n * d.size) d.align) (small : n * d.size < 2 ^ 64)
    (path : PathMap Γ.layouts root (arrayType ty n) off wrap) :
    Writes M.world g b (off + start*d.size) root (embed wrap (rowStores ty start rows))
      (Row env M Γ t xs b off d start) := by
  induction rows generalizing start g with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    apply Writes.empty
    intro j ge
    omega
  | cons obj rest ih =>
    rw [rowStores,embed_append,embed_embed]
    obtain ⟨j,eq,same,val⟩ := each 0 obj rfl
    simp only [Nat.add_zero] at eq
    have lt : start < n := eq ▸ j.isLt
    have room := Nat.mul_le_mul_right d.size lt
    rw [Nat.succ_mul] at room
    have fit := space.part shape.pos room shape.natural.pos (Nat.dvd_refl _)
      (Nat.dvd_trans shape.aligned (Nat.dvd_mul_left _ start))
    have projection := PathMap.row shape.flat shape.width path lt
    rw [← shape.bytes] at projection
    have ready := val.agree (same.symm ▸ shape)
    have first := ready (root := root) (wrap := wrap ∘ rowPath ty start) keep new unit fit (by omega) (by rw [same]; exact projection)
    apply first.append (j := off+(start+1)*d.size) (by rw [Nat.succ_mul]; omega)
    intro h wrote head
    have head' : Contents env Γ M.world h.mem t xs[j] ⟨b,off + start * d.size,d.leaf⟩ d.size := head
    have next := ih (g := h) (start := start+1) (by simp at len; omega) (by
      intro i obj get
      obtain ⟨idx,he,other⟩ := each (i+1) obj (by simpa using get)
      exact ⟨idx,by omega,other⟩) (keep.trans (wrote.keeps new))
      (wrote.fresh new) (by rw [wrote.act]; exact unit) (wrote.space space)
    refine next.map (Nat.le_refl _) ?_
    intro z later cells idx ge
    by_cases atStart : idx.val = start
    · have eqj : idx = j := Fin.ext (atStart.trans eq.symm)
      subst idx
      rw [eq]
      exact later.earlier (by simp [Nat.succ_mul,Nat.add_assoc]) head'
    · exact cells idx (by omega)

theorem arrayInit_ok {cells : Vector ObjectInit (n+1)} {obj : ObjectInit}
    (built : arrayInit cells = .ok obj) :
    (∀ i : Fin (n+1), cells[i].ty = cells[0].ty) ∧
      obj = ⟨arrayType cells[0].ty (n+1), rowStores cells[0].ty 0 cells.toArray.toList⟩ := by
  by_cases ok : cells.toArray.all (fun cell => decide (cell.ty = cells[0].ty)) = true
  · have all := Array.all_eq_true_iff_forall_mem.mp ok
    simp only [arrayInit,ok,↓reduceIte] at built
    cases built
    exact ⟨fun i => of_decide_eq_true (all _ (Array.getElem_mem (by simp))),rfl⟩
  · simp only [arrayInit,Bool.not_eq_true _ |>.mp ok] at built
    cases built

theorem Prepared.array {cells : Vector ObjectInit (n+1)} {obj : ObjectInit}
    {xs : Vector (t.denoteIn env) (n+1)}
    (built : arrayInit cells = .ok obj)
    (each : ∀ i : Fin (n+1), Prepared (env := env) M Γ cut f t xs[i] cells[i]) :
    Prepared (env := env) M Γ cut f (.array (.fixed (n+1)) t) xs obj := by
  obtain ⟨all,rfl⟩ := arrayInit_ok built
  obtain ⟨ne,d,shape,_⟩ := each 0
  refine ⟨?_,_,shape.rows (Nat.succ_pos n),?_⟩
  · have eq : cells.toArray.toList = cells[0] :: cells.toArray.toList.tail := by
      have haveCells : cells.toArray.toList ≠ [] :=
        List.ne_nil_of_length_pos (by simp)
      simpa [List.head_eq_getElem] using (List.cons_head_tail haveCells).symm
    change rowStores _ 0 cells.toArray.toList ≠ []
    rw [eq,rowStores]
    simp [embed]
    exact fun eq => (ne eq).elim
  intro g b off root wrap keep new unit space small path
  have work := rowWrites (start := 0) (rows := cells.toArray.toList) (xs := xs) shape
    (by simp) (by
      intro i x got
      rw [Array.getElem?_toList] at got
      obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp got
      subst x
      let j : Fin (n+1) := ⟨i,by simpa using lt⟩
      exact ⟨j,by simp [j],all j,each j⟩) keep new unit space small path
  refine work.map (by simp) ?_
  intro h wrote values
  have whole := (wrote.space space).within
  simp only [Extent.rows,shape.bytes] at small whole ⊢
  refine Contents.array (n := .fixed (n+1)) shape.step (shape.leaf.size.trans shape.width) shape.leaf
    shape.numeric ?_ whole ?_
  · have le := Nat.mul_le_mul_left ((n+1)*d.count) shape.positive
    rw [Nat.mul_one,Nat.mul_assoc] at le
    exact Nat.lt_of_le_of_lt le small
  · intro j
    simpa only [Place.row,Place.atOffset,shape.bytes,Nat.mul_assoc] using values j (Nat.zero_le _)

end LeanGen.VerifiedCCde.Preservation
