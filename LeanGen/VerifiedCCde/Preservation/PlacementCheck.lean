import LeanGen.VerifiedCCde.Preservation.Growth

/-! Derive placement and allocation of a block of arbitrary Cde locals from
the target layout check, including fixed arrays and records. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep
variable {w : World} {root f : Store} {base lo hi : Nat} {s t u : Context}
    {v : LocalVar} {names : List String} {cs : Array Composite}

theorem checked_locals {fs : Array Function} {program : Checked}
    (h : compile fs = .ok program) {fn : FunctionDecl} {body : FunctionBody}
    (mem : fn ∈ program.ast.functions) (eq : fn.body = some body) :
    ∀ x ∈ body.locals, localFits program.ast.composites x := by
  have fit := Array.all_eq_true_iff_forall_mem.mp (compiled_output h).2 fn mem
  rw [eq] at fit
  exact Array.all_eq_true_iff_forall_mem.mp fit

theorem entry_fits {fs : Array Function} {program : Checked} {name : String} {ty : QualType}
    (h : compile fs = .ok program)
    (ast : program.ast = VerifiedCCde.program (t.imports.push (entry name ty t)) t.composites) :
    ∀ v ∈ t.locals, localFits t.composites v := by
  have mem : entry name ty t ∈ program.ast.functions := by rw [ast]; simp [VerifiedCCde.program]
  have fit := checked_locals (body := functionBody t) h mem rfl
  rw [ast] at fit
  exact fit

theorem fits_layout (lp : LP64 w) (ok : localFits (w.program.comps f.act.unit) v) :
    ∃ n, objSize w.program.target (w.program.comps f.act.unit) v.type.ty = some n ∧
      let al := localAlign w.program.target (w.program.comps f.act.unit) v
      0 < n ∧ 0 < al ∧ al+n ≤ Mem.addrBound ∧
      volRanges w.program.target (w.program.comps f.act.unit) n v.type = [] ∧ localKind v.type = .object true := by
  rw [show w.program.target = .x86_64_linux from lp]
  unfold localFits at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i n get
    obtain ⟨pos,al,fit,vol,kind⟩ := of_decide_eq_true ok
    exact ⟨n,get,pos,al,fit,vol,by simp [localKind,kind]⟩

def LayoutsFit (root : Store) (w : World) (u : Context) :=
  ∀ v ∈ u.locals, localFits (w.program.comps root.act.unit) v

def Declared (w : World) (root : Store) (names : List String) : Prop :=
  ∀ id ∈ names, ∃ v, v.name = id ∧ root.act.localVar v.name = some v ∧
    localFits (w.program.comps root.act.unit) v

theorem LayoutsFit.restrict (ok : LayoutsFit root w u)
    (pref : List.IsPrefix t.locals.toList u.locals.toList) : LayoutsFit root w t := by
  intro v mem
  exact ok _ (Array.mem_toList_iff.mp (pref.mem (Array.mem_toList_iff.mpr mem)))

theorem Growth.declared (h : Growth (inner s) t) (table : Table root t)
    (fit : LayoutsFit root w t) : Declared w root t.block.names.toList := by
  intro id mem
  obtain ⟨i,_,lt,rfl⟩ := h.captured.fresh _ mem
  have get := Array.getElem?_eq_getElem lt
  exact ⟨_,(table i _ get).1,(table i _ get).2,fit _ (Array.getElem_mem lt)⟩

theorem Declared.allocate (h : Declared w root names) (lp : LP64 w) (work : Working w base root f)
    (grow : NewNames lo hi names) :
    ∃ a m bs, AllocLocals w.program f.act f.mem names a m bs ∧
      let g : Store := ⟨a,m,f.log⟩
      Working w base root g ∧ Keeps base lo f g ∧ Occupied w base g names bs ∧
      ∀ id, id ∉ names → ∀ b, Active w base f id b → Active w base g id b := by
  induction names generalizing f with
  | nil => exact ⟨_,_,_,.nil,work,.refl ..,.nil,fun _ _ _ a => a⟩
  | cons id rest ih =>
    obtain ⟨v,rfl,decl,plain⟩ := h id (by simp)
    obtain ⟨i,le,_,name⟩ := grow.fresh v.name (by simp)
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp grow.unique
    have lookup := work.declared decl
    rw [← work.future.unit] at plain
    obtain ⟨sz,sized,pos,al,fit,vol,kind⟩ := fits_layout (f := f) lp plain
    let align := localAlign w.program.target (w.program.comps f.act.unit) v
    let g := f.allocate v sz align
    have next : Working w base root g := ⟨work.act.alloc v al fit,work.future.allocate ..⟩
    obtain ⟨a,m,bs,alloc,post,keep,occ,protect⟩ := ih
      (fun x mem => h x (List.mem_cons_of_mem _ mem)) next
      ⟨nodup,fun x mem => grow.fresh x (List.mem_cons_of_mem _ mem)⟩
    have active : Active w base g v.name f.mem.next :=
      ⟨work.act.below,⟨_,update_self _ _ _,rfl⟩,v,rfl,by simp [g,Store.allocate,Act.bind],
        lookup,sz,sized,cellAt_alloc pos (Nat.le_refl _) (Nat.dvd_refl _) al⟩
    refine ⟨_,_,_,?_,post,(work.act.keeps name le _ _).trans keep,
      .cons (protect _ outside _ active) occ,?_⟩
    · refine .cons lookup sized ?_ ?_ <;> rw [vol,kind]
      · exact next.act.memory.consistent
      · exact alloc
    · intro x absent b old
      obtain ⟨ne,none⟩ := not_or.mp (mt List.mem_cons.mpr absent)
      refine protect x none b (old.frame rfl rfl ?_ (alloc_blocks_ne (Nat.ne_of_lt (work.act.bound old.bound))))
      simp [g,Store.allocate,Act.bind,ne]

end LeanGen.VerifiedCCde.Preservation
