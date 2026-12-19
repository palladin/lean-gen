import LeanGen.VerifiedCCde.Preservation.For

/-! An initializer writes its fresh block in order. A later write cannot affect completed fields or rows. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

inductive Wrote (b lo : Nat) (f : Store) : Store → Prop where
  | start : Wrote b lo f f
  | write {g : Store} (prev : Wrote b lo f g) {off : Nat} (later : lo ≤ off) (bs : List AByte) :
    Wrote b lo f {g with mem := writeBytes g.mem b off bs}

abbrev Space (f : Store) (b off n al : Nat) :=
  ObjectAt f.mem b off n al (fun _ => True)

variable {b lo j n al off : Nat} {f g h : Store} {env : Cde.Dim.Env} {M : Session}
    {Γ : Atlas} {R : Relation env} {s : Context} {names : List String} {P : Assertion}
    {ρ : Cde.Region} {st : ρ.denoteIn env} {t : Cde.Ty} {x : t.denoteIn env} {w : World}
    {p : Place} {cut base : Nat}

theorem Wrote.trans (a : Wrote b lo f g) (d : Wrote b j g h) (le : lo ≤ j) :
    Wrote b lo f h := by
  induction d with
  | start => exact a
  | write _ later bs ih => exact ih.write (Nat.le_trans le later) bs

theorem Wrote.before (a : Wrote b lo f g) (le : j ≤ lo) : Wrote b j f g :=
  Wrote.start.trans a le

theorem Wrote.act (a : Wrote b lo f g) : g.act = f.act := by
  induction a with
  | start => rfl
  | write _ _ _ ih => exact ih

theorem Wrote.earlier (a : Wrote b lo f g) (before : p.off + n ≤ lo)
    (value : Contents env Γ w f.mem t x p n) : Contents env Γ w g.mem t x p n := by
  induction a with
  | start => exact value
  | write _ later _ ih => exact ih.disjoint (.inl (Nat.le_trans before later))

theorem Wrote.keeps (a : Wrote b lo f g) (fresh : ¬Protected base cut f b) :
    Keeps base cut f g := by
  refine ⟨by rw [a.act],by rw [a.act],fun _ _ => by rw [a.act],?_⟩
  intro d prot
  have ne : d ≠ b := by rintro rfl; exact fresh prot
  induction a with
  | start => rfl
  | write _ _ _ ih => exact (write_other ne).trans ih

theorem Wrote.fresh (a : Wrote b lo f g) (new : ¬Protected base cut f b) :
    ¬Protected base cut g b := by
  unfold Protected; rw [a.act]; exact new

theorem Wrote.space (a : Wrote b lo f g) (area : Space f b off n al) : Space g b off n al := by
  induction a with
  | start => exact area
  | @write _ _ pos _ bs ih =>
    obtain ⟨blk,get,rest⟩ := ih
    exact ⟨Mem.setBytes blk pos bs,by simp [writeBytes,get,Mem.update],rest⟩

theorem Wrote.post (a : Wrote b lo f g) (dom : Domain M Γ ρ R s names P)
    (priv : M.base ≤ b) (new : ¬Protected M.base s.locals.size f b)
    (pre : HoldsState env M Γ ρ P st f) : HoldsState env M Γ ρ P st g := by
  refine ⟨?_,dom.keep pre (a.keeps new)⟩
  induction a with
  | start => exact pre.1
  | write prev _ bs ih =>
    have work := dom.workspace.working _ ih
    have fresh := prev.fresh new
    exact dom.workspace.frame _ _ ih ⟨work.act.change ..,work.future.write priv _ bs⟩
      ⟨rfl,rfl,fun _ _ => rfl,fun _ keep => write_other (by rintro rfl; exact fresh keep)⟩
      (fun _ _ _ slot => slot.change ..)

theorem Space.within (a : Space f b off n al) : InBounds f.mem b (off+n) := by
  obtain ⟨blk,get,ok,_⟩ := a
  exact ⟨_,get,ok.2.1,by simp [VerifiedCC.C.Block.isObject,ok.2.2.1],ok.2.2.2.1⟩

theorem Space.part {pos sz align : Nat} (a : Space f b off n al)
    (len : 0 < sz) (width : pos+sz ≤ n) (valid : 0 < align) (div : align ∣ al)
    (multiple : align ∣ pos) : Space f b (off + pos) sz align := by
  obtain ⟨blk,get,⟨_,live,kind,le,dvd,_,vol⟩,base,_⟩ := a
  exact ⟨_,get,⟨by omega,live,kind,by omega,Nat.dvd_trans div dvd,valid,vol⟩,
    Nat.dvd_add (Nat.dvd_trans div base) multiple,trivial⟩

theorem Space.small (area : Space f b off n al) (act : Activation base f) : n < 2 ^ 64 := by
  obtain ⟨blk,get,ok,_⟩ := area
  obtain ⟨place,valid⟩ := act.memory.consistent
  have bound := (valid.1 b blk get).2.2.1.2.1
  have size := ok.2.2.2.1
  unfold Mem.addrBound at bound
  omega

end LeanGen.VerifiedCCde.Preservation
