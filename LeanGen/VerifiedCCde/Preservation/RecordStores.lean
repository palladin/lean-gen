import LeanGen.VerifiedCCde.Preservation.RecordLayout

/-! Initialize a record in declaration order. The layout proof keeps nested field writes disjoint. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Field)
open Storage

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {cut : Nat} {f g : Store}
    {t : Ty} {x : t.denoteIn env} {i start b off al sz id : Nat}
    {root : QualType} {wrap : Path → Path} {fields : Fields} {parts : Parts t}
    {xs : List ObjectInit} {obj : ObjectInit}

def FieldsAt (env : Dim.Env) (M : Session) (Γ : Atlas) (t : Ty) (x : t.denoteIn env)
    (b off : Nat) (parts : Parts t) : Assertion :=
  fun h => ∀ {u : Ty} (sel : Field t u),
    Contents env Γ M.world h.mem u (fieldValue sel x)
      ⟨b,off+(parts sel).member.offset,(parts sel).member.type⟩ (parts sel).width

theorem Arranged.write (arr : Arranged env M Γ cut f t x xs i start fields (@parts))
    (keep : Keeps M.base cut f g) (new : ¬Protected M.base cut g b)
    (unit : M.world.program.comps g.act.unit = Γ.layouts)
    (space : Space g b off sz al) (small : sz < 2 ^ 64)
    (path : PathMap Γ.layouts root (qual (.composite id)) off wrap)
    (fits : fields.extent ≤ sz) (aligned : fields.align ∣ al)
    (get : ∀ j mb, fields.members[j]? = some mb → memberOf Γ.layouts id (i+j) = some mb) :
    Writes M.world g b (off+start) root (embed wrap (recordStores id i xs))
      (FieldsAt env M Γ t x b off parts) := by
  induction arr generalizing g with
  | nil => exact Writes.empty (by intro u sel; cases sel)
  | @cons name t rest x xs a as d i start tail parts shape leaf head fields ih =>
    let pos := roundUp start d.align
    let mb := memberAt a.ty i start d.align
    change max d.align tail.align ∣ al at aligned
    change tail.extent ≤ sz at fits
    have le : pos + d.size ≤ sz := Nat.le_trans fields.extent fits
    have headAlign := Nat.dvd_trans (shape.natural.div (shape.natural.max fields.align)
      (Nat.le_max_left ..)) aligned
    have tailAlign := Nat.dvd_trans (fields.align.div (shape.natural.max fields.align)
      (Nat.le_max_right ..)) aligned
    have field : memberOf Γ.layouts id i = some mb := get 0 _ rfl
    have here : PathMap Γ.layouts root a.ty (off+pos) (fun p => wrap (.member id i :: p)) :=
      path.member field rfl
    have first := head keep new unit (space.part shape.pos le shape.natural.pos headAlign roundUp_div)
      (by omega) here
    rw [recordStores,embed_append,embed_embed]
    apply (first.map (Nat.add_le_add_left (roundUp_ge shape.natural.pos) off)
      (fun h _ value => value)).append (j := off+(pos+d.size)) (by
        have large : start ≤ pos := roundUp_ge shape.natural.pos
        omega)
    intro h done val
    have restWrites := ih (g := h) (keep.trans (done.keeps new)) (done.fresh new)
      (by rw [done.act]; exact unit) (done.space space) fits tailAlign (by
        intro j mb getMb
        rw [show i+1+j = i+(j+1) by omega]
        exact get (j+1) mb getMb)
    refine restWrites.map (Nat.le_refl _) ?_
    intro z later cells u sel
    cases sel with
    | here =>
      have here := later.earlier (by simp [pos,Nat.add_assoc]) val
      rw [← leaf] at here
      exact here
    | there sel =>
      change Contents env Γ M.world z.mem u (fieldValue (Field.there sel) (x,xs)) _ _
      unfold fieldValue
      rw [Semantics.fieldLocation,field_get]
      exact cells sel

theorem Prepared.record {name : String} {rest : Ty} {s u : Context}
    {v : (Ty.member name t rest).denoteIn env}
    (members : Members env M Γ cut f (.member name t rest) v xs)
    (built : recordInit xs s = .ok (obj,u))
    (le : List.IsPrefix u.composites.toList Γ.layouts.toList) :
    Prepared (env := env) M Γ cut f (.member name t rest) v obj := by
  obtain ⟨fields,ok,rfl,rfl⟩ := recordInit_ok built
  have regs := layout_registered s.composites fields.record
  obtain ⟨parts,arr⟩ := members.arrange (regs.1.trans le) ok
  have get := layout_lookup le regs.2
  have desc := arr.describe get
  refine ⟨?_,_,arr.schema get,?_⟩
  · cases members with
    | cons _ value _ => simp [recordStores,embed,value.1]
  intro g b off root wrap keep new unit area small path
  have work := arr.write keep new unit area small path (roundUp_ge arr.align.pos) (Nat.dvd_refl _) (by
    intro j mb found
    unfold memberOf
    rw [get]
    simpa [Fields.record] using found)
  exact work.map (Nat.le_refl _) fun _ wrote cells =>
    .record rfl desc (wrote.space area).within (fun sel => cells sel)

end LeanGen.VerifiedCCde.Preservation
