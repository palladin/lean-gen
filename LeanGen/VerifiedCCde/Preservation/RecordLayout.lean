import LeanGen.VerifiedCCde.Preservation.Rows

/-! Recover the declaration order, sizes and alignment of a record from its successful layout computation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Field FieldType)
open Storage

inductive Members (env : Dim.Env) (M : Session) (Γ : Atlas) (cut : Nat) (f : Store) :
    (t : Ty) → t.denoteIn env → List ObjectInit → Prop where
  | nil : Members env M Γ cut f .recordEnd () []
  | cons {name : String} {t rest : Ty} {x : t.denoteIn env} {xs : rest.denoteIn env}
      {a : ObjectInit} {as : List ObjectInit}
      (field : FieldType t) (head : Prepared (env := env) M Γ cut f t x a)
      (tail : Members env M Γ cut f rest xs as) :
    Members env M Γ cut f (.member name t rest) (x,xs) (a :: as)

def memberAt (ty : QualType) (i start al : Nat) : Member :=
  { name := some s!"m{i}", type := ty, offset := roundUp start al, align := al }

def prependPart {name : String} {t rest : Ty} (p : Part) (tail : Parts rest) :
    Parts (.member name t rest)
  | _, .here => p
  | _, .there sel => tail sel

def noParts : Parts .recordEnd := fun sel => nomatch sel

def putField (mb : Member) (tail : Fields) : Fields :=
  ⟨mb :: tail.members,tail.extent,max mb.align tail.align⟩

inductive Arranged (env : Dim.Env) (M : Session) (Γ : Atlas) (cut : Nat) (f : Store) :
    (t : Ty) → t.denoteIn env → List ObjectInit → Nat → Nat → Fields → Parts t → Prop where
  | nil {i start : Nat} :
    Arranged env M Γ cut f .recordEnd () [] i start ⟨[],start,1⟩ noParts
  | cons {name : String} {t rest : Ty} {x : t.denoteIn env} {xs : rest.denoteIn env}
      {a : ObjectInit} {as : List ObjectInit} {d : Extent} {i start : Nat}
      {tail : Fields} {parts : Parts rest}
      (shape : Schema Γ t a.ty d) (leaf : a.ty = d.leaf)
      (head : Fill (env := env) M Γ cut f t x a d)
      (fields : Arranged env M Γ cut f rest xs as (i+1) (roundUp start d.align+d.size) tail parts) :
    Arranged env M Γ cut f (.member name t rest) (x,xs) (a :: as) i start
      (putField (memberAt a.ty i start d.align) tail)
      (prependPart ⟨memberAt a.ty i start d.align,d.size⟩ parts)

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {cut : Nat} {f : Store}
    {t : Ty} {x : t.denoteIn env} {i start al n : Nat} {cs : Array Composite}
    {fields : Fields} {parts : Parts t} {a : ObjectInit} {xs : List ObjectInit}

theorem roundUp_ge (pos : 0 < al) : n ≤ roundUp n al := by
  have lt := Nat.mod_lt (n+al-1) pos
  have eq := Nat.mod_add_div (n+al-1) al
  unfold roundUp
  rw [Nat.mul_comm]
  omega

theorem roundUp_div : al ∣ roundUp n al := Nat.dvd_mul_left _ _

theorem layout_cons (ok : layout cs i start (a::xs) = .ok fields) :
    ∃ al n tail, frontAlign cs a.ty = some al ∧ leafSize cs a.ty = some n ∧
      layout cs (i+1) (roundUp start al + n) xs = .ok tail ∧
      fields = putField (memberAt a.ty i start al) tail := by
  rw [layout] at ok
  cases h : LeanCFrontend.Check.alignOfTy .x86_64_linux (program #[] cs) a.ty.ty with
  | none => rw [h] at ok; cases ok
  | some al =>
    rw [h] at ok
    cases get : LeanCFrontend.Check.sizeOfTy .x86_64_linux (program #[] cs) a.ty.ty with
    | none => rw [get] at ok; cases ok
    | some n =>
      rw [get] at ok
      cases eq : layout cs (i+1) (roundUp start al + n) xs with
      | error => simp [eq,bind,Except.bind] at ok
      | ok tail =>
        simp only [eq,bind,Except.bind] at ok
        cases ok
        exact ⟨_,_,_,h,get,eq,rfl⟩

theorem Members.arrange (members : Members env M Γ cut f t x xs)
    (le : List.IsPrefix cs.toList Γ.layouts.toList) (ok : layout cs i start xs = .ok fields) :
    ∃ parts, Arranged env M Γ cut f t x xs i start fields parts := by
  induction members generalizing i start fields with
  | nil => cases ok; exact ⟨_,.nil⟩
  | @cons name t rest x xs a as field head _ ih =>
    obtain ⟨_,d,shape,fill⟩ := head
    have same := (shape.member field).1
    obtain ⟨al,n,tail,align,size,plan,rfl⟩ := layout_cons ok
    rw [same] at align size
    have eq1 := shape.leaf.align_lookup le align
    have eq2 := shape.leaf.lookup le size
    rw [shape.align] at eq1
    rw [shape.leaf.size,shape.width] at eq2
    have bytes := shape.bytes
    rw [(shape.member field).2,Nat.one_mul] at bytes
    rw [← Option.some.inj eq1,← Option.some.inj eq2,← bytes] at plan
    rw [← Option.some.inj eq1]
    obtain ⟨ps,arr⟩ := ih plan
    exact ⟨_,.cons shape same fill arr⟩

theorem Arranged.align (arr : Arranged env M Γ cut f t x xs i start fields (@parts)) :
    NaturalAlign fields.align := by
  induction arr with
  | nil => exact .inl rfl
  | cons shape _ _ _ ih => exact shape.natural.max ih

theorem Arranged.extent (arr : Arranged env M Γ cut f t x xs i start fields (@parts)) :
    start ≤ fields.extent := by
  induction arr with
  | nil => exact Nat.le_refl _
  | cons shape _ _ _ ih =>
    exact Nat.le_trans (roundUp_ge shape.natural.pos) (Nat.le_trans (Nat.le_add_right ..) ih)

theorem Arranged.bounds (arr : Arranged env M Γ cut f t x xs i start fields (@parts))
    {u : Ty} (sel : Field t u) :
    start ≤ (parts sel).member.offset ∧ (parts sel).member.offset + (parts sel).width ≤ fields.extent ∧
      0 < (parts sel).width ∧ Leaf (parts sel).member.type ∧
      fields.members[sel.index]? = some (parts sel).member := by
  induction arr with
  | nil => cases sel
  | @cons _ _ _ _ _ _ _ _ _ beginAt _ _ shape same _ tail ih =>
    have le := roundUp_ge (n := beginAt) shape.natural.pos
    cases sel with
    | here => exact ⟨le,tail.extent,shape.pos,same.symm ▸ shape.leaf,rfl⟩
    | there sel =>
      obtain ⟨lo,hi,pos,leaf,get⟩ := ih sel
      exact ⟨Nat.le_trans le (Nat.le_trans (Nat.le_add_right ..) lo),
        hi,pos,leaf,get⟩

theorem Arranged.ordered (arr : Arranged env M Γ cut f t x xs i start fields (@parts))
    {u v : Ty} (a : Field t u) (b : Field t v) (lt : a.index < b.index) :
    (parts a).member.offset + (parts a).width ≤ (parts b).member.offset := by
  induction arr with
  | nil => cases a
  | cons _ _ _ tail ih =>
    cases b with
    | here => cases lt
    | there b =>
      cases a with
      | here => exact (tail.bounds b).1
      | there a => exact ih a b (Nat.lt_of_succ_lt_succ lt)

theorem Arranged.describe {id : Nat} (arr : Arranged env M Γ cut f t x xs 0 0 fields (@parts))
    (get : Γ.layouts[id]? = some fields.record) :
    Layout Γ t id fields.record.size parts := by
  have large : fields.extent ≤ fields.record.size := roundUp_ge arr.align.pos
  refine ⟨by simp [compSize,get,Fields.record],?_,?_,?_,?_,fun a b => arr.ordered a b⟩
  · intro u sel
    unfold memberOf
    rw [get]
    simpa [Fields.record] using (arr.bounds sel).2.2.2.2
  · exact fun sel => (arr.bounds sel).2.2.2.1
  · exact fun sel => (arr.bounds sel).2.2.2.1.plain
  · exact fun sel => Nat.le_trans (arr.bounds sel).2.1 large

theorem Arranged.schema {id : Nat} {name : String} {rest : Ty}
    {x : (Ty.member name t rest).denoteIn env} {parts : Parts (.member name t rest)}
    (arr : Arranged env M Γ cut f (.member name t rest) x xs 0 0 fields (@parts))
    (get : Γ.layouts[id]? = some fields.record) :
    Schema Γ (.member name t rest) (qual (.composite id))
      (.single (qual (.composite id)) fields.record.size fields.align) := by
  have desc := arr.describe get
  refine ⟨.one (.record id),.record id,rfl,by intros; contradiction,fun _ => ⟨rfl,rfl⟩,
    desc.size,?_,arr.align,?_,Nat.zero_lt_one,(Nat.one_mul _).symm,roundUp_div⟩
  · change compAlign Γ.layouts id = some fields.align
    simp [compAlign,get,Fields.record]
  · have le := desc.fits Field.here
    have pos := (arr.bounds Field.here).2.2.1
    change 0 < fields.record.size
    omega

end LeanGen.VerifiedCCde.Preservation
