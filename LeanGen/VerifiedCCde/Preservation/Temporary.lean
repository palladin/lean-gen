import LeanGen.VerifiedCCde.Preservation.Evaluation
import LeanGen.VerifiedCCde.Preservation.StoreValue
import LeanGen.VerifiedCCde.Preservation.Allocation

/-! Typed temporary cells. A reset can either leave the old bytes in
place or mark them indeterminate. A subsequent assignment replaces the whole
object, and the result is stable under changes to later temporaries. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

structure DataType (w : World) (ty : QualType) (c : Chunk) (al : Nat) : Prop where
  kind : (∃ i, ty.ty = .int i) ∨ ∃ t, ty.ty = .pointer t
  plain : ty.quals.volatile = false
  access : accessOf w.program.target ty = some (c, al)

def Store.replace (f : Store) (b : Nat) (bs : List AByte) : Store :=
  { f with mem := writeBytes f.mem b 0 bs }

structure Automatic (w : World) (f : Store) (v : LocalVar) (b : Nat) : Prop where
  bound : f.act.locals v.name = some b
  declared : f.act.localVar v.name = some v
  basic : holdsComp v.type.ty = false
  sized : ∃ n, objSize w.program.target (w.program.comps f.act.unit) v.type.ty = some n
  cell : ∀ {c al}, DataType w v.type c al → Writable f.mem b 0 c al

structure Reserved (w : World) (base n : Nat) (P : Assertion) (v : LocalVar) : Prop where
  ready : ∀ f, P f → ∃ b, Automatic w f v b ∧ ¬Protected base n f b ∧
    ∀ bs, (∀ byt ∈ bs, byt = AByte.undef) ∨ (∃ c al z, DataType w v.type c al ∧ Encoding c z bs) →
      P (f.replace b bs)

variable {β : Type} {w : World} {f g : Store} {v : LocalVar} {b n base al : Nat} {bs : List AByte}
    {c : Chunk} {e : Expr} {P : Assertion}
    {k : Cont} {stk : List Frame} {out : Except Semantics.Fault β} {post : β → Config → Prop}

theorem Keeps.replace (fresh : ¬Protected base n f b) : Keeps base n f (f.replace b bs) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ h => write_other (by rintro rfl; exact fresh h)⟩

theorem DataType.readable (ty : DataType w v.type c al) (decl : f.act.localVar v.name = some v) :
    Readable ⟨w.program,f.act⟩ (varExpr v) c al := by
  refine ⟨ty.kind,ty.plain,namedObj_var ?_,ty.access⟩
  simp [declVol,decl,ty.plain]

theorem Automatic.place (slot : Automatic w f v b) :
    Settles ⟨w.program,f.act⟩ f.mem (isLocation (.blk b 0)) (.src (varExpr v)) :=
  (Settles.localVar (X := ⟨w.program,f.act⟩) (v := v) slot.bound).mono
    (by rintro _ rfl; exact ⟨_,rfl⟩)

theorem Automatic.store (slot : Automatic w f v b) {z : Val} (ty : DataType w v.type c al)
    (enc : Encoding c z bs) (val : Settles ⟨w.program,f.act⟩ f.mem (isValue z) (.src e))
    (next : Runs w out post ((f.replace b bs).atStmt .null k stk)) :
    Runs w out post (f.atStmt (assign (varExpr v) e) k stk) :=
  Runs.of_exec ((ty.readable slot.declared).assign (slot.cell ty) enc slot.place (.named v) val
    (.done next))

theorem Reserved.reset (slot : Reserved w base n P v) (pre : P f)
    (next : ∀ g, P g → Keeps base n f g → Runs w out post (g.atStmt .null k stk)) :
    Runs w out post (f.atStmt (.init v.name #[]) k stk) := by
  obtain ⟨id,h,fresh,write⟩ := slot.ready f pre
  obtain ⟨size,sz⟩ := h.sized
  apply Runs.of_exec
  refine exec_initNone h.bound h.declared h.basic sz ?_
  rintro _ (rfl | ⟨blk,hb,_,_,rfl⟩)
  · exact .done (next f pre (.refl ..))
  · have step := next _ (write (List.replicate size .undef)
      (.inl (by simp))) (Keeps.replace fresh)
    simp only [Store.replace,writeBytes,hb] at step
    exact .done step

theorem Automatic.value (slot : Automatic w f v b) {z : Val}
    (ty : DataType w v.type c al) (enc : Encoding c z bs)
    (old : PriorName n v.name) (keep : Keeps base n (f.replace b bs) g) :
    Settles ⟨w.program,g.act⟩ g.mem (isValue z) (.src (read (varExpr v))) := by
  have decl : g.act.localVar v.name = some v := by
    unfold Act.localVar; rw [keep.body]; exact slot.declared
  have bound : g.act.locals v.name = some b := (keep.names _ old).trans slot.bound
  refine Settles.read (b := b) (off := 0) (ty.readable decl) ?_ ?_ (.named v)
  · obtain ⟨blk,hb,rest⟩ := (slot.cell ty).written enc
    exact ⟨_,(keep.blocks b (.inr ⟨v.name,old,slot.bound⟩)).trans hb,rest⟩
  · exact (Settles.localVar (X := ⟨w.program,g.act⟩) (v := v) bound).mono
      (by rintro _ rfl; exact ⟨_,rfl⟩)

end LeanGen.VerifiedCCde.Preservation
