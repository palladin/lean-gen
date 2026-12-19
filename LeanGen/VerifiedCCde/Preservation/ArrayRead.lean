import LeanGen.VerifiedCCde.Preservation.Designator
import LeanGen.VerifiedCCde.Preservation.WriteBytes
import LeanGen.VerifiedCCde.Preservation.Inputs
import LeanGen.VerifiedCCde.Preservation.Sizes

/-! C parameter cells contain pointers. Element access reads the pointer,
adds the byte displacement, then loads and decodes the selected scalar. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {k : Cde.Scalar} {xs : Array k.denote}
    {i data b off j : Nat} {a idx : Expr}

open VerifiedCC.Spike (AByte)

section Data
variable {m : Mem}
theorem Buffer.atIndex {k : Cde.Scalar} {xs : Array k.denote} (h : Buffer m b k xs)
    (i : Nat) (lt : i < xs.size) :
    ∃ z, Represents k xs[i] z ∧ Encoded m b (i * bytes k) (.int (bytes k) false) (bytes k) (.int z) := by
  obtain ⟨_, blk, hb, live, obj, vol, aligned, size, data⟩ := h
  obtain ⟨z, rep, enc⟩ := data i lt
  have pos := bytes_pos k
  have endOk := Nat.le_trans (Nat.mul_le_mul_right (bytes k) lt) size
  rw [Nat.succ_mul] at endOk
  refine ⟨z, rep, blk, hb, ⟨Nat.add_pos_right _ pos, live, obj, endOk, aligned, pos, vol⟩,
    Nat.dvd_mul_left _ _, ?_⟩
  simp only [Chunk.size, enc]
  exact .integer (by rw [bytes_width]; exact rep.1)

theorem PointerInput.encoded {f : Store} {i data : Nat} {k : Cde.Scalar} (h : PointerInput f i k data) :
    let v := parameterAt i (ptr (scalar k)) 8
    ∃ b, f.act.locals v.name = some b ∧ f.act.localVar v.name = some v ∧
      Encoded f.mem b 0 .ptr 8 (.ptr (.blk data 0)) := by
  obtain ⟨b, blk, atName, decl, hb, ok, enc⟩ := h
  refine ⟨b, atName, decl, blk, hb, ok, Nat.dvd_zero _, ?_⟩
  simp only [Chunk.size, enc]
  exact .pointer _

theorem Buffer.updated {k : Cde.Scalar} {xs : Array k.denote} {x : k.denote} {z : Nat}
    (buffer : Buffer m b k xs) (i : Nat) (lt : i < xs.size) (rep : Represents k x z) :
    Buffer (writeBytes m b (i * bytes k) ((bytesOfInt (bytes k) z).map AByte.int)) b k
      (xs.set i x lt) := by
  let data := (bytesOfInt (bytes k) z).map AByte.int
  have length : data.length = bytes k := by simp [data, bytesOfInt]
  obtain ⟨fit, blk, block, alive, obj, vol, al, room, cells⟩ := buffer
  refine ⟨by simpa using fit, Mem.setBytes blk (i * bytes k) data,
    by simp [writeBytes,block,Mem.update,data], alive, obj, vol, al, ?_, ?_⟩
  · rw [Array.size_set]; exact room
  intro j hj
  have old : j < xs.size := by simpa using hj
  by_cases eq : j = i
  · subst j
    rw [Array.getElem_set_self]
    exact ⟨z, rep, by simpa only [length] using read_after_write blk (i * bytes k) data⟩
  rw [Array.getElem_set_ne lt old (Ne.symm eq)]
  obtain ⟨a, raw, bytesAt⟩ := cells j old
  refine ⟨a, raw, ?_⟩
  rw [read_disjoint _]
  · exact bytesAt
  rw [length]
  rcases Nat.lt_or_gt_of_ne eq with le | gt
  · exact Or.inl (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (bytes k) le)
  · exact Or.inr (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (bytes k) gt)

end Data

def arrayVar (i : Nat) (k : Cde.Scalar) := parameterAt i (ptr (scalar k)) 8

/-- A pointer can retain a named C subobject, for example after array decay.
Any such designation has to be nonvolatile. -/
def PlainPointer (X : Ctx) (a : Expr) :=
  ∀ acc t v p loc, ptrObj X acc none a = some (t,v,p,loc) → v = false

structure PointerValue (w : World) (f : Store) (a : Expr) (k : Cde.Scalar) (data off : Nat) : Prop where
  type : a.ty = ptr (scalar k)
  val : Settles ⟨w.program, f.act⟩ f.mem (isValue (.ptr (.blk data off))) (.src a)
  plain : PlainPointer ⟨w.program, f.act⟩ a

theorem PointerInput.value (lp : LP64 w) (h : PointerInput f i k data) :
    PointerValue w f (read (varExpr (arrayVar i k))) k data 0 := by
  let v := arrayVar i k
  let X : Ctx := ⟨w.program, f.act⟩
  obtain ⟨b, bound, declared, bytes⟩ := h.encoded
  have access : Readable X (varExpr v) .ptr 8 := by
    refine ⟨.inr ⟨scalar k, rfl⟩, rfl, ?_, ?_⟩
    · have vol : declVol X (.local v.name) = false := by
        change f.act.localVar v.name = some v at declared
        simp [declVol, X, declared]; rfl
      exact namedObj_var vol
    · change accessOf w.program.target (ptr (scalar k)) = _
      rw [show w.program.target = .x86_64_linux from lp]
      cases k with
      | int i => cases i <;> rfl
      | _ => rfl
  refine ⟨rfl, Settles.read access bytes ?_ (.named v), ?_⟩
  · exact (Settles.localVar (v := v) (X := X) bound).mono (by rintro _ rfl; exact ⟨_, rfl⟩)
  · intro acc _ _ _ _ eq
    simp [read, VerifiedCCde.value, varExpr, lval, ptrObj] at eq

def indexed (a idx : Expr) (k : Cde.Scalar) := value a.ty (.ptrAdd a idx (bytes k) false)
def elementLval (a idx : Expr) (k : Cde.Scalar) := lval (scalar k) (.deref (indexed a idx k) false)

theorem scalarElement_ok (ta : a.ty = ptr (scalar k)) (idx : Expr) (s : Context) :
    arrayElement (.scalar k) a idx s = .ok (indexed a idx k, s) := by
  unfold arrayElement element indexed
  cases k with
  | int i => cases i <;> rw [ta] <;> rfl
  | _ => rw [ta]; rfl

theorem scalarLoad_ok (ta : a.ty = ptr (scalar k)) (idx : Expr) (s : Context) :
    load (.scalar k) (indexed a idx k) s = .ok (read (elementLval a idx k), s) := by
  unfold elementLval indexed
  rw [ta]
  rfl

theorem Encoded.within {m : Mem} {c : Chunk} {al : Nat} {v : Val}
    (h : Encoded m b off c al v) : InBounds m b off := by
  obtain ⟨blk, hb, ok, _⟩ := h
  exact ⟨blk, hb, ok.2.1, by simp [VerifiedCC.C.Block.isObject, ok.2.2.1],
    Nat.le_trans (Nat.le_add_right ..) ok.2.2.2.1⟩

theorem PointerValue.access (lp : LP64 w) (pointer : PointerValue w f a k data off) :
    Readable ⟨w.program, f.act⟩ (elementLval a idx k) (.int (bytes k) false) (bytes k) := by
  obtain ⟨_, ty, _⟩ := intTy_ty (scalar_int k)
  refine ⟨.inl ⟨_, ty⟩, (scalar_plain k).2, ?_, scalar_access lp k⟩
  intro _ _ _ _ h
  simp only [elementLval, lval, indexed, value, namedObj] at h
  exact pointer.plain _ _ _ _ _ h

theorem PointerValue.element (lp : LP64 w) (pointer : PointerValue w f a k data off)
    (index : SizeValue w f idx j) {z : Nat} {x : k.denote} (rep : Represents k x z)
    (cell : Encoded f.mem data (off + j * bytes k) (.int (bytes k) false) (bytes k) (.int z)) :
    ScalarValue w f (read (elementLval a idx k)) k x := by
  have p := Settles.ptrAdd (ty := a.ty) pointer.val index.val cell.within
  have place := Settles.deref (scalar k) p
  have val := Settles.read (pointer.access (idx := idx) lp) cell place (.pointer ..)
  refine ⟨BitVec.ofNat k.width z, ⟨rfl, ?_⟩, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rep.1]; exact val
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rep.1]; exact rep.2

theorem Buffer.readAt (lp : LP64 w) (h : Buffer f.mem data k xs)
    (pointer : PointerValue w f a k data 0) (index : SizeValue w f idx j) (lt : j < xs.size) :
    ScalarValue w f (read (elementLval a idx k)) k xs[j] := by
  obtain ⟨_, rep, cell⟩ := h.atIndex j lt
  exact pointer.element lp index rep (by rw [Nat.zero_add]; exact cell)

end LeanGen.VerifiedCCde.Preservation
