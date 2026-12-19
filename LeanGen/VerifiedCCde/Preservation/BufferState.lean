import LeanGen.VerifiedCCde.Preservation.Body
import LeanGen.VerifiedCCde.Preservation.MutableKernel

/-! A caller buffer is the outermost mutable region. Writes preserve the pointer and length slots. Its current bytes are tracked by the ordinary stack relation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Dim)
open VerifiedCC.Spike (AByte)

abbrev bufferPlace (k : Cde.Scalar) (data : Nat) : Place := ⟨data,0,scalar k⟩

def bufferAtlas (M : Session) (k : Cde.Scalar) (data slot : Nat) :=
  (vacant M).push (CdeTop.ArrayScope k (.param slot)) (bufferPlace k data)

structure Header (M : Session) (k : Cde.Scalar) (n data i : Nat) (f : Store) : Prop where
  working : Working M.world M.base M.root f
  old : data < M.base
  fits : n < 2 ^ 64
  small : n * bytes k < 2 ^ 64
  len : Input f i .u64 n.toUInt64
  ptr : PointerInput f (i+1) k data
  separateLen : f.act.locals (scalarAt i .u64).name ≠ some data
  separatePtr : f.act.locals (arrayVar (i+1) k).name ≠ some data
  block : ∃ blk, f.mem.blocks data = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧
    blk.volatile = [] ∧ bytes k ∣ blk.align ∧ n * bytes k ≤ blk.size

variable {M : Session} {f g : Store} {n data i slot : Nat} {k : Cde.Scalar}
    {xs : Array k.denote} {w : World} {Γ : Atlas} {env : Dim.Env} {m : Mem}

theorem Header.keep (h : Header M k n data i f) (work : Working M.world M.base M.root g)
    {cut : Nat} (keep : Keeps M.base cut f g) : Header M k n data i g := by
  refine ⟨work,h.old,h.fits,h.small,keep.input h.len,keep.pointer h.ptr,?_,?_,?_⟩
  · rw [keep.names (scalarAt i .u64).name (.inl ⟨i,rfl⟩)]; exact h.separateLen
  · rw [keep.names (arrayVar (i+1) k).name (.inl ⟨i+1,rfl⟩)]; exact h.separatePtr
  · obtain ⟨blk,get,rest⟩ := h.block
    exact ⟨_,(keep.blocks data (.inl h.old)).trans get,rest⟩

theorem Header.write (h : Header M k n data i f) (off : Nat) (bs : List AByte)
    (plain : NumericBytes bs) :
    Header M k n data i {f with mem := writeBytes f.mem data off bs} := by
  obtain ⟨blk,get,alive,kind,rest⟩ := h.block
  refine ⟨⟨h.working.act.change ..,h.working.future.numeric get kind off bs plain⟩,
    h.old,h.fits,h.small,?_,?_,h.separateLen,h.separatePtr,Mem.setBytes blk off bs,
    by simp [writeBytes,get,Mem.update],alive,kind,rest⟩
  · obtain ⟨b,name,decl,read⟩ := h.len
    have ne : b ≠ data := by rintro rfl; exact h.separateLen name
    refine ⟨b,name,decl,?_⟩
    simp only [cellVal,write_other ne]
    exact read
  · obtain ⟨b,blk,name,decl,get,rest⟩ := h.ptr
    have ne : b ≠ data := by rintro rfl; exact h.separatePtr name
    exact ⟨b,blk,name,decl,(write_other ne).trans get,rest⟩

theorem Header.length (h : Header M k n data i f) :
    SizeValue M.world f (read (varExpr (scalarAt i .u64))) n := by
  have v := SizeValue.ofInteger (h.len.value M.lp).integer
  rw [show n.toUInt64.toNat = n from Nat.mod_eq_of_lt h.fits] at v
  exact v

theorem Header.input (act : Activation M.root.mem.next M.root) (eq : M.base = M.root.mem.next)
    (arg : Mutable M.root i k xs data) : Header M k xs.size data i M.root := by
  obtain ⟨⟨fit,len,ptr,small,blk,get,live,kind,vol,al,room,_⟩,sepL,sepP⟩ := arg
  rw [← eq] at act
  refine ⟨.start act,?_,fit,small,len,ptr,sepL,sepP,blk,get,live,kind,vol,al,room⟩
  rw [eq]
  exact Nat.lt_of_not_ge fun le => by rw [act.memory.bounded data le] at get; cases get

theorem Buffer.contents (h : Buffer m data k xs) (lp : LP64 w) (fits : xs.size < 2^64)
    (len : xs.size = env slot) :
    Contents env Γ w m (.array (.param slot) (.scalar k)) (xs.toVector.cast len)
      (bufferPlace k data) (env slot * bytes k) := by
  have leaf : Leaf (scalar k) := by
    cases k with
    | int j => cases j <;> exact .integer _
    | _ => exact .integer _
  rw [← Nat.one_mul (bytes k)]
  refine .array (count := 1) rfl (leafSize_scalar Γ k) leaf ?_ ?_ ?_ ?_
  · intro l eq; cases eq; rfl
  · rw [Nat.mul_one]; change env slot < _; rw [← len]; exact fits
  · obtain ⟨_,blk,get,alive,kind,_,_,room,_⟩ := h
    exact ⟨_,get,alive,by simp [VerifiedCC.C.Block.isObject,kind],
      by simpa only [Nat.one_mul,Nat.zero_add,Dim.eval,len] using room⟩
  · intro j
    obtain ⟨z,rep,enc⟩ := h.atIndex j.val (by rw [len]; exact j.isLt)
    simp only [Place.row,Place.atOffset,Nat.mul_one,Nat.zero_add,Nat.one_mul]
    exact Contents.atom (p := ⟨data,j.val * bytes k,scalar k⟩) (c := .int (bytes k) false) (.scalar rep) (DataType.scalar lp k) enc

theorem Contents.numeric {x : k.denote} {off sz : Nat} {blk : VerifiedCC.C.Block}
    (h : Contents env Γ w m (.scalar k) x ⟨data,off,VerifiedCCde.scalar k⟩ sz)
    (lp : LP64 w) (get : m.blocks data = some blk) :
    ∃ n, Represents k x n ∧ Mem.getBytes blk off (bytes k) = (bytesOfInt (bytes k) n).map AByte.int := by
  cases h with
  | atom img dt enc =>
    obtain ⟨rfl,rfl⟩ := dt.eq (DataType.scalar lp k)
    obtain ⟨other,hb,_,_,bytesAt⟩ := enc
    change m.blocks data = _ at hb
    rw [get] at hb; cases hb
    cases img with
    | scalar rep =>
      exact ⟨_,rep,by
        have eq := bytesAt.encode
        exact (Option.some.inj eq).symm⟩

theorem Header.output {ys : Vector k.denote (env slot)} {sz : Nat} (h : Header M k (env slot) data i f)
    (arr : Contents env Γ M.world f.mem (.array (.param slot) (.scalar k))
      ys (bufferPlace k data) sz) :
    Mutable f i k ys.toArray data := by
  obtain ⟨blk,get,rest⟩ := h.block
  refine ⟨⟨by simpa using h.fits,by rw [Vector.size_toArray]; exact h.len,h.ptr,
    by simpa using h.small,blk,get,?_⟩,h.separateLen,h.separatePtr⟩
  obtain ⟨live,kind,vol,al,room⟩ := rest
  refine ⟨live,kind,vol,al,by simpa using room,?_⟩
  intro j lt
  have cell := arr.index ⟨j,by simpa [Dim.eval] using lt⟩ (count := 1) rfl (leafSize_scalar Γ k)
  simp only [Place.row,Place.atOffset,Nat.mul_one,Nat.zero_add] at cell
  exact cell.numeric M.lp get

end LeanGen.VerifiedCCde.Preservation
