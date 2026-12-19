import LeanGen.VerifiedCCde.Preservation.Memory

/-! A store or initializer at any subobject offset. The stored bytes
decode to the value supplied, including a complete pointer. Every disjoint
field or element of the same block keeps its earlier contents. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

def writeBytes (m : Mem) (b off : Nat) (bs : List AByte) : Mem :=
  match m.blocks b with
  | none => m
  | some blk => m.update b (Mem.setBytes blk off bs)

def Writable (m : Mem) (b off : Nat) (c : Chunk) (al : Nat) :=
  ObjectAt m b off c.size al fun _ => True

variable {m m' : Mem} {b off n al d pos j : Nat} {c : Chunk} {v : Val}
    {bs : List AByte} {blk : VerifiedCC.C.Block}

theorem Encoding.encode (h : Encoding c v bs) : Mem.encode c v = some bs := by
  cases h <;> rfl

theorem Encoding.length (h : Encoding c v bs) : bs.length = c.size := by
  cases h <;> simp [bytesOfInt, Chunk.size]

theorem Encoded.writable (h : Encoded m b off c al v) : Writable m b off c al := by
  obtain ⟨blk,hb,ok,align,_⟩ := h
  exact ⟨_,hb,ok,align,trivial⟩

theorem Writable.revealMore (h : Writable m b off c al) (more : Mem.RevealMore m m') :
    Writable m' b off c al := by
  induction more with
  | refl => exact h
  | @step a d _ id addr reveal _ ih =>
    apply ih
    obtain ⟨blk, hb, ok, div, _⟩ := h
    cases reveal with
    | known => exact ⟨_, hb, ok, div, trivial⟩
    | fresh bind =>
      by_cases eq : b = id
      · subst id
        rw [hb] at bind; cases bind
        exact ⟨{blk with addr := some addr}, by simp [Mem.update], ok, div, trivial⟩
      · exact ⟨blk, by simp [Mem.update, eq, hb], ok, div, trivial⟩

theorem Writable.store (h : Writable m b off c al) (enc : Encoding c v bs) :
    m.Store c al (.blk b off) v b off (writeBytes m b off bs) := by
  have within := ObjectAt.resolve h
  obtain ⟨blk,hb,ok,_⟩ := h
  have step := Mem.Store.mk (c := c) (p := .blk b off) within hb
    (by simp [VerifiedCC.C.Block.isWritable, ok.2.2.1]) enc.encode
  simpa [writeBytes, hb, Mem.commit] using step

theorem Encoding.store_inv (enc : Encoding c v bs) (h : m.Store c al (.blk b off) v d pos m') :
    d = b ∧ pos = off ∧ m' = writeBytes m b off bs := by
  cases h with
  | mk resolved block _ eq =>
    obtain ⟨rfl,rfl⟩ := resolve_block resolved
    rw [enc.encode] at eq
    cases eq
    exact ⟨rfl, rfl, by simp [writeBytes, block, Mem.commit]⟩

theorem Writable.init (h : Writable m b off c al) (enc : Encoding c v bs) :
    m.Initialise c al (.blk b off) v b off (writeBytes m b off bs) := by
  have within := ObjectAt.resolve h
  obtain ⟨blk,hb,_⟩ := h
  have step := Mem.Initialise.mk (c := c) (p := .blk b off) within hb enc.encode
  simpa [writeBytes, hb, Mem.commit] using step

theorem Encoding.init_inv (enc : Encoding c v bs) (h : m.Initialise c al (.blk b off) v d pos m') :
    d = b ∧ pos = off ∧ m' = writeBytes m b off bs := by
  cases h with
  | mk resolved block eq =>
    obtain ⟨rfl,rfl⟩ := resolve_block resolved
    rw [enc.encode] at eq
    cases eq
    exact ⟨rfl, rfl, by simp [writeBytes, block, Mem.commit]⟩

theorem read_after_write (blk : VerifiedCC.C.Block) (off : Nat) (bs : List AByte) :
    Mem.getBytes (Mem.setBytes blk off bs) off bs.length = bs := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h1 h2
  simp [Mem.getBytes, Mem.setBytes, List.getD_eq_getElem?_getD, h2]

theorem read_disjoint (sep : pos + n ≤ off ∨ off + bs.length ≤ pos) :
    Mem.getBytes (Mem.setBytes blk off bs) pos n = Mem.getBytes blk pos n := by
  unfold Mem.getBytes
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  have outside : ¬(off ≤ pos+i ∧ pos+i < off+bs.length) := by omega
  simp [Mem.setBytes, outside]

theorem write_other (ne : d ≠ b) : (writeBytes m b off bs).blocks d = m.blocks d := by
  unfold writeBytes
  split <;> simp [Mem.update,ne]

theorem Writable.written (h : Writable m b off c al) (enc : Encoding c v bs) :
    Encoded (writeBytes m b off bs) b off c al v := by
  obtain ⟨blk,hb,ok,div,_⟩ := h
  refine ⟨Mem.setBytes blk off bs, by simp [writeBytes,hb,Mem.update], ok, div, ?_⟩
  dsimp only
  rw [← enc.length, read_after_write]
  exact enc

theorem Encoded.frame (h : Encoded m d pos c al v)
    (sep : d ≠ b ∨ pos + c.size ≤ off ∨ off + bs.length ≤ pos) :
    Encoded (writeBytes m b off bs) d pos c al v := by
  obtain ⟨blk,hb,ok,div,enc⟩ := h
  by_cases eq : d = b
  · subst d
    refine ⟨Mem.setBytes blk off bs, by simp [writeBytes,hb,Mem.update], ok, div, ?_⟩
    dsimp only
    rw [read_disjoint (sep.resolve_left (by simp))]
    exact enc
  · exact ⟨_, (write_other eq).trans hb, ok, div, enc⟩

end LeanGen.VerifiedCCde.Preservation
