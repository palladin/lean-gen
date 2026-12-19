import LeanGen.VerifiedCCde.Preservation.Cells

/-! Typed loads at byte offsets. Integer encodings and whole pointer fragments
both decode uniquely and do not expose addresses. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

inductive Encoding : Chunk → Val → List AByte → Prop where
  | number {n : Nat} {s : Bool} {x : Int} (fits : wrapInt s n x = x) :
    Encoding (.int n s) (.int x) ((bytesOfInt n x).map AByte.int)
  | pointer (p : Ptr) : Encoding .ptr (.ptr p) ((List.range 8).map (fun i => .frag p i))

/-- The subobject occupies a correctly aligned part of a live block. -/
def ObjectAt (m : Mem) (b off n al : Nat) (P : VerifiedCC.C.Block → Prop) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ CellOK blk (off + n) al ∧ al ∣ off ∧ P blk

def Encoded (m : Mem) (b off : Nat) (c : Chunk) (al : Nat) (v : Val) :=
  ObjectAt m b off c.size al (fun blk => Encoding c v (Mem.getBytes blk off c.size))

variable {m m' : Mem} {b off n al b' off' : Nat} {c : Chunk} {v v' : Val} {bs : List AByte}

theorem resolve_block {sz : Nat} (h : m.Resolve (.blk b off) sz al b' off') :
    b' = b ∧ off' = off := by
  cases h
  exact ⟨rfl, rfl⟩

theorem ObjectAt.resolve {P : VerifiedCC.C.Block → Prop} (h : ObjectAt m b off n al P) :
    m.Resolve (.blk b off) n al b off := by
  obtain ⟨blk, hb, ok, multiple, _⟩ := h
  refine .blk hb ok.2.1 (by simp [VerifiedCC.C.Block.isObject, ok.2.2.1]) ok.2.2.2.1 ?_
  intro pl placement
  have align := (placement.1.1 b blk hb).1
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_add (Nat.dvd_trans ok.2.2.2.2.1 (Nat.dvd_of_mod_eq_zero align)) multiple)

theorem Encoded.revealMore (h : Encoded m b off c al v) (more : Mem.RevealMore m m') :
    Encoded m' b off c al v := by
  induction more with
  | refl => exact h
  | @step a d _ id addr reveal _ ih =>
    apply ih
    obtain ⟨blk, hb, ok, div, data⟩ := h
    cases reveal with
    | known => exact ⟨_, hb, ok, div, data⟩
    | fresh bind =>
      by_cases eq : b = id
      · subst id
        rw [hb] at bind; cases bind
        exact ⟨{blk with addr := some addr}, by simp [Mem.update], ok, div, data⟩
      · exact ⟨blk, by simp [Mem.update, eq, hb], ok, div, data⟩

private theorem whole_fragments (p : Ptr) :
    Mem.wholePtr ((List.range 8).map (fun i => .frag p i)) = some p := by
  change (if ((List.range 8).map (fun i => AByte.frag p i)) =
    ((List.range 8).map (fun i => AByte.frag p i)) then some p else none) = _
  simp

theorem Encoding.integer {x : Nat} (fits : x < 2 ^ (8 * n)) :
    Encoding (.int n false) (.int x) ((bytesOfInt n x).map AByte.int) :=
  .number (wrap_unsigned fits)

theorem Encoding.flag (p : Bool) :
    Encoding (.int 4 true) (.int (flagValue p)) ((bytesOfInt 4 (flagValue p)).map AByte.int) :=
  .number (by cases p <;> decide)

theorem Encoding.defined (h : Encoding c v bs) : v ≠ .undef := by cases h <;> simp

theorem Encoding.decode (h : Encoding c v bs) : Mem.Decode m c bs m v := by
  cases h with
  | @number n s x fit =>
    have data := intsOf_map (bytesOfInt n x)
    have dec := Mem.Decode.int (s := s) (n := n) (exposeFrags_of_ints m data) (intBytes_of_ints m data)
    rw [intOfBytes_bytesOfInt, fit] at dec
    exact dec
  | pointer p => exact .ptrWhole (whole_fragments p)

theorem Encoding.unique (h : Encoding c v bs) (d : Mem.Decode m c bs m' v') :
    m' = m ∧ v' = v := by
  cases h with
  | @number n s x fit =>
    have data := intsOf_map (bytesOfInt n x)
    cases d with
    | int expose bytes =>
      obtain rfl := exposeFrags_ints data expose
      rw [intBytes_of_ints _ data] at bytes
      cases bytes
      rw [intOfBytes_bytesOfInt, fit]
      exact ⟨rfl, rfl⟩
    | indet _ _ _ bytes => rw [intBytes_of_ints _ data] at bytes; contradiction
  | pointer p =>
    cases d with
    | ptrWhole whole => rw [whole_fragments] at whole; cases whole; exact ⟨rfl, rfl⟩
    | ptrInts bad | ptrIndet bad => rw [whole_fragments] at bad; contradiction
    | indet ne => exact (ne rfl).elim

theorem Encoded.load (h : Encoded m b off c al v) :
    m.LoadV c al (.blk b off) b off m v := by
  have within := ObjectAt.resolve h
  obtain ⟨_, hb, _, _, data⟩ := h
  exact Mem.LoadV.ofLoad (.mk within hb data.decode) data.defined

theorem Encoded.unique (h : Encoded m b off c al v)
    (load : m.LoadV c al (.blk b off) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m ∧ v' = v := by
  obtain ⟨blk, hb, _, _, data⟩ := h
  have unique {y : Val} {m' : Mem} (st : m.Load c al (.blk b off) b' off' m' y) :
      b' = b ∧ off' = off ∧ m' = m ∧ y = v := by
    cases st with
    | mk resolve block dec =>
      obtain ⟨rfl, rfl⟩ := resolve_block resolve
      rw [hb] at block; cases block
      exact ⟨rfl, rfl, data.unique dec⟩
  cases load with
  | other _ h => exact unique h
  | char ch =>
    cases ch with
    | load ld => exact unique ld
    | regLike ld | undef ld | pick ld => exact (data.defined (unique ld).2.2.2.symm).elim

theorem Encoded.noPick {s : Bool} {x : BitVec 8} (h : Encoded m b off (.int 1 s) al v)
    (pick : Mem.PickAt m b off x m') : False := by
  obtain ⟨blk, hb, _, _, data⟩ := h
  cases pick with
  | mk block _ _ bad =>
    rw [hb] at block; cases block
    have eq : Mem.getBytes blk off (Chunk.int 1 s).size = [.undef] := by
      change [blk.contents (off + 0)] = _
      rw [Nat.add_zero, bad]
    rw [eq] at data
    cases data

end LeanGen.VerifiedCCde.Preservation
