import LeanGen.VerifiedCCde.Preservation.Placement
import LeanGen.VerifiedCCde.Preservation.Helper

/-! Memory changes admitted across a call. Fresh blocks and private writes are above the caller's allocation frontier. A helper records only a signature supplied by the host. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

def NumericBytes (xs : List AByte) := ∀ byte ∈ xs, ∃ n, byte = AByte.int n

inductive Changes (w : World) (base : Nat) : Mem → Mem → Prop where
  | refl (m) : Changes w base m m
  | trans {m d n} : Changes w base m d → Changes w base d n → Changes w base m n
  | allocate (m : Mem) (n al : Nat) (rl : Bool) :
      Changes w base m (m.alloc n al [] (.object true) (regLike := rl)).1
  | release (m : Mem) (ids : List Nat) (privateIds : ∀ b ∈ ids, base ≤ b) :
      Changes w base m (m.freeAll ids)
  | write (m : Mem) {b : Nat} (privateId : base ≤ b) (off : Nat) (bytes : List AByte) :
      Changes w base m (writeBytes m b off bytes)
  | numeric (m : Mem) {b : Nat} {blk : VerifiedCC.C.Block}
      (bound : m.blocks b = some blk) (kind : blk.kind = .object true)
      (off : Nat) (bytes : List AByte) (plain : NumericBytes bytes) :
      Changes w base m (writeBytes m b off bytes)
  | respond {f : Store} {name : String} {home : Nat} {xs : List UInt64}
      (imported : Available w f name xs home) :
      Changes w base f.mem (bindImport w f name helperType home)

variable {w : World} {base b : Nat} {m d : Mem}

theorem Changes.lower (h : Changes w base m d) (le : b ≤ base) : Changes w b m d := by
  induction h with
  | refl => exact .refl _
  | trans _ _ l r => exact .trans l r
  | allocate => exact .allocate ..
  | release _ ids valid => exact .release _ ids (fun i mem => Nat.le_trans le (valid i mem))
  | write _ lo => exact .write _ (Nat.le_trans le lo) _ _
  | numeric _ bound kind _ _ plain => exact .numeric _ bound kind _ _ plain
  | respond imp => exact .respond imp

theorem Changes.next (h : Changes w base m d) : m.next ≤ d.next := by
  induction h with
  | refl | respond => exact Nat.le_refl _
  | trans _ _ l r => exact Nat.le_trans l r
  | allocate => exact Nat.le_succ _
  | release m ids =>
    have eq : (m.freeAll ids).next = m.next := by
      induction ids generalizing m with
      | nil => rfl
      | cons i ids ih =>
        rw [Mem.freeAll]; split <;> rw [ih] <;> first | rfl | simp_all
    exact Nat.le_of_eq eq.symm
  | write | numeric => simp

theorem Changes.function {blk : VerifiedCC.C.Block} {unit : Option Nat} {name : String}
    (h : Changes w base m d) (lt : b < base) (lo : base ≤ m.next)
    (get : m.blocks b = some blk) (kind : blk.kind = .function unit name) :
    d.blocks b = some blk := by
  induction h with
  | refl | respond => exact get
  | trans first _ l r => exact r (Nat.le_trans lo first.next) (l lo get)
  | allocate => exact (alloc_blocks_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt lo))).trans get
  | release _ ids valid =>
    apply Eq.trans _ get
    exact freeAll_other (fun mem => Nat.not_le_of_lt lt (valid b mem)) _
  | write _ hi => exact (write_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt hi))).trans get
  | @numeric m c other bound obj =>
    have ne : b ≠ c := by
      rintro rfl
      rw [get] at bound
      cases bound
      rw [obj] at kind; cases kind
    exact (write_other ne).trans get

end LeanGen.VerifiedCCde.Preservation
