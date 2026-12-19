import LeanGen.VerifiedCCde.Preservation.Occurrence

/-! Subobject paths for record members and linearised array rows. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Storage
variable {cs : Array Composite} {ty leaf dst root : QualType}
    {pos off n i j id width count : Nat} {path : Path} {mb : Member}

abbrev atPath (cs : Array Composite) := subobject .x86_64_linux cs

theorem no_bitfield (h : atPath cs ty path = some (off,dst)) :
    bfSubobject .x86_64_linux cs ty path = none := by
  induction path generalizing ty off with
  | nil => simp [bfSubobject]
  | cons step rest ih =>
    cases ty with | mk t q ann =>
    cases step <;> cases t <;> simp only [atPath,subobject] at h <;> try contradiction
    case element.array k a j =>
      cases j <;> simp only [subobject] at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i sz o _ size sub
      cases h
      rw [bfSubobject]
      split
      · rw [size,ih sub]
      · rfl
    case member.composite =>
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i mb get
      split at h <;> try contradiction
      rename_i plain
      have bf := Option.isNone_iff_eq_none.mp plain
      obtain ⟨⟨o,d⟩,sub,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      have tail := ih sub
      cases rest with
      | nil =>
        rw [bfSubobject]
        split
        · rw [get]
          split
          · rename_i eq
            cases eq
            contradiction
          · rfl
        · rfl
      | cons =>
        rw [bfSubobject]
        split
        · simp [get,bf,tail]
        · rfl
        · simp

def PathMap (cs : Array Composite) (root ty : QualType) (off : Nat) (lift : Path → Path) :=
  ∀ path pos dst, Leaf dst → atPath cs ty path = some (pos,dst) →
    atPath cs root (lift path) = some (off+pos,dst)

variable {wrap : Path → Path}

theorem PathMap.ident : PathMap cs ty ty 0 (fun p => p) := by
  intro _ _ _ _ found
  simpa using found

theorem PathMap.member (h : PathMap cs root (qual (.composite id)) off wrap)
    (get : memberOf cs id i = some mb) (plain : mb.bitField = none) :
    PathMap cs root mb.type (off+mb.offset) (fun path => wrap (.member id i :: path)) := by
  intro path pos dst leaf sub
  rw [Nat.add_assoc]
  apply h _ _ _ leaf
  simp [atPath,qual,subobject,get,plain,show subobject _ _ _ _ = _ from sub]

inductive Flat : QualType → QualType → Nat → Prop where
  | one {ty : QualType} (leaf : Leaf ty) : Flat ty ty 1
  | many {ty : QualType} {n : Nat} (leaf : Leaf ty) : Flat (qual (.array ty (.fixed n))) ty n

theorem Flat.array (h : Flat ty leaf count) :
    arrayType ty n = qual (.array leaf (.fixed (n*count))) := by
  cases h with
  | one l => rw [Nat.mul_one]; cases l <;> rfl
  | many => rfl

theorem PathMap.row (flat : Flat ty leaf count) (size : objSize .x86_64_linux cs leaf.ty = some width)
    (h : PathMap cs root (arrayType ty n) off wrap) (lt : i < n) :
    PathMap cs root ty (off + i * (count * width)) (wrap ∘ rowPath ty i) := by
  intro path pos dst ok sub
  rw [flat.array] at h
  rw [Nat.add_assoc]
  apply h _ _ _ ok
  cases flat with
  | one l =>
    have eq : rowPath ty i path = .element i :: path := by cases l <;> rfl
    simp only [eq,atPath,qual,subobject,Nat.mul_one,Nat.one_mul,
      ite_eq_left lt,size,show subobject _ _ _ _ = _ from sub]
  | @many ty count l =>
    cases path with
    | nil =>
      cases sub
      cases ok
    | cons j rest =>
      cases j <;> simp only [atPath,qual,subobject] at sub <;> try contradiction
      rename_i j
      split at sub <;> try contradiction
      rename_i valid
      rw [size] at sub
      cases sub' : subobject .x86_64_linux cs leaf rest with
      | none => rw [sub'] at sub; contradiction
      | some val =>
        obtain ⟨offset,last⟩ := val
        rw [sub'] at sub
        cases sub
        have fits : i * count + j < n * count := by
          have le := Nat.mul_le_mul_right count lt
          rw [Nat.succ_mul] at le
          omega
        change atPath cs (qual (.array leaf (.fixed (n * count)))) (.element (i*count+j) :: rest) = _
        simp [atPath,qual,subobject, fits,size,sub',Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end LeanGen.VerifiedCCde.Preservation
