import LeanGen.VerifiedCCde.Preservation.Control

/-! The C function-entry convention. Parameter cells and caller buffers are
described by their contents in VerifiedCC's block memory. No code execution is
part of the argument predicate. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def bytes (k : Cde.Scalar) := k.width / 8

theorem bytes_pos (k : Cde.Scalar) : 0 < bytes k := by
  cases k with
  | int i => cases i <;> decide
  | _ => decide

theorem bytes_width (k : Cde.Scalar) : 8 * bytes k = k.width := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

def parameterAt (i : Nat) (ty : QualType) (alignment : Nat) : LocalVar :=
  { name := s!"a{i}", type := ty, align := alignment, loc }

def scalarAt (i : Nat) (k : Cde.Scalar) := parameterAt i (scalar k) (bytes k)

/-- A named integer parameter, including raw floating-point encodings. -/
def Input (f : Store) (i : Nat) (k : Cde.Scalar) (x : k.denote) : Prop :=
  let v := scalarAt i k
  ∃ b, f.act.locals v.name = some b ∧ f.act.localVar v.name = some v ∧
    cellVal f.mem b (bytes k) false (bytes k) = some (k.toBits x : Int)

/-- Array data begins at offset zero. Reading an empty input never requires a load. -/
def Buffer (m : Mem) (b : Nat) (k : Cde.Scalar) (xs : Array k.denote) : Prop :=
  xs.size * bytes k < 2 ^ 64 ∧
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧
    blk.volatile = [] ∧ bytes k ∣ blk.align ∧ xs.size * bytes k ≤ blk.size ∧
    ∀ j (hj : j < xs.size), ∃ n, Represents k xs[j] n ∧
      Mem.getBytes blk (j * bytes k) (bytes k) =
        (bytesOfInt (bytes k) n).map VerifiedCC.Spike.AByte.int

def PointerInput (f : Store) (i : Nat) (k : Cde.Scalar) (data : Nat) : Prop :=
  let v := parameterAt i (ptr (scalar k)) 8
  ∃ b blk, f.act.locals v.name = some b ∧ f.act.localVar v.name = some v ∧
    f.mem.blocks b = some blk ∧ CellOK blk 8 8 ∧
    Mem.getBytes blk 0 8 = (List.range 8).map (fun j => .frag (.blk data 0) j)

/-- Each array occupies two argument positions, but consumes a single dimension. -/
def ArrayInput (f : Store) (i : Nat) (k : Cde.Scalar) (xs : Array k.denote) (data : Nat) : Prop :=
  xs.size < 2 ^ 64 ∧ Input f i .u64 xs.size.toUInt64 ∧
    PointerInput f (i + 1) k data ∧ Buffer f.mem data k xs

def Inputs (f : Store) : Nat → List Native.Actual → Prop
  | _, [] => True
  | i, .scalar k x :: tail => Input f i k x ∧ Inputs f (i + 1) tail
  | i, .array k xs :: tail => (∃ data, ArrayInput f i k xs data) ∧ Inputs f (i + 2) tail

variable {w : World} {f : Store} {i : Nat} {k : Cde.Scalar} {x : k.denote}

theorem scalar_plain (k : Cde.Scalar) :
    intTy (scalar k) = true ∧ (scalar k).quals.volatile = false := by
  cases k with
  | int i => cases i <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem scalar_access (target : LP64 w) (k : Cde.Scalar) :
    accessOf w.program.target (scalar k) = some (.int (bytes k) false, bytes k) := by
  rw [show w.program.target = .x86_64_linux from target]
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

theorem Input.holds (target : LP64 w) (h : Input f i k x) :
    ∃ b, Holds w f (scalarAt i k) b (bytes k) (bytes k) (k.toBits x) := by
  obtain ⟨b, hb, hv, hc⟩ := h
  exact ⟨b, ⟨hb, hv, (scalar_plain k).1, (scalar_plain k).2, scalar_access target k,
    cellAt_of_cellVal hc⟩, hc⟩

theorem Input.value (target : LP64 w) (h : Input f i k x) :
    ScalarValue w f (read (varExpr (scalarAt i k))) k x := by
  obtain ⟨b, slot⟩ := h.holds target
  refine ⟨BitVec.ofNat k.width (k.toBits x), ⟨rfl, ?_⟩, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (k.toBits_lt x)]
    exact .pure slot.read
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (k.toBits_lt x), k.ofBits_toBits]

theorem ScalarExpr.parameter {env : Cde.Dim.Env} {P : Invariant Unit}
    (target : LP64 w) (bound : ∀ s f, P s f → Input f i k x) :
    ScalarExpr (env := env) (ρ := .empty) (k := k) w P (fun _ => .ok x)
      (paramExpr (scalarAt i k)) :=
  fun _ => ⟨_, rfl, fun s f h => ⟨x, rfl, (bound s f h).value target⟩⟩

theorem Formals.block {env : Cde.Dim.Env} {R S : Relation env} {s t : Context}
    {args : List Native.Actual} (h : Formals env R s args S t) : t.block = s.block := by
  induction h with
  | nil => rfl
  | scalar _ ih | array _ _ ih => exact ih

end LeanGen.VerifiedCCde.Preservation
