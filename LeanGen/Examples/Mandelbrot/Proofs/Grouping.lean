import LeanGen.Examples.Mandelbrot.Proofs.Model
import LeanGen.Examples.Mandelbrot.Proofs.Frame

/-! Prove that a four-pixel iteration has the same output state and bounds
faults as four consecutive iterations of the reference Cde kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

namespace LeanGen.Examples.Mandelbrot.Optimized
open Semantics Output
open Reference (reference)
variable {g : Native.Generator}

theorem group_count_exact : groupCount * 4 = width * height := by decide

theorem ref_eval (phase : Float) (cap : Nat) (init : Vector UInt32 cap) :
    (reference g).source (Reference.dimensions cap) phase (init, ()) =
      Kernel.frame backend (fun _ => .ok phase) (buffer .u32 cap) (init, ()) := by rfl'

private abbrev ops := Semantics.kernelOperations (fun _ => 0)

private theorem fast_eval (phase : Float) (cap : Nat) (init : Vector UInt32 cap) :
    (model g).source (Reference.dimensions cap) phase (init, ()) =
      frame ops scalar (fun _ => .ok phase) (buffer .u32 cap) (init, ()) := by rfl'

private def encode (phase : Float) (z : Spec.Orbit) : UInt64 :=
  if z.count == limit then 256 else (Spec.slot phase z).toUInt64

private theorem orbit_eq (phase : Float) (cx cy : Float32) (fuel : Nat)
    (x y : Float32) (n : UInt32) :
    Numeric.orbit phase cx cy fuel x y n =
      encode phase (Spec.iterate cx cy fuel x y n) := by
  induction fuel generalizing x y n with
  | zero => rfl
  | succ fuel ih =>
    rw [Numeric.orbit, Spec.iterate]
    split <;> split
    · exact ih _ _ _
    · rename_i h hn; exact (hn h).elim
    · rename_i hn h; exact (hn h).elim
    · rfl


private theorem pair_eq (phase : Float) (cx0 cy0 cx1 cy1 : Float32) (fuel : Nat)
    (x y u v : Float32) (n : UInt32) :
    Numeric.pair phase cx0 cy0 cx1 cy1 fuel x y u v n =
      Numeric.pack (Numeric.orbit phase cx0 cy0 fuel x y n)
        (Numeric.orbit phase cx1 cy1 fuel u v n) := by
  induction fuel generalizing x y u v n with
  | zero => rfl
  | succ fuel ih =>
    rw [Numeric.pair]
    split
    · rename_i h
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
      rw [ih]
      simp only [Numeric.orbit, left, right, ↓reduceIte]
    · rfl

private theorem four_eq (phase : Float) (cx0 cy0 cx1 cy1 cx2 cy2 cx3 cy3 : Float32)
    (fuel : Nat) (x y u v p q r s : Float32) (n : UInt32) :
    Numeric.four phase cx0 cy0 cx1 cy1 cx2 cy2 cx3 cy3 fuel x y u v p q r s n =
      Numeric.pair phase cx0 cy0 cx1 cy1 fuel x y u v n |||
        (Numeric.pair phase cx2 cy2 cx3 cy3 fuel p q r s n <<< 32) := by
  induction fuel generalizing x y u v p q r s n with
  | zero => rfl
  | succ fuel ih =>
    rw [Numeric.four]
    split
    · rename_i h
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
      rw [ih]
      simp only [Numeric.pair, left, right, ↓reduceIte]
    · rfl

private def field (w : UInt64) (j : Nat) := (w >>> (j.toUInt64 * 16)) &&& 65535

private theorem above {a : UInt64} (h : a < 65536) (i : Nat) (hi : 16 ≤ i) :
    a.toNat.testBit i = false := by
  have bound : a.toNat < 2 ^ 16 := h
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) hi))

private theorem field_bit (w : UInt64) (j i : Nat) :
    (field w j).toNat.testBit i =
      (decide (i < 16) && w.toNat.testBit ((j.toUInt64 * 16).toNat % 64 + i)) := by
  rw [field, UInt64.toNat_and, show (65535 : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, UInt64.toNat_shiftRight,
    Nat.testBit_shiftRight]

/-- The fields do not overlap, including when a pixel uses the interior marker. -/
private theorem fields (a b c d : UInt64) (ha : a < 65536) (hb : b < 65536)
    (hc : c < 65536) (hd : d < 65536) :
    let w := Numeric.pack a b ||| (Numeric.pack c d <<< 32)
    field w 0 = a ∧ field w 1 = b ∧ field w 2 = c ∧ field w 3 = d := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;> apply Nat.eq_of_testBit_eq <;> intro i
  all_goals
    rw [field_bit]
    by_cases h : i < 16
    · simp only [Numeric.pack, UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true h, Bool.true_and,
        show (16 : UInt64).toNat % 64 = 16 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl]
      simp +arith (disch := omega) [Nat.toUInt64, above ha, above hb, above hc]
      grind
    · simp only [decide_eq_false h, Bool.false_and]
      symm
      apply above <;> first | assumption | omega

private def atPoint (v : Spec.View) (i : Nat) : Spec.Orbit :=
  let c := Numeric.point v.x v.y v.dx v.dy i
  Spec.iterate c.1 c.2 limit.toNat 0 0 0

private theorem fits (phase : Float) (z : Spec.Orbit) : encode phase z < 65536 := by
  unfold encode
  split
  · decide
  · rw [UInt64.lt_iff_toNat_lt]
    have bound : (Spec.slot phase z).toNat < 256 := (Spec.slot phase z).toNat_lt_size
    simp
    omega

private theorem sample_eq (phase : Float) (v : Spec.View) (i j : Nat)
    (hi : i < UInt64.size) (hj : j < 4) :
    field (Numeric.sample phase v.x v.y v.dx v.dy i.toUInt64) j =
      encode phase (atPoint v (i + j)) := by
  unfold Numeric.sample
  rw [UInt64.toNat_ofNat_of_lt' hi]
  simp only [four_eq, pair_eq, orbit_eq]
  have ok := fields _ _ _ _ (fits phase (atPoint v i)) (fits phase (atPoint v (i + 1)))
    (fits phase (atPoint v (i + 2))) (fits phase (atPoint v (i + 3)))
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2.1
  · exact ok.2.2.2

private theorem lookup_eq {s : Cde.Region} (st : s.denote) (phase : Float) (z : Spec.Orbit) :
    lookup backend (fun _ => .ok (encode phase z)) st = .ok (Spec.color phase z) := by
  unfold encode Spec.color
  split
  · rfl
  · let slot := Spec.slot phase z
    have ne : (slot.toUInt64 == 256) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have n := congrArg UInt64.toNat h
      have : slot.toNat < 256 := slot.toNat_lt_size
      simp at n
      omega
    change (if slot.toUInt64 == 256 then .ok 0x030510 else
      backend.staticGet (σ := s) (⟨palette⟩ : Cde.StaticArray .u32 256)
        (backend.byteIndex (fun _ => .ok slot.toUInt64.toUInt8)) st) = _
    rw [ne, UInt8.toUInt8_toUInt64]
    exact table_read (σ := s) palette st slot

private abbrev Pixel (cap : Nat) :=
  let E := backend.Exp (region .u32 cap)
  E .f64 → E .f64 → E .f64 → E .f64 → E .index → backend.Stm (region .u32 cap) .unit

private def atView {cap : Nat} (phase : Float) (a : Pixel cap) (i : Nat) :=
  let v := Spec.view phase
  a (fun _ => .ok v.x) (fun _ => .ok v.y) (fun _ => .ok v.dx) (fun _ => .ok v.dy)
    (fun _ => .ok i)

private def referencePixel (phase : Float) (cap : Nat) : Pixel cap :=
  Kernel.pixel backend (buffer .u32 cap) (fun _ => .ok phase)

private def pixelGroup (phase : Float) (cap : Nat) : Pixel cap :=
  pixels ops scalar (buffer .u32 cap) (fun _ => .ok phase)

private def write {cap : Nat} (i : Nat) (k : UInt64) : backend.Stm (region .u32 cap) .unit :=
  backend.arraySet (buffer .u32 cap) (backend.checkFin (.fixed cap) (fun _ => .ok i))
    (lookup backend (fun _ => .ok k))

private theorem write_eq {cap : Nat} (phase : Float) (i : Nat) :
    write (cap := cap) i (encode phase (atPoint (Spec.view phase) i)) =
      atView phase (referencePixel phase cap) i := by
  funext st
  obtain ⟨dst,⟨⟩⟩ := st
  unfold atView referencePixel
  rw [pixel_correct]
  let idx := encode phase (atPoint (Spec.view phase) i)
  change (do
    let p ← (do
      let j ← (if h : i < cap then Except.ok (ε := Fault) (⟨i, h⟩ : Fin cap)
                else .error .outOfBounds)
      return elementLocation (Cde.Location.fst (σ := Unit) (α := Vector UInt32 cap)) j)
    let rgb ← lookup backend (σ := region .u32 cap) (fun _ => .ok idx) (dst, ())
    return ((), p.set rgb (dst, ()))) = _
  unfold idx
  rw [lookup_eq]
  split <;> rfl

private def stores (phase : Float) (cap start offset : Nat) :=
  let v := Spec.view phase
  let slots := Numeric.sample phase v.x v.y v.dx v.dy start.toUInt64
  write (cap := cap) (min (start + offset) (width * height)) (field slots offset)

private theorem unfold_fast (phase : Float) (cap i : Nat) :
    atView phase (pixelGroup phase cap) i =
      loop (stores phase cap (min (i * 4) (width * height))) 0 4 := by rfl'

private theorem loop_offset {α : Type} (a b : Nat → α → Except Fault (Unit × α)) (base : Nat)
    (step : ∀ j, j < 4 → a j = b (base + j)) (j n : Nat) (bound : j + n ≤ 4) :
    loop a j n = loop b (base + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop, loop, step j (by omega), ih (j + 1) (by omega), Nat.add_assoc]

private theorem group_eq (phase : Float) (cap i : Nat) (hi : i < groupCount) :
    atView phase (pixelGroup phase cap) i = loop (atView phase (referencePixel phase cap)) (i * 4) 4 := by
  have size := group_count_exact
  have bound : i * 4 + 4 ≤ width * height := by omega
  rw [unfold_fast, Nat.min_eq_left (by omega)]
  refine loop_offset _ _ (i * 4) ?_ 0 4 (by decide)
  intro j hj
  have h64 : width * height < UInt64.size := by decide
  dsimp only [stores]
  rw [Nat.min_eq_left (by omega), sample_eq phase (Spec.view phase) (i * 4) j (by omega) hj]
  exact write_eq phase _

private theorem loop_append {α : Type} (body : Nat → α → Except Fault (Unit × α))
    (start n m : Nat) (st : α) :
    loop body start (n + m) st = (do
      let (_, next) ← loop body start n st
      loop body (start + n) m next) := by
  induction n generalizing start st with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, loop, loop, show start + (n + 1) = start + 1 + n by omega]
    dsimp only
    cases body start st with
    | error e => rfl
    | ok z => exact ih (start + 1) z.2

/-- Regrouping the loop preserves the state and propagates the first fault. -/
private theorem grouped {α : Type} (a b : Nat → α → Except Fault (Unit × α))
    (step : ∀ i, i < groupCount → a i = loop b (i * 4) 4)
    (start n : Nat) (bound : start + n ≤ groupCount) :
    loop a start n = loop b (start * 4) (n * 4) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    funext st
    rw [loop, step start (by omega), ih (start + 1) (by omega),
      show (n + 1) * 4 = 4 + n * 4 by omega, loop_append b (start * 4) 4,
      show (start + 1) * 4 = start * 4 + 4 by omega]

private def render {cap : Nat} (phase : Float) (n m : Nat) (a : Pixel cap) :=
  Kernel.withView backend (σ := region .u32 cap) (fun _ => .ok phase) fun x y dx dy =>
    backend.seq (backend.for_ (backend.index 0) (backend.dim (.fixed n)) (a x y dx dy))
      (backend.ret (backend.sizeOps.toUInt64 (backend.dim (.fixed m))))

private theorem render_eq {cap : Nat} (phase : Float) (init : Vector UInt32 cap)
    (n m : Nat) (a b : Pixel cap)
    (same : loop (atView phase a) 0 n = loop (atView phase b) 0 m) :
    render phase n m a (init, ()) = render phase m m b (init, ()) := by
  unfold render
  rw [view_correct, view_correct]
  let run := fun (body : Nat → Stm (Vector UInt32 cap × Unit) .unit) (k : Nat) => do
    let (_, state) ← loop body 0 k (init, ())
    return (m.toUInt64, state)
  change run (atView phase a) n = run (atView phase b) m
  unfold run
  rw [same]

/-- Regrouping preserves the return value and the entire local state. -/
theorem frame_state_eq (phase : Float) {cap : Nat} (init : Vector UInt32 cap) :
    (model g).source (Reference.dimensions cap) phase (init, ()) =
      (reference g).source (Reference.dimensions cap) phase (init, ()) := by
  rw [ref_eval, fast_eval]
  have all := grouped (atView phase (pixelGroup phase cap)) (atView phase (referencePixel phase cap))
    (group_eq phase cap) 0 groupCount (by omega)
  exact render_eq phase init groupCount (width * height)
    (pixelGroup phase cap) (referencePixel phase cap) all

end LeanGen.Examples.Mandelbrot.Optimized
