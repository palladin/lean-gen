import LeanGen.Examples.Mandelbrot.Proofs.Evaluation
import LeanGen.Examples.Mandelbrot.Proofs.Frame

/-! Each group of four pixels gives the same four calls on any semantic canvas.
Specializing to checked stores recovers the reference kernel, including bounds faults. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Optimized
open Semantics Output

theorem group_count_exact : groupCount * 4 = width * height := by decide

theorem ref_eval (phase : Float) (cap : Nat) (init : Vector UInt32 cap) :
    Reference.source (Reference.dimensions cap) phase (init, ()) =
      Kernel.frame backend (fun _ => .ok phase) (buffer .u32 cap) (init, ()) := by rfl'

private abbrev ops := interpreter ()

private theorem fast_eval (phase : Float) (cap : Nat) (init : Vector UInt32 cap) :
    source (Reference.dimensions cap) phase (init, ()) =
      frame ops scalar (fun _ => .ok phase) (buffer .u32 cap) (init, ()) := by rfl'

private def encode (phase : Float) (z : Spec.Orbit) : UInt64 :=
  if z.count == limit then 256 else (Spec.slot phase z).toUInt64

private theorem orbit_eq (phase : Float) (cx cy : Float32) (fuel : Nat)
    (x y : Float32) (n : UInt32) :
    Numeric.orbit phase cx cy fuel x y n =
      encode phase (Spec.iterate ⟨cx, cy⟩ fuel ⟨n, ⟨x, y⟩⟩) := by
  induction fuel generalizing x y n with
  | zero => rfl
  | succ fuel ih =>
    rw [Numeric.orbit, Spec.iterate]
    dsimp only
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
    dsimp only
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
    dsimp only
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
  Spec.orbit (v.point i) limit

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

private theorem lookup_eq {mem : Type} {s : Cde.Region}
    (st : s.denoteWith (.ofEnv (fun _ => 0) mem)) (phase : Float) (z : Spec.Orbit) :
    lookup (frameSemantics mem) (fun _ => .ok (encode phase z)) st = .ok (Spec.color phase z) := by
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
      (frameSemantics mem).staticGet (σ := s) (⟨palette⟩ : Cde.StaticArray .u32 256)
        ((frameSemantics mem).byteIndex (fun _ => .ok slot.toUInt64.toUInt8)) st) = _
    rw [ne, UInt8.toUInt8_toUInt64]
    exact table_read (mem := mem) (σ := s) palette st slot

private theorem loop_offset {α : Type} (a b : Nat → α → Except Fault (Unit × α)) (base : Nat)
    (step : ∀ j, j < 4 → a j = b (base + j)) (j n : Nat) (bound : j + n ≤ 4) :
    loop a j n = loop b (base + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop, loop, step j (by omega), ih (j + 1) (by omega), Nat.add_assoc]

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

section Canvas

variable {mem : Type} {σ : Cde.Region} (initial : mem)
    (canvas : Kernel.Surface (frameSemantics mem) σ) (phase : Float)

private def group (i : Nat) :=
  let v := Spec.view phase
  pixels (interpreter initial) scalar canvas (fun _ => .ok phase)
    (fun _ => .ok v.x) (fun _ => .ok v.y) (fun _ => .ok v.dx) (fun _ => .ok v.dy)
    (fun _ => .ok i)

private def stores (start offset : Nat) :=
  let v := Spec.view phase
  let slots := Numeric.sample phase v.x v.y v.dx v.dy start.toUInt64
  canvas.putPixel (fun _ => .ok (min (start + offset) (width * height)))
    (lookup (frameSemantics mem) (fun _ => .ok (field slots offset)))

private theorem unfold_fast (i : Nat) :
    group initial canvas phase i =
      loop (stores canvas phase (min (i * 4) (width * height))) 0 4 := by rfl'

/-- The canvas observes one index and its corresponding specified color. -/
def put (i : Nat) :=
  canvas.putPixel (fun _ => .ok i) (fun _ => .ok (Spec.pixel (Spec.view phase) phase i))

private theorem group_eq (i : Nat) (hi : i < groupCount) :
    group initial canvas phase i = loop (put canvas phase) (i * 4) 4 := by
  have size := group_count_exact
  have bound : i * 4 + 4 ≤ width * height := by omega
  rw [unfold_fast, Nat.min_eq_left (by omega)]
  refine loop_offset _ _ (i * 4) ?_ 0 4 (by decide)
  intro j hj
  have h64 : width * height < UInt64.size := by decide
  dsimp only [stores, put]
  rw [Nat.min_eq_left (by omega), sample_eq phase (Spec.view phase) (i * 4) j (by omega) hj]
  congr 1
  funext st
  exact lookup_eq (mem := mem) (s := σ) st phase _

set_option maxRecDepth 8192 in
/-- The optimized kernel visits every pixel in order, even when the canvas
can observe repeated writes or the order in which they occur. -/
theorem paint_eq (st : σ.denoteWith (.ofEnv (fun _ => 0) mem)) :
    paint (interpreter initial) scalar canvas (fun _ => .ok phase) st =
      (do let (_, state) ← loop (put canvas phase) 0 (width * height) st
          return ((width * height).toUInt64, state)) := by
  unfold paint
  rw [view_correct]
  have all := grouped _ _ (group_eq initial canvas phase) 0 groupCount (by omega)
  rw [group_count_exact] at all
  change (do let (_, state) ← loop (group initial canvas phase) 0 groupCount st
             return ((width * height).toUInt64, state)) = _
  rw [all]

end Canvas

private theorem put_eq (phase : Float) (cap : Nat) :
    put (mem := Unit) (Kernel.bufferCanvas ops (buffer .u32 cap)) phase =
      (let v := Spec.view phase
       fun i => Kernel.pixel backend (Kernel.orbitCanvas backend (buffer .u32 cap))
         (fun _ => .ok phase) (fun _ => .ok v.x) (fun _ => .ok v.y)
         (fun _ => .ok v.dx) (fun _ => .ok v.dy) (fun _ => .ok i)) := by
  funext i st
  obtain ⟨dst,⟨⟩⟩ := st
  dsimp only
  rw [pixel_correct]
  change (do
    let p ← (do
      let j ← (if h : i < cap then Except.ok (ε := Fault) (⟨i, h⟩ : Fin cap)
                else .error .outOfBounds)
      return elementLocation (Cde.Location.fst (σ := Unit) (α := Vector UInt32 cap)) j)
    return ((), p.set (Spec.pixel (Spec.view phase) phase i) (dst, ()))) = _
  split <;> rfl

private theorem reference_render (phase : Float) {cap : Nat} (init : Vector UInt32 cap)
    (n : Nat) :
    (Kernel.withView backend (σ := region .u32 cap) (fun _ => .ok phase) fun x y dx dy =>
      let size := backend.dim (.fixed n)
      let canvas := Kernel.orbitCanvas backend (buffer .u32 cap)
      let body := Kernel.pixel backend canvas (fun _ => .ok phase) x y dx dy
      backend.seq (backend.for_ (backend.index 0) size body)
        (backend.ret (backend.sizeOps.toUInt64 size))) (init, ()) =
      (do let (_, state) ← loop (put (mem := Unit)
            (Kernel.bufferCanvas ops (buffer .u32 cap)) phase) 0 n (init, ())
          return (n.toUInt64, state)) := by
  rw [put_eq, view_correct]
  rfl

/-- Regrouping preserves the return value and the entire local state. -/
theorem frame_state_eq (phase : Float) {cap : Nat} (init : Vector UInt32 cap) :
    source (Reference.dimensions cap) phase (init, ()) =
      Reference.source (Reference.dimensions cap) phase (init, ()) := by
  rw [ref_eval, fast_eval]
  rw [frame, paint_eq]
  exact (reference_render phase init (width * height)).symm

end LeanGen.Examples.Mandelbrot.Optimized
