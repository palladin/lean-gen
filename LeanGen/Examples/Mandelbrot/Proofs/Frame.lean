import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Semantics.Proc
import LeanGen.Semantics.StaticArray
import LeanGen.Examples.ArrayCorrectness

/-! The reference orbit, palette lookup and camera agree with the specification.
The final loop lemma lifts a single pixel write to a frame. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

open Semantics

variable {α : Type}

private abbrev State (α : Type) := UInt32 × (Float32 × Float32 × Unit) × α

private def test (limit : UInt32) : Exp (State α) .bool := fun s =>
  let x := s.2.1.1
  let y := s.2.1.2.1
  let r2 := x * x + y * y
  if decide (s.1 < limit) then
    if decide (r2 < 4) then .ok true else .ok (r2 == 4)
  else .ok false

private def step (cx cy : Float32) : Stm (State α) .unit := fun s =>
  let x := s.2.1.1
  let y := s.2.1.2.1
  .ok ((), s.1 + 1, (x * x - y * y + cx, x * y + y * x + cy, ()), s.2.2)

private theorem test_eq (s : α) (limit i : UInt32) (x y : Float32) :
    test limit (i, (x,y,()), s) = .ok (decide (i < limit) && (⟨x, y⟩ : Spec.Complex).inDisk) := by
  by_cases count : i < limit <;> by_cases inside : x * x + y * y < 4 <;>
    simp [test, Spec.Complex.inDisk, Spec.Complex.normSq, count, inside]

private def finished (state : Spec.Orbit) (s : α) : State α :=
  (state.count, (state.z.re, state.z.im, ()), s)

/-- The remaining budget plus the counter is the limit. In particular every
taken step increments the unsigned counter without wrapping. -/
private theorem orbit (s : α) (cx cy : Float32) (limit : UInt32) (fuel : Nat)
    (x y : Float32) (i : UInt32) (h : i.toNat + fuel = limit.toNat) :
    whileLoop (test limit) (step cx cy) (i, (x,y,()), s) =
      .ok ((), finished (Spec.iterate ⟨cx, cy⟩ fuel ⟨i, ⟨x, y⟩⟩) s) := by
  induction fuel generalizing x y i with
  | zero =>
    have done : ¬ i < limit := by rw [UInt32.lt_iff_toNat_lt]; omega
    exact whileLoop_stop _ _ _ (by rw [test_eq]; simp [done])
  | succ fuel ih =>
    have more : i < limit := by rw [UInt32.lt_iff_toNat_lt]; omega
    rw [Spec.iterate]
    dsimp only
    split
    next inside =>
      have next : (i + 1).toNat + fuel = limit.toNat := by
        have bound : limit.toNat < 2 ^ 32 := limit.toNat_lt_size
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt] <;> omega
      have result := ih (x * x - y * y + cx) (x * y + y * x + cy) (i + 1) next
      exact (whileLoop_step _ _ _ _ (by rw [test_eq]; simp [more, inside]) rfl).trans result
    next outside =>
      exact whileLoop_stop _ _ _ (by rw [test_eq]; simp [outside])

variable {σ : Cde.Region} {r : Cde.Ty}

private def number (s : (Kernel.Inner σ).denote) : Except Fault UInt32 := .ok s.1

private def point (σ : Cde.Region) : backend.C32 (Kernel.Inner σ) :=
  backend.complex (fun s => .ok s.2.1.1) (fun s => .ok s.2.1.2.1)

/-- The loop preserves its enclosing storage. The consumer sees the exact
terminal count and complex value, then both locals go out of scope. -/
private theorem orbit_correct [Cde.Live σ r] (cx cy : Float32) (budget : UInt32) (s : σ.denote)
    (finish : backend.Exp (Kernel.Inner σ) .u32 → backend.C32 (Kernel.Inner σ) →
      backend.Stm (Kernel.Inner σ) r) :
    Kernel.orbit backend (fun _ => .ok cx) (fun _ => .ok cy) (fun _ => .ok budget) finish s =
      (do
        let p ← finish (number (σ := σ)) (point σ)
          (finished (Spec.orbit ⟨cx, cy⟩ budget) s)
        pure (p.1, p.2.2.2)) := by
  change (do
    let out ← (do
      let out ← (do
        let l ← whileLoop (test budget) (step cx cy) (0, (0,0,()), s)
        finish (number (σ := σ)) (point σ) l.2)
      pure (out.1, out.2.2))
    pure (out.1, out.2.2)) = _
  rw [orbit s cx cy budget budget.toNat 0 0 0 (by simp), bind_ok, ← Spec.orbit]
  cases finish (number (σ := σ)) (point σ)
    (finished (Spec.orbit ⟨cx, cy⟩ budget) s) <;> rfl

theorem escape_eval (cx cy : Float32) (limit : UInt32) :
    Kernel.escape backend (fun _ => .ok cx) (fun _ => .ok cy) (fun _ => .ok limit) () =
      .ok (Spec.escape cx cy limit, ()) := by
  rw [Kernel.escape, orbit_correct]
  rfl

/-- The image dimensions are fixed. The enclosing state can be a framebuffer,
an effect trace, or both. -/
abbrev frameSemantics (memory : Type) := backendWith (fun _ => 0) memory

theorem table_read {mem : Type} (palette : Vector UInt32 256)
    (s : σ.denoteWith (.ofEnv (fun _ => 0) mem)) (k : UInt8) :
    (frameSemantics mem).staticGet (⟨palette⟩ : Cde.StaticArray .u32 256)
      ((frameSemantics mem).byteIndex (fun _ => .ok k)) s = .ok (palette[k.toNat]'k.toNat_lt_size) := by
  rw [static_get]
  change readElement palette.toArray[k.toNat]? = _
  rw [Array.getElem?_eq_getElem (by simpa using k.toNat_lt_size : k.toNat < palette.toArray.size)]
  rfl

open Output

variable {cap : Nat}

private def storePixel (i : Nat) (rgb : backend.Exp (Kernel.Inner (region .u32 cap)) .u32) :=
  backend.arraySet (backend.weakenLocal (τ := .u32) (backend.weakenLocal (τ := .c32)
    (buffer .u32 cap))) (backend.checkFin (.fixed cap) (fun _ => .ok i)) rgb

private theorem color_correct (phase : Float) (z : Spec.Orbit) (dst : Vector UInt32 cap)
    (i : Nat) :
    Kernel.color backend (fun _ => .ok phase) (number (σ := region .u32 cap)) (point _)
      (storePixel i) (finished z (dst, ())) =
      (if hi : i < cap then .ok ((), finished z (dst.set i (Spec.color phase z) hi, ()))
       else .error .outOfBounds) := by
  let slot := Spec.slot phase z
  let s := finished z (dst, ())
  let get := backend.staticGet (σ := Kernel.Inner (region .u32 cap))
    (⟨palette⟩ : Cde.StaticArray .u32 256) (backend.byteIndex (fun _ => .ok slot))
  change (if z.count == limit then storePixel i (fun _ => .ok 0x030510) s else
    storePixel i get s) = _
  have write (rgb : backend.Exp (Kernel.Inner (region .u32 cap)) .u32) (x : UInt32)
      (value : rgb s = .ok x) :
      storePixel i rgb s =
        (if hi : i < cap then .ok ((), finished z (dst.set i x hi, ())) else .error .outOfBounds) := by
    change (do
      let p ← (do
        let j ← (if h : i < cap then Except.ok (ε := Fault) (⟨i, h⟩ : Fin cap)
                  else .error .outOfBounds)
        return elementLocation (Cde.Location.fst (σ := Unit) (α := Vector UInt32 cap)) j)
      let v ← rgb s
      return ((), (Cde.Suffix.location (types := .ofEnv (fun _ => 0) Unit)
        (home := region .u32 cap) (σ := Kernel.Inner (region .u32 cap))
        (.under (.under .here)) p).set v s)) = _
    by_cases hi : i < cap
    · rw [dite_eq_left hi, value, dite_eq_left hi]; rfl
    · rw [dite_eq_right hi, dite_eq_right hi]; rfl
  rw [Spec.color]
  split
  · exact write _ _ rfl
  · exact write get _ (table_read (mem := Unit) (σ := Kernel.Inner (region .u32 cap)) palette s slot)

theorem pixel_correct (phase : Float) (v : Spec.View)
    (dst : Vector UInt32 cap) (i : Nat) :
    Kernel.pixel backend (Kernel.orbitCanvas backend (buffer .u32 cap)) (fun _ => .ok phase)
      (fun _ => .ok v.x) (fun _ => .ok v.y) (fun _ => .ok v.dx) (fun _ => .ok v.dy)
      (fun _ => .ok i) (dst, ()) =
      (if hi : i < cap then .ok ((), dst.set i (Spec.pixel v phase i) hi, ()) else .error .outOfBounds) := by
  let c := v.point i
  change Kernel.orbit (σ := region .u32 cap) (r := .unit) backend (fun _ => .ok c.re)
    (fun _ => .ok c.im) (fun _ => .ok limit)
    (fun n z => Kernel.color backend (fun _ => .ok phase) n z (storePixel i)) (dst, ()) = _
  rw [orbit_correct, color_correct]
  split <;> rfl

private theorem smooth_correct {mem : Type} (lo hi x : Float) :
    Kernel.smooth (frameSemantics mem) (σ := σ) lo hi (fun _ => .ok x) =
    (fun _ => .ok (Spec.smooth lo hi x)) := by
  let u := (x - lo) / (hi - lo)
  let C := frameSemantics mem
  let f : C.Exp σ .f64 := fun _ =>
    if u < 0 then .ok 0 else if u > 1 then .ok 1 else .ok u
  change C.mul (C.mul f f) (C.sub (C.lit 3) (C.mul (C.lit 2) f)) = _
  unfold Spec.smooth
  dsimp only [f, u]
  split <;> first | rfl | split <;> rfl

theorem view_correct {mem : Type} (phase : Float) (s : σ.denoteWith (.ofEnv (fun _ => 0) mem))
    (body : let E := (frameSemantics mem).Exp σ .f64
            E → E → E → E → (frameSemantics mem).Stm σ .u64) :
    Kernel.withView (frameSemantics mem) (fun _ => .ok phase) body s =
    body (fun _ => .ok (Spec.view phase).x) (fun _ => .ok (Spec.view phase).y)
      (fun _ => .ok (Spec.view phase).dx) (fun _ => .ok (Spec.view phase).dy) s := by
  simp only [Kernel.withView, smooth_correct]
  rfl

theorem render_correct (phase : Float) (n : Nat) (fits : n ≤ cap) :
    Writes (Kernel.withView backend (σ := region .u32 cap) (fun _ => .ok phase) fun x y dx dy =>
      let size := backend.dim (.fixed n)
      let canvas := Kernel.orbitCanvas backend (buffer .u32 cap)
      let body := Kernel.pixel backend canvas (fun _ => .ok phase) x y dx dy
      backend.seq (backend.for_ (backend.index 0) size body) (backend.ret (backend.sizeOps.toUInt64 size)))
      (Array.ofFn fun i : Fin n => Spec.pixel (Spec.view phase) phase i.val).toList := by
  let v := Spec.view phase
  let pixels := Array.ofFn fun i : Fin n => Spec.pixel v phase i.val
  let canvas := Kernel.orbitCanvas backend (buffer .u32 cap)
  let body := fun i : Nat => Kernel.pixel backend canvas (fun _ => .ok phase)
    (fun _ => .ok v.x) (fun _ => .ok v.y) (fun _ => .ok v.dx) (fun _ => .ok v.dy)
    (fun _ => .ok i)
  have size : pixels.toList.length = n := by simp [pixels]
  have bound : pixels.toList.length ≤ cap := by rwa [size]
  have step (i : Nat) (hi : i < pixels.toList.length) (dst : Vector UInt32 cap) :
      body i (dst, ()) = .ok ((), dst.set i pixels.toList[i]
        (Nat.lt_of_lt_of_le hi bound), ()) := by
    rw [Array.getElem_toList]
    simp only [pixels, Array.getElem_ofFn]
    exact (pixel_correct phase v dst i).trans (dite_eq_left (Nat.lt_of_lt_of_le hi bound))
  intro init
  obtain ⟨dst, h, eq⟩ := loop_writes (k := .u32) pixels.toList bound body step init
  refine ⟨dst, ?_, eq⟩
  rw [view_correct]
  rw [size] at h ⊢
  change (do
    let (_, state) ← loop body 0 n (init, ())
    return (n.toUInt64, state)) = _
  rw [h]
  rfl

end LeanGen.Examples.Mandelbrot
