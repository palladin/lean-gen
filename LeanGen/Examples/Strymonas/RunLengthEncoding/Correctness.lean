import LeanGen.Examples.Strymonas.RunLengthEncoding.Spec
import LeanGen.Examples.Strymonas.RunLengthEncoding.Kernel
import LeanGen.Examples.ArrayCorrectness

/-! The codec and group counter preserve all cells beyond the returned count. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.RunLengthEncoding

open Semantics Output

variable {cap : Nat}

/-- The native representation of a bit. -/
def bitByte (b : Bool) : UInt8 := if b then 1 else 0

private abbrev enc (cap : Nat) (b : UInt8) :=
  Kernel.encodeStep backend (σ := .local .u8 (cursor .u8 cap))
    (backend.weakenLocal (dest .u8 cap)) (backend.weakenLocal (pos .u8 cap))
    (localOf Cde.Location.fst) (fun _ => .ok b)

private theorem enc_flush (init : Vector UInt8 cap) (pre : List UInt8)
    (z : UInt8) (v : backend.Exp (.local .u8 (cursor .u8 cap)) .u8)
    (x : UInt8) (lt : pre.length < cap) (val : v (z, written init pre) = .ok x) :
    emitCell backend (backend.weakenLocal (dest .u8 cap)) (backend.weakenLocal (pos .u8 cap))
        v (z, written init pre) = .ok ((), z, written init (pre ++ [x])) := by
  simp only [written, filled_snoc init pre x lt, List.length_append, List.length_singleton]
  apply emitCell_correct _ _ _ _ (z, pre.length, (filled init pre).set pre.length x lt, ()) _ lt rfl _ rfl rfl
  change (do
    let a ← v (z, written init pre)
    return ((), z, pre.length, (filled init pre).set pre.length a lt, ())) = _
  rw [val]
  rfl

private theorem enc_walk (init : Vector UInt8 cap) (bits : List Bool) (z : Nat) (hz : z < 255)
    (pre : List UInt8) (fits : (pre ++ Spec.encode.go z bits).length ≤ cap) :
    ∃ last : UInt8, walk (enc cap) (bits.map bitByte) (z.toUInt8, written init pre) =
      .ok ((), last, written init (pre ++ Spec.encode.go z bits)) := by
  induction bits generalizing z pre with
  | nil => exact ⟨z.toUInt8, by simp [walk, Spec.encode.go]⟩
  | cons bit bits ih =>
    cases bit with
    | true =>
      simp only [Spec.encode.go] at fits ⊢
      have lt : pre.length < cap := by simp at fits; omega
      obtain ⟨last,h⟩ := ih 0 (by decide) (pre ++ [z.toUInt8]) (by simpa using fits)
      refine ⟨last, ?_⟩
      simp only [List.map_cons, walk]
      have step : enc cap 1 (z.toUInt8, written init pre) =
          .ok ((), 0, written init (pre ++ [z.toUInt8])) := by
        change (do
          let (_, s) ← emitCell backend (backend.weakenLocal (dest .u8 cap))
            (backend.weakenLocal (pos .u8 cap))
            (backend.dref (localOf (Γ := .local .u8 (cursor .u8 cap)) (t := .u8) Cde.Location.fst))
            (z.toUInt8, written init pre)
          return ((), (0 : UInt8), s.2)) = _
        rw [enc_flush _ _ _ _ z.toUInt8 lt rfl]
        rfl
      simp only [show bitByte true = 1 from rfl, step, bind_ok]
      simpa using h
    | false =>
      by_cases last : z + 1 = 255
      · have : z = 254 := by omega
        subst z
        simp [Spec.encode.go] at fits ⊢
        have lt : pre.length < cap := by omega
        obtain ⟨endZ,h⟩ := ih 0 (by decide) (pre ++ [255]) (by simp; omega)
        have step : enc cap 0 (254, written init pre) =
            .ok ((), 0, written init (pre ++ [255])) := by
          change (do
            let (_, s) ← emitCell backend (backend.weakenLocal (dest .u8 cap))
              (backend.weakenLocal (pos .u8 cap))
              (backend.lit (σ := .local .u8 (cursor .u8 cap)) 255) (254, written init pre)
            return ((), (0 : UInt8), s.2)) = _
          rw [enc_flush _ _ _ _ 255 lt rfl]
          rfl
        refine ⟨endZ, ?_⟩
        simp only [walk, show bitByte false = 0 from rfl, step, bind_ok]
        simpa using h
      · simp only [Spec.encode.go, beq_iff_eq, ite_eq_right last] at fits ⊢
        have ne : z.toUInt8 ≠ 254 := by
          intro h
          have := congrArg UInt8.toNat h
          simp [Nat.mod_eq_of_lt (show z < 256 by omega)] at this
          omega
        have step : enc cap 0 (z.toUInt8, written init pre) =
            .ok ((), (z+1).toUInt8, written init pre) := by
          simp only [enc, Kernel.encodeStep, equal_apply, dref_localOf, lit_apply, bind_ok,
            pure_eq_ok, Cde.Location.fst]
          change (if (0 : UInt8) == 1 then _ else if z.toUInt8 == 254 then _ else _) = _
          simp only [show ((0 : UInt8) == 1) = false by decide, beq_iff_eq, ne, ite_false,
            Bool.false_eq_true]
          rw [show (z+1).toUInt8 = z.toUInt8 + 1 by simp [UInt8.ofNat_add]]
          rfl
        simp only [List.map_cons, walk, show bitByte false = 0 from rfl, step, bind_ok]
        exact ih (z+1) (by omega) pre fits

theorem encode_correct (bits : List Bool) (fits : (Spec.encode bits).length ≤ cap) :
    Writes (Kernel.encode backend (array (t := .u8) (bits.map bitByte).toArray) (buffer .u8 cap))
      (Spec.encode bits) := by
  apply withOutput_written _ fits
  intro init
  obtain ⟨z,h⟩ := enc_walk init bits 0 (by decide) [] (by simpa [Spec.encode] using fits)
  simp only [withLocal_apply, lit_apply, bind_ok, forArray]
  simp only [List.nil_append, written, List.length_nil, filled_nil] at h
  change (do let (_, _, u) ← walk (enc cap) (bits.map bitByte) (Nat.toUInt8 0, 0, init, ()); return ((),u)) = _
  rw [h]
  rfl

private abbrev putBit (cap : Nat) (x : UInt8) :=
  emitCell backend (dest .u8 cap) (pos .u8 cap) (backend.lit x)

private theorem putBit_ok (init : Vector UInt8 cap) (pre : List UInt8)
    (x : UInt8) (lt : pre.length < cap) :
    putBit cap x (written init pre) = .ok ((), written init (pre ++ [x])) := by
  simp only [written, filled_snoc init pre x lt, List.length_append, List.length_singleton]
  exact emitCell_correct _ _ _ _ (pre.length, (filled init pre).set pre.length x lt, ()) _ lt rfl rfl rfl rfl

private theorem zeros_ok (init : Vector UInt8 cap) (count start : Nat) (pre : List UInt8)
    (fits : pre.length + count ≤ cap) :
    loop (fun _ => putBit cap 0) start count (written init pre) =
      .ok ((), written init (pre ++ List.replicate count 0)) := by
  induction count generalizing start pre with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop, putBit_ok init pre 0 (by omega), bind_ok]
    rw [ih _ _ (by simp; omega)]
    simp [List.replicate_succ]

private abbrev dec (cap : Nat) (b : UInt8) :=
  Kernel.decodeStep backend (dest .u8 cap) (pos .u8 cap) (fun _ => .ok b)

private theorem dec_walk (init : Vector UInt8 cap) (bytes : List UInt8) (pre : List UInt8)
    (fits : (pre ++ (Spec.decode bytes).map bitByte).length ≤ cap) :
    walk (dec cap) bytes (written init pre) =
      .ok ((), written init (pre ++ (Spec.decode bytes).map bitByte)) := by
  induction bytes generalizing pre with
  | nil => simp [Spec.decode, walk]
  | cons b bytes ih =>
    let zs := List.replicate b.toNat (0 : UInt8)
    have h : (Spec.decode (b :: bytes)).map bitByte =
        zs ++ (if b == 255 then [] else [1]) ++ (Spec.decode bytes).map bitByte := by
      simp only [Spec.decode, List.flatMap_cons, List.map_append, List.map_replicate]
      split <;> rfl
    rw [h] at fits ⊢
    have le : pre.length + b.toNat ≤ cap := by simp [zs] at fits; omega
    have step : dec cap b (written init pre) =
        .ok ((), written init (pre ++ zs ++ (if b == 255 then [] else [1]))) := by
      change (do
        let (_, s) ← loop (fun _ => putBit cap 0) 0 b.toNat (written init pre)
        if b == 255 then return ((),s) else putBit cap 1 s) = _
      simp only [zeros_ok init _ _ pre le, bind_ok]
      split
      · simp [zs]
      · rename_i hne
        rw [ite_eq_right hne] at fits
        exact putBit_ok _ _ _ (by simp [zs] at fits ⊢; omega)
    simp only [walk, step, bind_ok]
    rw [ih _ (by simpa only [List.append_assoc] using fits)]
    simp only [List.append_assoc]

theorem decode_correct (bytes : List UInt8) (fits : (Spec.decode bytes).length ≤ cap) :
    Writes (Kernel.decode backend (array (t := .u8) bytes.toArray) (buffer .u8 cap))
      ((Spec.decode bytes).map bitByte) := by
  apply withOutput_written _ (by simpa using fits)
  intro init
  rw [weaken_array, forArray, List.toList_toArray]
  simpa only [written, List.length_nil, filled_nil, List.nil_append] using
    dec_walk init bytes [] (by simpa using fits)

/-- The two words of each group are adjacent in the output. -/
def groupWords (pairs : List (UInt64 × Nat)) : List UInt64 :=
  pairs.flatMap fun (x,n) => [x, n.toUInt64]

private abbrev groups (cap : Nat) :=
  Cde.Region.local .u64 (.local .u64 (cursor .u64 cap))

private abbrev value (cap : Nat) : backend.Local (groups cap) .u64 :=
  backend.weakenLocal (localOf Cde.Location.fst)

private abbrev count (cap : Nat) : backend.Local (groups cap) .u64 :=
  localOf Cde.Location.fst

private abbrev flush (cap : Nat) :=
  Kernel.flushGroup backend (backend.weakenLocal (backend.weakenLocal (dest .u64 cap)))
    (backend.weakenLocal (backend.weakenLocal (pos .u64 cap))) (value cap) (count cap)

private abbrev groupStep (cap : Nat) (x : UInt64) :=
  Kernel.countStep backend (value cap) (count cap) (flush cap) (fun _ => .ok x)

private theorem flush_ok (init : Vector UInt64 cap) (pre : List UInt64)
    (n v : UInt64) (fits : pre.length + 2 ≤ cap) :
    flush cap (n,v,written init pre) = .ok ((), n,v,written init (pre ++ [v,n])) := by
  let emit := emitCell backend (σ := groups cap)
    (backend.weakenLocal (backend.weakenLocal (dest .u64 cap)))
    (backend.weakenLocal (backend.weakenLocal (pos .u64 cap)))
  have first : emit (backend.dref (value cap)) (n,v,written init pre) =
      .ok ((),n,v,written init (pre ++ [v])) := by
    have lt : pre.length < cap := by omega
    simp only [written, filled_snoc init pre v lt, List.length_append, List.length_singleton]
    exact emitCell_correct _ _ _ _ (n,v,pre.length,(filled init pre).set pre.length v lt, ()) _ lt
      rfl rfl rfl rfl
  change (do
    let (_,s) ← emit (backend.dref (value cap)) (n,v,written init pre)
    emit (backend.dref (count cap)) s) = _
  simp only [first, bind_ok]
  have lt : (pre ++ [v]).length < cap := by simp; omega
  rw [show pre ++ [v,n] = (pre ++ [v]) ++ [n] by simp]
  unfold written
  rw [filled_snoc _ _ _ lt, List.length_append (as := pre ++ [v])]
  exact emitCell_correct _ _ _ _
    (n,v,(pre ++ [v]).length,(filled init (pre ++ [v])).set _ n lt, ()) _ lt rfl rfl rfl rfl

private theorem group_walk (init : Vector UInt64 cap) (xs : List UInt64)
    (v : UInt64) (n : Nat) (pre : List UInt64)
    (fits : (pre ++ groupWords (Spec.apples.go v n xs)).length ≤ cap) :
    ∃ c a : UInt64, (do
      let (_,s) ← walk (groupStep cap) xs (n.toUInt64,v,written init pre)
      flush cap s) = .ok ((), c,a,written init (pre ++ groupWords (Spec.apples.go v n xs))) := by
  induction xs generalizing v n pre with
  | nil =>
    simp [Spec.apples.go, groupWords] at fits
    exact ⟨_,_,flush_ok init pre n.toUInt64 v fits⟩
  | cons x xs ih =>
    by_cases same : x = v
    · subst x
      simp only [Spec.apples.go, beq_self_eq_true, ite_true] at fits ⊢
      have step : groupStep cap v (n.toUInt64,v,written init pre) =
          .ok ((), (n+1).toUInt64,v,written init pre) := by
        change (if v == v then _ else _) = _
        rw [beq_self_eq_true, show (n+1).toUInt64 = n.toUInt64 + 1 by simp [UInt64.ofNat_add]]
        rfl
      simp only [walk, step, bind_ok]
      exact ih v (n+1) pre fits
    · simp only [Spec.apples.go, beq_iff_eq, ite_eq_right same] at fits ⊢
      have step : groupStep cap x (n.toUInt64,v,written init pre) =
          .ok ((), 1,x,written init (pre ++ [v,n.toUInt64])) := by
        change (if x == v then _ else (do
          let (_,s) ← flush cap (n.toUInt64,v,written init pre)
          return ((),(1 : UInt64),x,s.2.2))) = _
        simp only [beq_iff_eq, ite_eq_right same, flush_ok init pre n.toUInt64 v
          (by simp [groupWords] at fits; omega), bind_ok, pure_eq_ok]
      simp only [walk, step, bind_ok]
      rw [show groupWords ((v,n) :: Spec.apples.go x 1 xs) =
        [v,n.toUInt64] ++ groupWords (Spec.apples.go x 1 xs) from rfl, ← List.append_assoc]
      exact ih x 1 _ (by simpa [groupWords] using fits)

theorem apples_correct (xs : List UInt64) (fits : (groupWords (Spec.apples xs)).length ≤ cap) :
    Writes (Kernel.apples backend (array (t := .u64) xs.toArray) (buffer .u64 cap))
      (groupWords (Spec.apples xs)) := by
  apply withOutput_written _ fits
  intro init
  cases xs with
  | nil => simp [Spec.apples, groupWords, written]
  | cons x xs =>
    have h : Spec.apples.go x 0 (x :: xs) = Spec.apples (x :: xs) := by
      simp [Spec.apples.go, Spec.apples]
    obtain ⟨c,a,run⟩ := group_walk init (x :: xs) x 0 [] (by simpa [h] using fits)
    simp only [h, List.nil_append, written, List.length_nil, filled_nil] at run
    simp only [indexLt_apply, index_apply, List.size_toArray,
      List.length_cons, Nat.zero_lt_succ, decide_true, bind_ok, pure_eq_ok, ite_true,
      withLocal_apply, getAtIndex_array, List.getElem?_toArray, List.getElem?_cons_zero,
      readElement, Option.elim_some, lit_apply, forArray]
    change (do
      let u ← (do
        let r ← (do
          let (_,s) ← walk (groupStep cap) (x :: xs) ((0 : Nat).toUInt64,x,0,init,())
          flush cap s)
        return ((),r.2.2))
      return ((),u.2.2)) = _
    rw [run]
    rfl

end LeanGen.Examples.Strymonas.RunLengthEncoding
