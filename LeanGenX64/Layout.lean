import LeanGenX64.Lower
import LeanGen.Kraken.Runtime
import Std.Data.TreeSet

/-! Validate the expanded x86-64 instructions, including private division labels
and the external entries used by the Kraken runner. -/

set_option autoImplicit false

namespace LeanGen.X64

def helpers := [("lean_gen_cast", Runtime.cast),
  ("lean_gen_f32", Runtime.f32), ("lean_gen_f64", Runtime.f64)]

/-- Non-executable sentinel words prevent fallthrough into an external entry.
The stop label denotes the return address supplied to the kernel. -/
def boundaryWord : Directive := .word 4 (.int64 0)

def boundaries : Program :=
  [.label "abort", boundaryWord, .label ".L_stop", boundaryWord] ++
    helpers.flatMap fun (name, _) => [.label name, boundaryWord]

namespace CodeLayout

/-- A position-independent upper bound on the sizes used by Kraken's model. -/
private def width : Directive → Nat
  | .label _ => 0
  | .byteArray data => data.size
  | .word bytes _ => bytes
  | .instr (.regular _ _ (.nop n)) => max 1 n
  | .instr _ => 15

def bound (p : Program) := (p.map width).sum

@[instance_reducible] def placement (p : Program) : Kraken.Layout p where
  start := (hash p).toInt64 <<< 16
  instrSize i := match p[i]? with
    | some (.instr instr) => instr.fakeSize (hash p)
    | _ => 1
  instrSize_pos i := by
    split
    · unfold Instr.fakeSize
      split <;> omega
    · omega

private theorem fakeSize_le (instr : Instr) (seed : UInt64) :
    instr.fakeSize seed ≤ width (.instr instr) := by
  unfold Instr.fakeSize
  split
  · exact Nat.le_refl _
  · have h : (hash (seed, instr) % 15).toNat < 15 := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ (by decide)
    have h' : width (.instr instr) = 15 := by unfold width; split <;> simp_all
    rw [h']
    omega

private theorem sum_le {xs ys : List Nat} (hlen : xs.length = ys.length)
    (le : ∀ i (hi : i < xs.length) (hj : i < ys.length), xs[i] ≤ ys[i]) :
    xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact Nat.add_le_add (le 0 (by simp) (by simp))
        (ih (Nat.succ.inj hlen) fun i hi hj => le (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))

private theorem size_le (p : Program) :
    @Kraken.Program.size _ _ p (placement p) ≤ bound p := by
  letI := placement p
  unfold Kraken.Program.size bound
  apply sum_le (by simp)
  intro i hi _
  simp only [List.length_mapIdx] at hi
  rw [List.getElem_mapIdx, List.getElem_map, Kraken.Layout.size, List.getElem?_eq_getElem hi]
  cases hx : p[i] with
  | instr instr =>
    change (match p[i]? with
      | some (.instr op) => op.fakeSize (hash p)
      | _ => 1) ≤ _
    rw [List.getElem?_eq_getElem hi, hx]
    exact fakeSize_le instr _
  | _ => exact Nat.le_refl _

structure Valid (p : Program) : Prop where
  fits : bound p < 2^64
  unique : (Kraken.Program.labels p).Nodup

variable {p q : Program}

theorem Valid.prefix (h : Valid (p ++ q)) : Valid p := by
  obtain ⟨fits, unique⟩ := h
  simp only [bound, List.map_append, List.sum_append] at fits
  rw [Kraken.Program.labels, List.filterMap_append, List.nodup_append] at unique
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right ..) fits, unique.1⟩

@[instance_reducible] def Valid.layout (h : Valid p) : Kraken.WellFormedLayout p where
  toLayout := placement p
  no_overflow := Nat.lt_of_le_of_lt (size_le p) h.fits
  unique_labels := h.unique

theorem Valid.fakeLayout_eq (h : Valid p) :
    Program.fakeLayout p = Kraken.Layout.apply p h.layout.toLayout := rfl

private def uniqueLabels (seen : Std.TreeSet String) : List String → Bool
  | [] => true
  | x :: xs => !seen.contains x && uniqueLabels (seen.insert x) xs

private theorem uniqueLabels_iff (xs : List String) (seen : Std.TreeSet String) :
    uniqueLabels seen xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [uniqueLabels]
  | cons x xs ih =>
    simp only [uniqueLabels, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ih, List.nodup_cons, List.forall_mem_cons,
      Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
    constructor
    · rintro ⟨fresh, nodup, rest⟩
      exact ⟨⟨fun h => rest x h (.inl rfl), nodup⟩, fresh, fun y hy h => rest y hy (.inr h)⟩
    · rintro ⟨⟨fresh, nodup⟩, old, rest⟩
      refine ⟨old, nodup, ?_⟩
      rintro y hy (rfl | mem)
      · exact fresh hy
      · exact rest y hy mem

/-- The compiler certifies both the standalone code and the program
with the return address and four external entries used by `X64.run`. -/
structure Checked (p : Program) : Prop where
  code : Valid p
  runner : Valid (p ++ boundaries)

/-- Check the complete label namespace, including the runner's external
entries. The prefix lemma supplies the layout of the emitted code alone. -/
def check (p : Program) : Except String Unit :=
  let full := p ++ boundaries
  if bound full < 2^64 then
    if uniqueLabels ∅ (Kraken.Program.labels full) then .ok ()
    else .error "Duplicate x86-64 label or reserved runtime symbol"
  else .error "x86-64 program exceeds the 64-bit address space"

theorem check_ok : check p = .ok () ↔ Checked p := by
  unfold check
  dsimp only
  have nodup (xs : List String) : uniqueLabels ∅ xs = true ↔ xs.Nodup := by
    simp [uniqueLabels_iff]
  simp only [nodup]
  split
  · rename_i fits
    split
    · rename_i labels
      have valid : Valid (p ++ boundaries) := ⟨fits, labels⟩
      exact ⟨fun _ => ⟨valid.prefix, valid⟩, fun _ => rfl⟩
    · rename_i labels
      exact ⟨(fun h => nomatch h), fun h => (labels h.runner.unique).elim⟩
  · rename_i fits
    exact ⟨(fun h => nomatch h), fun h => (fits h.runner.fits).elim⟩

end CodeLayout

/-- Both printing and evaluation use the exact checked AST. -/
def prepare (plan : Plan) : Except String Program := do
  let p := lower plan
  CodeLayout.check p
  return p

theorem prepare_ok {plan : Plan} {p : Program} :
    prepare plan = .ok p ↔ p = lower plan ∧ CodeLayout.Checked p := by
  unfold prepare
  cases h : CodeLayout.check (lower plan) with
  | ok x =>
    have valid := CodeLayout.check_ok.mp h
    simp [h, bind, Except.bind, pure, Except.pure, eq_comm]
    rintro rfl
    exact valid
  | error msg =>
    have bad : ¬ CodeLayout.Checked (lower plan) := by rw [← CodeLayout.check_ok, h]; simp
    simp [h, bind, Except.bind]
    rintro rfl
    exact bad

end LeanGen.X64
