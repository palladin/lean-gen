import LeanGen.Kraken.Arm

/-! AArch64 code occupies four bytes per instruction. Check the actual
directives, including the entry points added by the bounded runner,
and construct Kraken layouts for both the emitted code and the runner. -/

set_option autoImplicit false
namespace LeanGen.AArch64

/-- A non-executable word in the model marks a host boundary. Kraken cannot
step over it, so a proof of further instruction steps excludes that address.
These words are never included in the assembly sent to the native linker. -/
def boundaryWord : Directive := .word 4 (.int64 0)

/-- Fallthrough reaches abort. The next word is the top-level return
address, followed by the three numeric helper entries. -/
def runtimeStubs : Program :=
  [.label "abort", boundaryWord, boundaryWord] ++
    ["lean_gen_cast", "lean_gen_f32", "lean_gen_f64"].flatMap
      (fun name => [.label name, boundaryWord])

/-- Recover both the original output and its successful validation. -/
theorem verify_result {α : Type} {check : α → Except String Unit} {x y : α} :
    ((check x).map fun _ => x) = .ok y ↔ x = y ∧ check y = .ok () := by
  constructor
  · intro eq
    cases h : check x with
    | ok u =>
      rw [h] at eq
      obtain rfl := Except.ok.inj eq
      exact ⟨rfl, h⟩
    | error msg => rw [h] at eq; contradiction
  · rintro ⟨rfl, valid⟩
    rw [valid]
    rfl

namespace CodeLayout

private def width : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray data => data.size
  | .word bytes _ => bytes

/-- Linear scan equivalent to Kraken's indexed size computation. -/
def byteSize (p : Program) : Nat := (p.map width).sum

@[instance_reducible] def placement (p : Program) (base : Int64) : Kraken.Layout p where
  start := base
  instrSize _ := 4
  instrSize_pos _ := by decide

theorem size_eq (p : Program) (base : Int64) :
    @Kraken.Program.size _ _ p (placement p base) = byteSize p := by
  letI := placement p base
  unfold Kraken.Program.size byteSize
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi _
  have bound : i < p.length := by simpa using hi
  rw [List.getElem_mapIdx, List.getElem_map, Kraken.Layout.size, List.getElem?_eq_getElem bound]
  cases p[i] <;> rfl

/-- These are exactly the obligations in Kraken's `WellFormedLayout` for
a four-byte instruction layout. Labels do not consume address space. -/
structure Valid (p : Program) : Prop where
  fits : byteSize p < 2^64
  unique : (Kraken.Program.labels p).Nodup

variable {p q : Program}

theorem Valid.prefix (h : Valid (p ++ q)) : Valid p := by
  obtain ⟨fits, unique⟩ := h
  simp only [byteSize, List.map_append, List.sum_append] at fits
  rw [Kraken.Program.labels, List.filterMap_append, List.nodup_append] at unique
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right ..) fits, unique.1⟩

/-- Any base address can be used with the same checked code. -/
@[instance_reducible] def Valid.layout (h : Valid p) (base : Int64) : Kraken.WellFormedLayout p where
  toLayout := placement p base
  no_overflow := by rw [size_eq]; exact h.fits
  unique_labels := h.unique

/-- Match the executable constructed by Kraken's concrete evaluator. -/
theorem Valid.fakeLayout_eq (h : Valid p) :
    Program.fakeLayout p = Kraken.Layout.apply p (h.layout ((hash p).toInt64 <<< 16)).toLayout := by
  dsimp only [Program.fakeLayout, Valid.layout, placement]
  apply congrArg (Kraken.Layout.apply p)
  congr 1
  funext i
  split <;> rfl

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
with the return address and four external entries used by `Module.execute`. -/
structure Checked (p : Program) : Prop where
  code : Valid p
  runner : Valid (p ++ runtimeStubs)

/-- Check the complete label namespace, including the runner's external
entries. The prefix lemma supplies the layout of the emitted code alone. -/
def check (p : Program) : Except String Unit :=
  let full := p ++ runtimeStubs
  if byteSize full < 2^64 then
    if uniqueLabels ∅ (Kraken.Program.labels full) then .ok ()
    else .error "Duplicate AArch64 label or reserved runtime symbol"
  else .error "AArch64 program exceeds the 64-bit address space"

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
      have valid : Valid (p ++ runtimeStubs) := ⟨fits, labels⟩
      exact ⟨fun _ => ⟨valid.prefix, valid⟩, fun _ => rfl⟩
    · rename_i labels
      exact ⟨(fun h => nomatch h), fun h => (labels h.runner.unique).elim⟩
  · rename_i fits
    exact ⟨(fun h => nomatch h), fun h => (fits h.runner.fits).elim⟩

/-- Return the exact compiler output after checking its layout. -/
def verify {α : Type} (code : α → Program) (x : α) : Except String α :=
  (check (code x)).map fun _ => x

theorem verify_ok {α : Type} {code : α → Program} {x y : α} :
    verify code x = .ok y ↔ x = y ∧ Checked (code y) := by
  unfold verify
  rw [verify_result (check := fun x => check (code x)), check_ok]

/-- Projecting the emitted instructions out of an `Except` result preserves
the compiler's certificate, including for a reified example program. -/
theorem checked_map {α : Type} {result : Except String α} {code : α → Program}
    (emitted : result.map code = .ok p)
    (checked : ∀ {x : α}, result = .ok x → Checked (code x)) : Checked p := by
  cases h : result with
  | error msg => rw [h] at emitted; contradiction
  | ok x =>
    rw [h] at emitted
    obtain rfl := Except.ok.inj emitted
    exact checked h

end CodeLayout
end LeanGen.AArch64
