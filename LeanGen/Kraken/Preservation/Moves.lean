import LeanGen.Kraken.Preservation.Outgoing

/-! The argument loader installs all words in X0 through X7, without
disturbing earlier arguments, the caller's frame or its saved registers. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open Kraken.AArch64.AAPCS64

variable {i : Nat} {s u : BuildState} {c : Activation} {w : Words}
    {d : MachineData} {m : Image} {o : Nat}

private theorem indices (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem set_arg {x : XReg} {r : Reg64s} (hx : argReg i = .ok x) (v : UInt64) :
    let q := r.setRegOrZr (reg x) v.toBitVec
    q.SP = r.SP ∧ arg q i = v ∧
    (∀ j, j < i → arg q j = arg r j) ∧
    ∀ a f b, SavedRegs a (MachineData.mk r f b) → SavedRegs a (MachineData.mk q f b) := by
  have split := indices (argReg_bound hx)
  rcases split with e|e|e|e|e|e|e|e <;> subst i <;>
    simp [argReg, pure, Except.pure] at hx <;> subst x <;>
    refine ⟨rfl,rfl,?_,fun _ _ _ h => h⟩ <;> intro j hj <;>
    have h := indices (i := j) (by omega) <;>
    rcases h with e|e|e|e|e|e|e|e <;> subst j <;> first | omega | rfl

theorem link_register (r : Reg64s) (x : UInt64) (i : Nat) :
    arg {r with X30 := x} i = arg r i := by
  cases h : argReg i with
  | error => simp [arg,h]
  | ok reg =>
    rcases indices (argReg_bound h) with e|e|e|e|e|e|e|e <;> subst i <;> rfl

theorem load_args {xs : List Slot} (run : (Build.loadArgs i xs).run s = .ok ((),u))
    (available : ∀ j (hj : j < xs.length), ∃ x, Holds c w xs[j] x)
    (placed : Loaded m o u) (inside : c.inside d) (storage : c.storage w d) :
    Eventually m.step (At m o u (fun out =>
      c.inside out ∧ c.storage w out ∧ (∀ j, j < i → arg out.regs j = arg d.regs j) ∧
      ∀ j (hj : j < xs.length), Holds c w xs[j] (arg out.regs (i+j)))) (m.atPC (pos o s) d) := by
  induction xs generalizing i s d with
  | nil =>
    obtain rfl : s = u := (Prod.mk.inj (Except.ok.inj run)).2
    exact .done _ (.intro ⟨inside, storage, fun _ _ => rfl, fun _ h => by simp at h⟩)
  | cons a xs ih =>
    rw [Build.loadArgs] at run
    obtain ⟨x,mid,got,work⟩ := Build.bind_ok run
    have regOk : argReg i = .ok x ∧ s = mid := by
      cases h : argReg i <;> simp [h,ofExcept] at got ⊢
      all_goals first | contradiction | exact Prod.mk.inj (Except.ok.inj got)
    obtain ⟨hx,rfl⟩ := regOk
    obtain ⟨_,next,first,tail⟩ := Build.bind_ok work
    obtain ⟨v,val⟩ := available 0 (by simp)
    obtain ⟨sp,eq,prior,saved⟩ := set_arg (r := d.regs) hx v
    apply m.prefix
    apply load_exec (r := d.regs) (flags := d.status) first
      (placed.before (Forward.loadArgs _ _ tail)) inside.2.1 val _ d.dmem storage.1
    intro mem hm
    apply Eventually.done
    let d' : MachineData := ⟨d.regs.setRegOrZr (reg x) v.toBitVec,d.status,mem⟩
    have store : c.storage w d' := ⟨hm,storage.2⟩
    have valid : c.inside d' := ⟨⟨w,store⟩,sp.trans inside.2.1,saved _ _ _ inside.2.2⟩
    refine eventually_weaken _ _ _ _ ?_ (ih tail
      (fun j hj => available (j+1) (by simp [hj])) valid store)
    rintro q ⟨pc,pre,held,keep,loaded⟩
    refine ⟨pc,pre,held,fun j hj => (keep _ (by omega)).trans (prior _ hj), ?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero,keep _ (by omega)]
      rw [eq]
      exact val
    | succ j =>
      rw [show i + j.succ = i+1+j by omega]
      exact loaded j (by simpa using hj)

end LeanGen.AArch64.Preservation
