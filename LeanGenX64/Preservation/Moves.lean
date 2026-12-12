import LeanGenX64.Preservation.Outgoing

/-! The argument loader installs all words in the six argument registers and two temporaries, without
disturbing earlier arguments, the caller's frame or its saved registers. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV

variable {i : Nat} {s u : BuildState} {c : Activation} {w : Words}
    {d : MachineData} {m : Image} {o : Origin}

private theorem indices (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem set_arg {x : Word} {r : Reg64s} (hx : argument i = .ok x) (v : UInt64) :
    let q := r.set64 x.reg v.toBitVec
    q.rsp = r.rsp ∧ arg q i = v ∧
    (∀ j, j < i → arg q j = arg r j) ∧
    q.rbp = r.rbp ∧ q.rbx = r.rbx := by
  have split := indices (argument_bound hx)
  rcases split with e|e|e|e|e|e|e|e <;> subst i <;>
    simp [argument, pure, Except.pure] at hx <;> subst x <;>
    refine ⟨rfl,rfl,?_,rfl,rfl⟩ <;> intro j hj <;>
    have h := indices (i := j) (by omega) <;>
    rcases h with e|e|e|e|e|e|e|e <;> subst j <;> first | omega | rfl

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
    have regOk : argument i = .ok x ∧ s = mid := by
      cases h : argument i <;> simp [h,ofExcept] at got ⊢
      all_goals first | contradiction | exact Prod.mk.inj (Except.ok.inj got)
    obtain ⟨hx,rfl⟩ := regOk
    obtain ⟨_,next,first,tail⟩ := Build.bind_ok work
    obtain ⟨v,val⟩ := available 0 (by simp)
    obtain ⟨sp,eq,prior,bp,bx⟩ := set_arg (r := d.regs) hx v
    apply m.prefix
    have clear := inside.2.2.2.2
    obtain ⟨regs,zs,flags,df,memory⟩ := d
    change df = false at clear
    subst df
    apply load_exec (r := regs) (flags := flags) first
      (placed.before (Forward.loadArgs _ _ tail)) inside.2.1 val _ zs memory storage
    intro zmms mem hm
    apply Eventually.done
    let d' : MachineData := ⟨regs.set64 x.reg v.toBitVec,zmms,flags,false,mem⟩
    have store : c.storage w d' := hm
    have valid : c.inside d' := ⟨⟨w,store⟩,sp.trans inside.2.1,bp.trans inside.2.2.1,
      bx.trans inside.2.2.2.1,rfl⟩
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

end LeanGen.X64.Preservation
