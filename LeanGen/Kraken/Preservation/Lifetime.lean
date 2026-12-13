import LeanGen.Kraken.Preservation.Write

/-! Lexical scope extension. Returning from a binder discards its allocation and preserves outer pointers. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

variable {r : Region} {raw : UInt64} {i : Slot}

def World.enter (g : World) (off n : Nat) : World :=
  {g with
    slots := fun i => if i = g.level then off else g.slots i
    mutableWord := fun i => g.mutableWord i ∨ (off ≤ i*8 ∧ i*8 < off+n)
    level := g.level+1}

theorem suffix_depth (path : Cde.Suffix r σ) : depth r ≤ depth σ := by
  induction path with
  | here => exact Nat.le_refl _
  | under _ ih => rw [depth]; omega

theorem LocationPath.agree {a b : Nat → Nat} (p : LocationPath env σ t)
    (same : ∀ i, i < depth σ → a i = b i) : p.address a = p.address b := by
  induction p with
  | here => rw [address,address,same _ (Nat.lt_succ_self _)]
  | outer _ ih => exact ih fun i lt => same i (Nat.lt_succ_of_lt lt)
  | first _ ih | rest _ ih | element _ _ ih => rw [address,address,ih same]

theorem World.earlier (lt : n < g.level) (off len : Nat) : (g.enter off len).slots n = g.slots n :=
  ite_eq_right (Nat.ne_of_lt lt)

def Scoped (g : World) : Ty → Prop
  | .ptr _ r => depth r ≤ g.level
  | _ => True

theorem scoped_live (g : World) (live : Cde.Live σ t) (level : depth σ ≤ g.level) : Scoped g t := by
  cases live with
  | ptr path _ => exact Nat.le_trans (suffix_depth path) level
  | _ => trivial

theorem Raw.scoped (rep : Raw env g t x raw) : Scoped g t := by
  cases t with
  | ptr => exact rep.2.1
  | _ => trivial

theorem Raw.enter (rep : Raw env g t x raw) : Raw env (g.enter off n) t x raw := by
  cases t with
  | ptr t r =>
    obtain ⟨base,lev,p,rfl,addr⟩ := rep
    refine ⟨base, Nat.le_succ_of_le lev, p, rfl, ?_⟩
    intro slots same
    exact addr slots fun i lt => (same i (Nat.lt_succ_of_lt lt)).trans (World.earlier lt _ _)
  | array _ t => cases t <;> exact rep
  | _ => exact rep

theorem Raw.leave (rep : Raw env (g.enter off n) t x raw) (scope : Scoped g t) :
    Raw env g t x raw := by
  cases t with
  | ptr t r =>
    obtain ⟨base,lev,p,rfl,addr⟩ := rep
    refine ⟨base,scope,p,rfl,?_⟩
    intro slots same
    have eq : p.address slots = p.address (g.enter off n).slots := by
      apply p.agree
      intro i lt
      have prior := Nat.lt_of_lt_of_le lt scope
      exact (same i prior).trans (World.earlier prior _ _).symm
    rw [eq]
    exact addr _ (fun _ _ => rfl)
  | array _ t => cases t <;> exact rep
  | _ => exact rep

theorem Stored.enter {pos : Nat} (h : Stored env g w t x pos) (base : Cde.IsBase t) :
    Stored env (g.enter off n) w t x pos := by
  induction base generalizing pos with
  | array _ ih => rw [Stored]; exact fun i => ih (h i)
  | recordEnd => trivial
  | member => rename_i a b; exact ⟨a h.1, b h.2⟩
  | _ => obtain ⟨v,rep,enc⟩ := h; exact ⟨v,rep.enter,enc⟩

theorem Stored.leave {pos : Nat} (h : Stored env (g.enter off n) w t x pos)
    (live : Cde.Live σ t) (level : depth σ ≤ g.level) : Stored env g w t x pos := by
  induction live generalizing pos with
  | array _ ih => rw [Stored]; exact fun i => ih (h i)
  | recordEnd => trivial
  | member => rename_i a b; exact ⟨a h.1, b h.2⟩
  | ptr path _ =>
    obtain ⟨v,rep,enc⟩ := h
    exact ⟨v,rep.leave (Nat.le_trans (suffix_depth path) level),enc⟩
  | _ => obtain ⟨v,rep,enc⟩ := h; exact ⟨v,rep.leave trivial,enc⟩

theorem highWater_enter (lev : depth σ ≤ g.level) :
    highWater env (g.enter off n) σ = highWater env g σ := by
  cases σ with
  | «local» t r =>
    rw [depth] at lev
    rw [highWater,highWater,World.earlier lev]
  | _ => rfl

theorem Active.enter (h : Active env g w σ st) (lev : depth σ ≤ g.level) :
    Active env (g.enter off n) w σ st := by
  induction σ using depth.induct with
  | case1 => contradiction
  | case2 => trivial
  | case3 t r ih =>
    rw [depth] at lev
    have outer := Nat.le_of_succ_le lev
    obtain ⟨prior,val,order,align,fits,owned,live,base,pos⟩ := h
    rw [Active]
    simp only [World.earlier lev, highWater_enter outer]
    exact ⟨ih prior outer, val.enter base, order, align, fits, fun i lt => .inl (owned i lt), live, base, pos⟩

theorem Active.leave (h : Active env (g.enter off n) w σ st)
    (lev : depth σ ≤ g.level) (space : highWater env g σ ≤ 2^64 + off) (limit : off+n ≤ 32768) : Active env g w σ st := by
  induction σ using depth.induct with
  | case1 => contradiction
  | case2 => trivial
  | case3 t r ih =>
    rw [depth] at lev
    have outer := Nat.le_of_succ_le lev
    rw [Active] at h
    simp only [World.earlier lev, highWater_enter outer] at h
    obtain ⟨prior,val,order,align,fits,owned,live,base,pos⟩ := h
    rw [highWater] at space
    refine ⟨ih prior outer (by omega),val.leave live outer,order,align,fits,?_,live,base,pos⟩
    intro i lt
    rcases owned i lt with used | ⟨ge,_⟩
    · exact used
    · unfold rank bufferStart at space
      split at space <;> omega


end Preservation
end LeanGen.AArch64
