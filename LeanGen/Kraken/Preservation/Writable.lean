import LeanGen.Kraken.Preservation.Packed

/-! Entering a writable kernel. The two ABI words are the length and the
address. The source binder denotes the caller's array throughout its scope. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
namespace Writable
open Cde (Ty Dim Region)
open CdeTop (MutArrayKernel)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand statementAction resultAction)
open Kraken.AArch64.AAPCS64 Std.ExtHashMap

variable {k r : Cde.Scalar} {name : String} {env : Dim.Env}
    {p : MutArrayKernel k r} {f : Function} {xs : Array k.denote}

abbrev cell (k : Cde.Scalar) := Ty.array (.param 0) (.scalar k)
abbrev region (k : Cde.Scalar) := Region.local (cell k) .empty

def sizes (n : Nat) : Dim.Env := fun i => if i = 0 then n else 0

def source (env : Dim.Env) (p : MutArrayKernel k r) :=
  p.body (Semantics.kernelOperations env) (n := .param 0) (σ := region k)
    (.here (fun _ => .ok Cde.Location.fst))

def target (p : MutArrayKernel k r) :=
  p.body kernelOperations (n := .param 0) (σ := region k) (.here (operand (.stack 8)))

def vars (env : Dim.Env) (k : Cde.Scalar) :=
  (empty env).bind (σ := region k) (t := .ptr (cell k) (region k)) (fixed .fst) (operand (.stack 8))

theorem derived (p : MutArrayKernel k r) :
    Derives (vars env k) (.stm (region k) (.scalar r)) (source env p) (target p) :=
  p.construction _ _ (empty env) _ _ _ _

def first (name : String) := spill {name} .size .X0
def second (name : String) := spill (first name) .ptr .X1
def beginBody (name : String) := {second name with dimensions := #[.stack 0]}

theorem first_param (name : String) :
    (Build.parameter .size).run {name} = .ok (.stack 0,first name) := by rfl'
theorem second_param (name : String) :
    (Build.parameter .ptr).run (first name) = .ok (.stack 8,second name) := by rfl'

theorem extract (ok : AArch64Cde.compileMutArray name p = .ok f) :
    ∃ v mid final, (statementAction (target p)).run (beginBody name) = .ok (some v,mid) ∧
      (Build.load .X0 v).run mid = .ok ((),final) ∧ f = Build.finish name (.scalar r) final := by
  unfold AArch64Cde.compileMutArray at ok
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok ok
  obtain ⟨_, built, out⟩ := CdeTop.exists_of_bind_eq_ok emit
  rw [Native.Generator.lower_mutArray] at built
  change Module.verify (fun fn => #[fn]) _ = .ok f at out
  obtain ⟨rfl, _⟩ := Module.verify_ok.mp out
  obtain ⟨v,mid,final,run,last,rfl⟩ := Build.function_ok built
  change (resultAction (target p)).run (beginBody name) = .ok (v,mid) at run
  unfold resultAction AArch64Cde.result Native.Generator.result at run
  obtain ⟨val,t,act,done⟩ := Build.bind_ok run
  cases val with
  | none => contradiction
  | some a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    exact ⟨a,t,final,act,last,rfl⟩

theorem limits {v : Slot} {mid final : BuildState}
    (act : (statementAction (target p)).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .X0 v).run mid = .ok ((),final)) :
    Extends (beginBody name) mid ∧ 16 ≤ final.size ∧ final.size ≤ 32768 := by
  have ctx : (vars (fun _ => 0) k).Assumptions (Forward.stable _) :=
    CdeTop.Operations.Relation.Assumptions.bind
      (R := empty _) ⟨fun h => False.elim h, fun h => False.elim h⟩ (Forward.pure _)
  have e := (derived p).interpret Forward.laws ctx act
  have all := e.trans (Forward.load _ _ last)
  have b := all.space
  have a : (beginBody name).size = 16 := rfl
  exact ⟨e, all.size, by omega⟩

/-- While spilling the initial arguments the borrowed buffer is still untouched. -/
def frozen (c : Activation) : Activation :=
  ⟨c.borrow.attach c.input c.caller,c.ra,c.initial,c.final,c.bound,c.index,.empty,c.input,c.entry⟩

theorem thaw {c : Activation} {d : MachineData} (h : (frozen c).filled 2 d) :
    ∃ w, c.storage w d ∧ d.regs = c.regs ∧ w 0 = c.initial.regs.X0 ∧ w 1 = c.initial.regs.X1 ∧
      ∀ i, 8192 ≤ i → w i = c.input i := by
  obtain ⟨⟨w,⟨hw,fp,lr⟩,args⟩,regs,_⟩ := h
  let v : Words := fun i => if 8192 ≤ i then c.input i else w i
  have high (i : Nat) (hi : 8192 ≤ i) : v i = c.input i := ite_eq_left hi
  have low (i : Nat) (hi : i < c.frame.count) : v i = w i :=
    ite_eq_right (by have := c.frame.bounded; omega)
  refine ⟨v, ⟨?_,?_,?_⟩, regs, args 0 (by decide), args 1 (by decide), high⟩
  · change _ =⋆ cells c.frame.start v c.frame.count ⋆ c.borrow.attach v c.caller
    rw [cells_congr low, Borrow.separate, c.borrow.kept high, ← Borrow.separate]
    exact hw
  · rw [low _ (by change _ < c.capacity+2; omega)]
    exact fp
  · rw [low _ (by change _ < c.capacity+2; omega)]
    exact lr

theorem begin_call {c : Activation} {m : Image} {tail : Program}
    (link : c.linked m name r tail) (fits : 16 ≤ c.final.size)
    (placed : Loaded m (c.origin name) (beginBody name)) :
    Eventually m.step (At m (c.origin name) (beginBody name) ((frozen c).filled 2))
      (m.atPC c.index c.initial) := by
  let a := frozen c
  have placed' : Loaded m (c.origin name) (second name) := placed
  have left := parameter_exec a (first_param name) rfl (Nat.le_trans (show 8 ≤ 16 by decide) fits)
    (parameter_before (second_param name) placed') ⟨by decide,a.initial.regs.X0.toNat_lt_size⟩
  have right := parameter_exec a (second_param name) rfl fits placed'
    ⟨by decide,a.initial.regs.X1.toNat_lt_size⟩
  refine eventually_trans _ _ _ _ (a.prologue rfl (name := name) (tail := tail) (k := r) link) ?_
  intro q hq
  apply At.cases hq
  intro d hd
  refine eventually_trans _ _ _ _ (left d (Activation.filled_zero hd)) ?_
  intro q hq
  exact right.post hq

end Writable
end LeanGen.AArch64.Preservation
