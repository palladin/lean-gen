import LeanGenX64.Preservation.Packed
import LeanGenX64.Preservation.Activation

/-! Entering a writable kernel. The two ABI words are the length and the
address. The source binder denotes the caller's array throughout its scope. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
namespace Writable
open Cde (Ty Dim Region)
open CdeTop (MutArrayKernel)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand statementAction resultAction)
open Kraken.X64.SysV Std.ExtHashMap

variable {k r : Cde.Scalar} {name : String} {env : Dim.Env}
    {p : MutArrayKernel k r} {program : Program} {xs : Array k.denote}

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

def first (name : String) := spill {name} .size .arg0
def second (name : String) := spill (first name) .ptr .arg1
def beginBody (name : String) := {second name with dimensions := #[.stack 0]}

theorem first_param (name : String) :
    (Build.parameter .size).run {name} = .ok (.stack 0,first name) := by rfl'
theorem second_param (name : String) :
    (Build.parameter .ptr).run (first name) = .ok (.stack 8,second name) := by rfl'

theorem extract (ok : X64Cde.mutArrayProgram name p = .ok program) :
    ∃ v mid final, (statementAction (target p)).run (beginBody name) = .ok (some v,mid) ∧
      (Build.load .arg0 v).run mid = .ok ((),final) ∧ program = Frame.standalone name final := by
  obtain ⟨f,link,out⟩ := CdeTop.exists_of_bind_eq_ok ok
  have eq := (prepare_ok.mp out).1
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok link
  obtain ⟨fn, built, result⟩ := CdeTop.exists_of_bind_eq_ok emit
  rw [Native.Generator.lower_mutArray] at built
  change Module.verify (fun a => #[a]) fn = .ok f at result
  unfold Module.verify at result
  cases h : Module.check #[fn] with
  | error msg => simp [h] at result; contradiction
  | ok u =>
    simp only [h] at result
    obtain rfl : fn = f := Except.ok.inj result
    have layout := Frame.function_layout (name := name) (ty := .scalar r) (act := _) built
    obtain ⟨final,run,shape⟩ := layout
    change (do Build.load .arg0 (← resultAction (target p)) : Build Unit).run (beginBody name) = _ at run
    obtain ⟨v,mid,run,last⟩ := Build.bind_ok (a := resultAction (target p)) (b := Build.load .arg0) run
    unfold resultAction X64Cde.result Native.Generator.result at run
    obtain ⟨val,t,act,done⟩ := Build.bind_ok run
    cases val with
    | none => contradiction
    | some a =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
      refine ⟨a,t,final,act,last,?_⟩
      rw [eq]
      simpa [lower,segment,Frame.standalone] using shape 0

theorem limits {v : Slot} {mid final : BuildState}
    (act : (statementAction (target p)).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .arg0 v).run mid = .ok ((),final)) :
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
def frozen (c : Activation) (input : Words) : Activation :=
  {c with caller := c.borrow.attach input c.caller,borrow := .empty}

theorem thaw {c : Activation} {d : MachineData} {input : Words} (h : (frozen c input).filled 2 d) :
    ∃ w, c.storage w d ∧ d.regs = c.regs ∧ d.df = false ∧
      w 0 = c.initial.regs.rdi ∧ w 1 = c.initial.regs.rsi ∧ ∀ i, 8192 ≤ i → w i = input i := by
  obtain ⟨⟨w,hw,args⟩,regs,df⟩ := h
  let v : Words := fun i => if 8192 ≤ i then input i else w i
  have high (i : Nat) (hi : 8192 ≤ i) : v i = input i := ite_eq_left hi
  have low (i : Nat) (hi : i < c.frame.count) : v i = w i :=
    ite_eq_right (by have := c.frame.bounded; omega)
  refine ⟨v, ?_, regs, df, args 0 (by decide), args 1 (by decide), high⟩
  · change _ =⋆ cells c.frame.start v c.frame.count ⋆ c.borrow.attach v c.caller
    rw [cells_congr low, Borrow.separate, c.borrow.kept high, ← Borrow.separate]
    exact hw

theorem begin_call {c : Activation} {m : Image} {o : Origin} {input : Words} {d : MachineData}
    (start : (frozen c input).start d) (fits : 16 ≤ c.final.size)
    (placed : Loaded m o (beginBody name)) :
    Eventually m.step (At m o (beginBody name) ((frozen c input).filled 2))
      (m.atPC o.pc d) := by
  let a := frozen c input
  have placed' : Loaded m o (second name) := placed
  have left := parameter_exec a (first_param name) rfl (Nat.le_trans (show 8 ≤ 16 by decide) fits)
    (parameter_before (second_param name) placed') ⟨by decide,a.initial.regs.rdi.toNat_lt_size⟩
  have right := parameter_exec a (second_param name) rfl fits placed'
    ⟨by decide,a.initial.regs.rsi.toNat_lt_size⟩
  refine eventually_trans _ _ _ _ (left d (Activation.filled_zero start)) ?_
  intro q hq
  exact right.post hq

end Writable
end LeanGen.X64.Preservation
