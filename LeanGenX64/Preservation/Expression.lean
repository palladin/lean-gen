import LeanGenX64.Preservation.Stable

/-! Literals, dimensions, and the short-circuit bounds check. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

theorem literal_ok {ty : NativeType} {n : Nat} {v : Slot}
    (built : (Build.literal ty n).run s = .ok (v, u)) : v = .literal n ∧ u = s ∧ n < 2 ^ 64 := by
  have bound : ty.bytes * 8 ≤ 64 := by
    cases ty with
    | scalar k =>
      cases k with
      | int i => cases i <;> decide
      | _ => decide
    | _ => decide
  unfold Build.literal at built
  split at built
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    exact ⟨rfl, rfl, Nat.lt_of_lt_of_le (by assumption) (Nat.pow_le_pow_right (by decide) bound)⟩
  · contradiction

theorem State.operand {st : σ.denoteIn env} {v : Slot} {raw : UInt64} {x : t.denoteIn env}
    (h : State g R s σ st w d) (early : Earlier s v) (protect : Protected g v)
    (read : Holds g.c w v raw) (val : Raw env g t x raw) :
    Read g R s s σ t st w v x d := by
  refine ⟨w, h, fun _ _ => rfl, early, protect, raw, read, ?_⟩
  cases t with
  | array | member | recordEnd => exact Or.inl val
  | _ => exact val

theorem Expression.lit {k : Cde.Scalar} (x : k.denote) :
    Expression R ((Semantics.kernelOperations env).lit (σ := σ) (k := k) x) (kernelOperations.lit x) := by
  constructor
  intro g s u v ctx built placed lev st w d pre
  obtain ⟨rfl, rfl, fit⟩ := literal_ok (ty := .scalar k) (n := k.toBits x) built
  apply Observes.pure
  apply At.intro
  refine pre.operand trivial trivial (.lit fit) ?_
  exact ⟨scalar_fits x, by rw [Runtime.decode, Nat.toUInt64,
    UInt64.toNat_ofNat_of_lt' fit, Cde.Scalar.ofBits_toBits]⟩

theorem dimension_ok {st : σ.denoteIn env} {v : Slot} {n : Dim}
    (ctx : Scope g R s) (h : State g R s σ st w d)
    (built : (X64Cde.dimension n).run s = .ok (v,u)) :
    u = s ∧ Earlier s v ∧ Protected g v ∧ ∃ raw, Holds g.c w v raw ∧ raw.toNat = n.eval env := by
  cases n with
  | fixed n =>
    obtain ⟨rfl, rfl, fit⟩ := literal_ok (ty := .size) (n := n) built
    exact ⟨rfl, trivial, trivial, _, .lit fit, UInt64.toNat_ofNat_of_lt' fit⟩
  | param n =>
    simp [X64Cde.dimension, Native.Generator.dimension] at built
    cases eq : s.dimensions[n]? with
    | none => rw [eq] at built; contradiction
    | some slot =>
      rw [eq] at built
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
      exact ⟨rfl, ctx.dims eq, h.2.2.2.1 _ _ eq⟩

theorem Expression.dim (n : Dim) :
    Expression R ((Semantics.kernelOperations env).dim (σ := σ) n) (kernelOperations.dim n) := by
  constructor
  intro g s u v ctx built placed lev st w d pre
  obtain ⟨rfl, early, safe, raw, read, val⟩ := dimension_ok (n := n) ctx pre built
  exact Observes.pure (At.intro (pre.operand early safe read val))

theorem Expression.fin {n : Nat} (i : Fin n) :
    Expression R ((Semantics.kernelOperations env).fin (σ := σ) i) (kernelOperations.fin i) := by
  constructor
  intro g s u v ctx built placed lev st w d pre
  obtain ⟨rfl, early, safe, raw, read, val⟩ := dimension_ok (n := .fixed i.val) ctx pre built
  exact Observes.pure (At.intro (pre.operand early safe read val))

open Std.ExtHashMap Kraken.Stack
theorem reserve_split {total localSize : Nat} (le : localSize ≤ total) (fit : total ≤ 2^64)
    (sp : BitVec 64) (P : DataMem → Prop) :
    Reserve total sp ⋆ P = Reserve localSize sp ⋆
      (Reserve (total-localSize) (sp - BitVec.ofNat 64 localSize) ⋆ P) := by
  let more := total - localSize
  have eq : more + localSize = total := by unfold more; omega
  have split := Owned.split more localSize (sp - BitVec.ofNat 64 total) (by omega)
  rw [eq] at split
  have sub : sp - BitVec.ofNat 64 total = sp - BitVec.ofNat 64 localSize - BitVec.ofNat 64 more := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm localSize, eq]
  have add : sp - BitVec.ofNat 64 total + BitVec.ofNat 64 more = sp - BitVec.ofNat 64 localSize := by
    rw [sub,BitVec.sub_add_cancel]
  rw [add,sub] at split
  unfold Reserve
  rw [sub,split,sep_assoc,sep_comm_l]


theorem helper_memory (g : World) (w : Words) (d : DataMem) :
    g.c.frame.holds w d ↔
      d =⋆ Kraken.Stack.Reserve g.extra g.c.sp.toBitVec ⋆
        ((cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.part w) ⋆ g.memory) := by
  change (d =⋆ cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.attach w g.c.caller) ↔ _
  rw [Borrow.separate, ← sep_assoc, g.outside, sep_comm_l]

theorem can_push {w : Words} (inside : g.c.inside d) (mem : g.c.storage w d) : CanPush d := by
  have h := (helper_memory g w _).mp mem
  rw [reserve_split g.runtime.room g.runtime.fit] at h
  obtain ⟨bs,len,bytes⟩ := Owned.elim h
  unfold CanPush
  rw [inside.2.1]
  exact ⟨_,Mem.loadInt_sep _ _ _ _ _ bytes len (by decide)⟩

theorem read_space {st : σ.denoteIn env} {v : Slot} {val : t.denoteIn env} :
    ∀ d, Read g R s u σ t st w v val d → CanPush d := by
  rintro d ⟨w,pre,k⟩
  exact can_push pre.1 pre.2.1

theorem check_link {m : Image} {extra : Nat} {o : Origin} {p : Slot}
    (runtime : RuntimeLinked m extra) (run : (Build.check p).run s = .ok ((), u))
    (placed : Loaded m o u) : "abort" ∈ Kraken.Program.labels m.program := by
  obtain ⟨_, _, _, rfl⟩ := check_shape run
  obtain ⟨tail,hd⟩ := placed.init.last
  change m.program.drop _ = callOp "abort" :: Frame.op (.mov (.reg .rdi) (.reg .rax)) :: tail at hd
  exact runtime.abort (List.mem_of_getElem? (Frame.head hd))

theorem Expression.check [Cde.ByValue t]
    {guard : (Semantics.kernelOperations env).Exp σ .bool} {p : kernelOperations.Exp σ .bool}
    {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (dg : Derives R (.exp σ .bool) guard p) (da : Derives R (.exp σ t) a b)
    (test : Expression R guard p) (value : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).check guard a) (kernelOperations.check p b) := by
  constructor
  intro g s u v ctx built placed lev st w d pre
  change (do Build.check (← expressionAction p); expressionAction b : Build Slot).run s = _ at built
  obtain ⟨slot, mid, guardRun, afterTest⟩ := Build.bind_ok built
  obtain ⟨_, z, check, work⟩ := Build.bind_ok afterTest
  have e := ctx.expr dg guardRun
  have f := Forward.check (Forward.load ..) check
  have place := placed.before (ctx.expr da work)
  refine (test.run ctx guardRun (place.before f) lev st w d pre).bind ?_
  intro val q hit
  apply At.cases hit
  intro data read
  have h := check_simulates (val := val) (I := Read g R s mid σ .bool st w slot val)
    check place.1 read_flags read_space (check_link g.runtime check place.1) (fun run pl => read_flag run pl) data read
  cases val
  · exact h
  · refine Observes.before (P := At g.image g.origin z (Read g R s mid σ .bool st w slot true)) h ?_
    intro r hr
    apply At.cases hr
    rintro data' ⟨w', inv, kept, _, _⟩
    have before := e.trans f
    refine (value.run (ctx.advance before) work placed lev st w' data'
      (inv.change before.dims)).weaken ?_
    rintro x q' ⟨pc, w'', result, kept', earlier, rep⟩
    exact ⟨pc, w'', result.change before.dims.symm, kept.trans before.size kept', earlier, rep⟩

end Preservation
end LeanGen.X64
