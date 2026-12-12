import LeanGenX64.Preservation.Size

/-! Compositional rules for expressions with intermediate results and faults. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {v : Slot} {raw : UInt64}
    {act : Build Slot} {res : Except Semantics.Fault (t.denoteIn env)}

/-- An operation on existing operands remains valid when earlier computations
have reserved additional scratch space. -/
structure Evaluates (g : World) {env : Dim.Env} (R : Relation env)
    (s : BuildState) (w : Words) {σ : Region} (st : σ.denoteIn env)
    (t : Ty) (act : Build Slot) (res : Except Semantics.Fault (t.denoteIn env)) : Prop where
  run : ∀ {a z : BuildState} {out : Slot} {w' : Words}, Extends s a → Kept s w w' →
    Scope g R a → act.run a = .ok (out,z) → Placed g z →
    Simulates g.image g.origin a z res (State g R a σ st w') (Read g R a z σ t st w' out)

theorem Kept.refl (s : BuildState) (w : Words) : Kept s w w := fun _ _ => rfl

theorem Evaluates.later (h : Evaluates g R s w st t act res)
    (e : Extends s u) (k : Kept s w w') : Evaluates g R u w' st t act res :=
  ⟨fun f l => h.run (e.trans f) (k.trans e.size l)⟩

theorem Expression.eval {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (h : Expression R a b) (lev : depth σ ≤ g.level) :
    Evaluates g R s w st t (expressionAction b) (a st) :=
  ⟨fun _ _ ctx built placed => h.run ctx built placed lev st _⟩

theorem Evaluates.operand {x : t.denoteIn env} (o : Operand g s w v raw)
    (rep : Raw env g t x raw) : Evaluates g R s w st t (pure v) (.ok x) := by
  constructor
  intro a z out w' e k ctx built placed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  obtain ⟨early, safe, read⟩ := o.keep e k
  exact Simulates.pure fun _ pre => pre.operand early safe read rep

theorem Evaluates.make {x : t.denoteIn env} (rep : Raw env g t x raw)
    (produce : ∀ {u : BuildState} {w'}, Extends s u → Kept s w w' → Scope g R u →
      Produces g u w' act raw) : Evaluates g R s w st t act (.ok x) := by
  constructor
  intro a z out w' e k ctx built placed d pre
  refine eventually_weaken _ _ _ _ ?_ (produce e k ctx built placed d ⟨pre.1, pre.2.1⟩)
  rintro q ⟨pc, post⟩
  exact ⟨pc, Read.returned ctx pre (.refl _) (.refl _ _) post rep⟩

theorem Read.before {d : MachineData} {x : t.denoteIn env}
    (h : Read g R u z σ t st w' v x d) (e : Extends s u) (k : Kept s w w') :
    Read g R s z σ t st w v x d := by
  obtain ⟨w'', valid, keep, rest⟩ := h
  exact ⟨w'', valid.change e.dims.symm, k.trans e.size keep, rest⟩

theorem Evaluates.bind {l : Ty} [Cde.ByValue l]
    {first : Build Slot} {next : Slot → Build Slot}
    {src : Except Semantics.Fault (l.denoteIn env)} {cont : l.denoteIn env → Except Semantics.Fault (t.denoteIn env)}
    (arg : Evaluates g R s w st l first src)
    (fw : Forward first) (tail : ∀ i, Forward (next i))
    (ok : ∀ {u w' i y x}, Extends s u → Kept s w w' → Operand g u w' i y → Raw env g l x y →
        Evaluates g R u w' st t (next i) (cont x)) :
    Evaluates g R s w st t (first >>= next) (src >>= cont) := by
  constructor
  intro a z out w0 e k ctx built placed d pre
  obtain ⟨i, m, run, work⟩ := Build.bind_ok built
  have f := fw run
  refine (arg.run e k ctx run (placed.before (tail i work)) d pre).bind ?_
  intro x q hit
  apply At.cases hit
  rintro d' ⟨w1, inv, keep, early, safe, bits, read, val⟩
  have done := ok (e.trans f) (k.trans e.size keep) ⟨early, safe, read⟩ val.raw
  exact (done.run (.refl _) (.refl _ _) (ctx.advance f) work placed d' (inv.change f.dims)).weaken
    fun _ _ h => ⟨h.1, h.2.before f keep⟩

theorem Evaluates.check {p : Slot} {b : Bool} (flag : Operand g s w p (bit b))
    (fw : Forward act) (yes : b = true → Evaluates g R s w st t act res) :
    Evaluates g R s w st t (do Build.check p; act)
      (if b then res else .error .outOfBounds) := by
  constructor
  intro a z out w0 e k ctx built placed d pre
  obtain ⟨_, m, check, work⟩ := Build.bind_ok built
  have f := Forward.check (Forward.load ..) check
  have pl := placed.before (fw work)
  obtain ⟨early, safe, read⟩ := flag.keep e k
  have valid : Read g R a a σ .bool st w0 p b d := pre.operand early safe read rfl
  have h := check_simulates (val := b) (I := Read g R a a σ .bool st w0 p b)
    check pl.1 read_flags read_space (check_link g.runtime check pl.1) (fun run placed => read_flag run placed) d valid
  cases b
  · exact h
  · refine Observes.before (P := At g.image g.origin m (Read g R a a σ .bool st w0 p true)) h ?_
    intro r hr
    apply At.cases hr
    rintro data ⟨w', inv, keep, _⟩
    exact ((yes rfl).run (e.trans f) (k.trans e.size keep) (ctx.advance f) work placed data
      (inv.change f.dims)).weaken fun _ _ x => ⟨x.1, x.2.before f keep⟩



theorem Evaluates.let_ {l : Ty} [Cde.ByValue l]
    {first : Build Slot} {next : Slot → Build Slot} {x : l.denoteIn env}
    (arg : Evaluates g R s w st l first (.ok x))
    (fw : Forward first) (tail : ∀ i, Forward (next i))
    (ok : ∀ {u w' i y}, Extends s u → Kept s w w' → Operand g u w' i y → Raw env g l x y →
        Evaluates g R u w' st t (next i) res) :
    Evaluates g R s w st t (first >>= next) res := by
  constructor
  intro a z out w0 e k ctx built placed d pre
  obtain ⟨i, m, run, work⟩ := Build.bind_ok built
  have f := fw run
  refine Observes.before (P := At g.image g.origin m (Read g R a m σ l st w0 i x))
    (arg.run e k ctx run (placed.before (tail i work)) d pre) ?_
  intro q hit
  apply At.cases hit
  rintro d' ⟨w1, inv, keep, early, safe, bits, read, val⟩
  have done := ok (e.trans f) (k.trans e.size keep) ⟨early, safe, read⟩ val.raw
  exact (done.run (.refl _) (.refl _ _) (ctx.advance f) work placed d' (inv.change f.dims)).weaken
    fun _ _ h => ⟨h.1, h.2.before f keep⟩

theorem Expression.of_eval {a : (Semantics.kernelOperations env).Exp σ t}
    {b : kernelOperations.Exp σ t} {act : Build Slot}
    (code : expressionAction b = act) (val : ∀ {g s w st}, Scope g R s → depth σ ≤ g.level →
      Evaluates g R s w st t act (a st)) : Expression R a b := by
  constructor
  intro g s u out ctx built placed lev st w
  rw [code] at built
  exact (val ctx lev).run (.refl _) (.refl _ _) ctx built placed

theorem Evaluates.cmp {a b : Slot} {x y : UInt64} {test : Bool}
    (cc : Native.Comparison) (l : Operand g s w a x) (r : Operand g s w b y)
    (eq : cmpResult .size cc x y = bit test) :
    Evaluates g R s w st .bool (Build.cmp .size cc a b) (.ok test) := by
  refine Evaluates.make (raw := cmpResult .size cc x y) eq ?_
  intro m w' e k ctx i u
  exact produces_cmp _ _ ctx (l.keep e k).2.2 (r.keep e k).2.2

theorem Evaluates.bin {a b : Slot} {x y : UInt64} {n : Nat}
    (op : Build.Binary) (l : Operand g s w a x) (r : Operand g s w b y)
    (eq : (binResult .size op x y).toNat = n) :
    Evaluates g R s w st .index (Build.bin .size op a b) (.ok n) := by
  refine Evaluates.make (raw := binResult .size op x y) eq ?_
  intro m w' e k ctx i u
  exact produces_bin _ _ ctx (l.keep e k).2.2 (r.keep e k).2.2

end Preservation
end LeanGen.X64
