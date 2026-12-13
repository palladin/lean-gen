import LeanGenX64.Preservation.Word


set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

/-- No flag value is assumed after a block. This includes all the outcomes of
instructions for which Kraken leaves some flags undefined. -/
def Registers (act : Build Unit) (r r' : Reg64s) : Prop :=
  ∀ {s u : BuildState} {m : Image} {o : Origin} {f : Storage} {w : Words}
    {post : MachineState → Prop} {a : StatusFlags},
    act.run s = .ok ((), u) → Loaded m o u →
    (∀ flags, Reaches m.program f post (pos o u) r' flags w) →
    Reaches m.program f post (pos o s) r a w

variable {r r' r'' : Reg64s} {A B : Build Unit}

theorem Registers.bind (first : Registers A r r')
    (second : Registers B r' r'') (fw : Forward B) :
    Registers (A >>= fun _ => B) r r'' := by
  intro s u m o f w post a run placed next
  obtain ⟨_, mid, left, right⟩ := Build.bind_ok run
  exact first left (placed.before (fw right)) (fun _ => second right placed next)

theorem Registers.pure : Registers (pure ()) r r := by
  intro s u m o f w post a h placed next
  have eq : s = u := (Prod.mk.inj (Except.ok.inj h)).2
  subst s
  exact next _

def ExecutesStep (d : Step) (r r' : Reg64s) : Prop :=
  ∀ {m : Image} {k i : Nat} {tail : Program} {post : MachineState → Prop}
    {z : RegZmms} {a : StatusFlags} {data : DataMem},
    m.program.drop k = lowerStep i d ++ tail →
    (∀ flags, Frame.Runs m.program (k+(lowerStep i d).length) ⟨r',z,flags,false,data⟩ post) →
    Frame.Runs m.program k ⟨r,z,a,false,data⟩ post

theorem Registers.emit {d : Step} (proof : ExecutesStep d r r') :
    Registers (Build.emit d) r r' := by
  intro s u m o f w post a run placed next z data hm
  have eq : push s d = u := (Prod.mk.inj (Except.ok.inj run)).2
  subst u
  obtain ⟨tail,hd⟩ := placed.last
  rw [pos_push] at next
  exact proof hd fun flags => next flags z data hm

theorem bytes_le (ty : NativeType) : ty.bytes ≤ 8 := by
  cases ty with
  | scalar k => have := scalar_bytes k; unfold WidthOK at this; omega
  | _ => decide +revert

theorem Registers.width (x : Word) (b : Nat) (sgn : Bool) (bound : b ≤ 8) :
    Registers (Build.extend x b sgn) r
      (r.set64 x.reg ((if sgn then extend else narrow) (b*8) (word r x).toBitVec)) := by
  intro s u m o f w post a run placed next
  by_cases small : b < 8
  · have ok : b = 1 ∨ b = 2 ∨ b = 4 := by
      apply Classical.byContradiction
      intro bad
      simp only [not_or] at bad
      simp [Build.extend,small,bad.1,bad.2.1,bad.2.2] at run
      contradiction
    have eq : push s (.extend x (Build.subword b) sgn) = u := by
      rcases ok with rfl|rfl|rfl <;> exact (Prod.mk.inj (Except.ok.inj run)).2
    subst u
    exact extend_step (x := x) ok placed (next _)
  · have beq : b = 8 := by omega
    subst b
    have eq : s = u := (Prod.mk.inj (Except.ok.inj run)).2
    subst u
    have id : (if sgn then extend else narrow) (8*8) (word r x).toBitVec = (word r x).toBitVec := by
      cases sgn <;> simp [extend,narrow]
    rw [id,word_set_self] at next
    exact next _

def prepared (ty : NativeType) (signed : Bool) (x : BitVec 64) :=
  if signed then extend (ty.bytes*8) x else x

theorem Registers.prepare (r : Reg64s) (ty : NativeType) (sgn : Bool) :
    Registers (Build.prepare ty sgn) r
      {r with rax := .ofBitVec (prepared ty sgn r.rax.toBitVec),
              r12 := .ofBitVec (prepared ty sgn r.r12.toBitVec)} := by
  cases sgn
  · exact Registers.pure
  · exact Registers.bind (Registers.width (r := r) .lhs ty.bytes true (bytes_le ty))
      (Registers.width .rhs ty.bytes true (bytes_le ty)) (Forward.extend ..)

theorem get64_low (r : Reg64s) (x : Reg64) : r.get (.low x .W64) = r.get64 x := by
  simp [Reg64s.get,Reg.base,Reg.offset,BitVec.take,BitVec.drop,BitVec.extractLsb',Width.bits]

def workRegs (r : Reg64s) (x y z : BitVec 64) : Reg64s :=
  {r with rax := .ofBitVec x, r12 := .ofBitVec y, r13 := .ofBitVec z}

theorem Produced.before {out : Slot} {raw : UInt64} (h : Produced g u z w out raw d)
    (e : Extends s u) : Produced g s z w out raw d := by
  obtain ⟨ins, early, safe, w', store, keep, read⟩ := h
  exact ⟨ins, early, safe, w', store, fun i h => keep i (h.imp_left (fun h => Nat.lt_of_lt_of_le h e.size)), read⟩

abbrev applyOne (input : Slot) (act : Build Unit) : Build Slot := do
  Build.load .lhs input
  act
  Build.save .lhs

theorem produces_one {i : Slot} {x : UInt64} {out : BitVec 64}
    (ctx : Scope g R s) (h : Holds g.c w i x)
    (act : Build Unit) (fw : Forward act)
    (exec : ∀ (r : Reg64s),
      Registers act {r with rax := x} {r with rax := UInt64.ofBitVec out}) :
    Produces g s w (applyOne i act) (.ofBitVec out) := by
  intro v t built placed data pre
  unfold applyOne at built
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, q, coreRun, save⟩ := Build.bind_ok rest
  have one := Forward.load _ _ load
  have two := fw coreRun
  have before := one.trans two
  have pq := placed.before (Forward.save _ save)
  apply g.image.flatten
  apply Reaches.run _ pre.1 pre.2
  obtain ⟨⟨_, sp, saved⟩, mem⟩ := pre
  apply load_exec (r := data.regs) (flags := data.status) load
    (pq.before two).1 sp h
  refine exec data.regs coreRun pq.1 ?_
  intro flags zs m hm
  apply Eventually.done
  let d : MachineData := ⟨{data.regs with rax := .ofBitVec out}, zs, flags, false, m⟩
  have held : g.c.storage w d := hm
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved.1,saved.2.1,rfl⟩
  have final := save_exec save (ctx.advance before) placed inside held
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before before⟩

abbrev applyTwo (left right : Slot) (act : Build Unit) : Build Slot := do
  Build.load .lhs left
  Build.load .rhs right
  act
  Build.save .lhs

theorem produces_two {left right : Slot} {x y : UInt64} {out : BitVec 64}
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y)
    (act : Build Unit) (fw : Forward act)
    (exec : ∀ (r : Reg64s), ∃ b c,
      Registers act {r with rax := x, r12 := y} (workRegs r out b c)) :
    Produces g s w (applyTwo left right act) (.ofBitVec out) := by
  intro v t built placed data pre
  unfold applyTwo at built
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok built
  obtain ⟨_, z, load', rest'⟩ := Build.bind_ok rest
  obtain ⟨_, q, coreRun, save⟩ := Build.bind_ok rest'
  have one := Forward.load _ _ load
  have two := Forward.load _ _ load'
  have three := fw coreRun
  have before := (one.trans two).trans three
  have pq := placed.before (Forward.save _ save)
  have pz := pq.before three
  obtain ⟨b, c, effect⟩ := exec data.regs
  apply g.image.flatten
  apply Reaches.run _ pre.1 pre.2
  obtain ⟨⟨_, sp, saved⟩, mem⟩ := pre
  apply load_exec (r := data.regs) (flags := data.status) load
    (pz.before two).1 sp l
  refine load_exec load' pz.1 sp h ?_
  refine effect coreRun pq.1 ?_
  intro flags zs m hm
  apply Eventually.done
  let d : MachineData := ⟨workRegs data.regs out b c, zs, flags, false, m⟩
  have held : g.c.storage w d := hm
  have inside : g.c.inside d := ⟨⟨w, held⟩, sp, saved.1, saved.2.1, rfl⟩
  have final := save_exec save (ctx.advance before) placed inside held
  refine eventually_weaken _ _ _ _ ?_ final
  exact fun q hq => ⟨hq.1, hq.2.before before⟩

end Preservation
end LeanGen.X64
