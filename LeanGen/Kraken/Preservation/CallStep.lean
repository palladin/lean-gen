import LeanGen.Kraken.Preservation.Moves

/-! Composition at a real branch-with-link instruction. A source fault
or divergent computation does not enter the continuation of the call. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open Kraken.AArch64.AAPCS64 Std.ExtHashMap
open Cde (Region Ty Dim)

variable {env : Dim.Env} {R : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData} {r : Cde.Scalar} {out : Slot}
    {name : String} {args : Array Slot} {src : Except Semantics.Fault r.denote}

def withLink (d : MachineData) (ra : Int64) :=
  {d with regs := {d.regs with X30 := ra.toUInt64}}

theorem branch_link {m : Image} {k j : Nat}
    (hd : m.program[k]? = some (instr (.BL (.label name))))
    (hj : m.program[j]? = some (.label name)) :
    Eventually m.step (Eq (m.atPC j (withLink d (m.pc (k+1))))) (m.atPC k d) := by
  refine Eventually.step _ _ (Image.instruction hd ?_) (fun _ h => .done _ h)
  letI := m.program.toExecutable.labels
  simp only [Instr.interp, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    Kraken.Labels.label!_of_label? (Image.resolve hj), MachineData.setRegOrZr, Int64.toInt, BitVec.ofInt_toInt, Kraken.Effects.All]
  rfl

theorem call_result {st : σ.denoteIn env}
    (ctx : Scope g R s) (pre : State g R s σ st w d)
    (ready : Prepared g s w name [] r src args)
    {sig : Signature} (built : (Build.call name sig args).run s = .ok (out,z))
    (pl : Placed g z) :
    Observes g.image src (fun y => At g.image g.origin z (Read g R s z σ (.scalar r) st w out y))
      (g.image.atPC (pos g.origin s) d) := by
  let start := {s with callees := s.callees.push (name,sig)}
  have first : Extends s start := ⟨List.prefix_refl _,Nat.le_refl _,rfl,.inl rfl⟩
  have work : (Build.invoke name args).run start = .ok (out,z) := by
    by_cases eq : (sig.args.size == args.size) = true
    · simpa [Build.call,eq] using built
    · simp [Build.call,eq] at built
      contradiction
  unfold Build.invoke at work
  obtain ⟨_,u,moves,tail⟩ := Build.bind_ok work
  obtain ⟨_,v,op,save⟩ := Build.bind_ok tail
  obtain rfl : push u (instr (.BL (.label name))) = v := (Prod.mk.inj (Except.ok.inj op)).2
  have before := (first.trans (Forward.loadArgs _ _ moves)).trans (Extends.push u (instr (.BL (.label name))))
  have link := (pl.before (Forward.save _ save)).1
  have available := ready.available (.refl _ _)
  have installed := load_args moves (w := w) (c := g.c)
    (fun j hj => by simpa only [Array.getElem_toList] using available j (by simpa using hj))
    link.init pre.1 pre.2.1
  refine Observes.before installed ?_
  intro q hq
  apply At.cases hq
  rintro data ⟨⟨_,sp,kept⟩,⟨mem,fp,lr⟩,_,loaded⟩
  let ra := g.image.pc (pos g.origin u+1)
  have regs : Installed g.c w args (withLink data ra).regs := by
    intro i hi
    have h := loaded i (by simpa)
    rw [Array.getElem_toList,Nat.zero_add] at h
    simpa only [withLink,link_register] using h
  have call : Call g.extra (g.saved w) ra (withLink data ra) := by
    refine ⟨?_,rfl,?_⟩
    · change data.regs.SP.toBitVec.toNat % 16 = 0
      rw [sp]
      simpa using congrArg BitVec.toNat g.c.alignment.2.2
    · change data.dmem =⋆ Kraken.Stack.Reserve g.extra data.regs.SP.toBitVec ⋆ _
      rw [sp]
      exact (helper_memory g w _).mp mem
  obtain ⟨j,label,run⟩ := ready.finish (.refl _ _) () _ _ regs trivial call
  refine Observes.before (branch_link link.last label) ?_
  rintro _ rfl
  change Observes g.image src _ _ at run
  refine run.after ?_
  rintro x ⟨outData,pc⟩ ⟨ret,⟨sp',saved,hm⟩,adm,decode⟩
  change pc = ra at ret
  subst pc
  change outData.regs.SP.toBitVec = data.regs.SP.toBitVec at sp'
  change outData.dmem =⋆ Kraken.Stack.Reserve g.extra data.regs.SP.toBitVec ⋆ g.saved w at hm
  rw [sp] at hm
  have store : g.c.storage w outData := ⟨(helper_memory g w _).mpr hm, fp, lr⟩
  have ins : g.c.inside outData := by
    refine ⟨⟨_,store⟩,(UInt64.toBitVec_inj.mp sp').trans sp,?_⟩
    change SavedRegs data outData at saved
    unfold SavedRegs at saved kept ⊢
    grind
  have done := save_exec save (ctx.advance before) pl ins store
  rw [pos_push] at done
  refine eventually_weaken _ _ _ _ ?_ done
  rintro q ⟨pc,h⟩
  obtain ⟨inside,early,safe,w',memory,keep,read⟩ := h.before before
  exact ⟨pc,w',pre.kept ctx keep inside memory,keep,early,safe,_,read,adm,decode⟩

end LeanGen.AArch64.Preservation
