import LeanGenX64.Preservation.StackCall

/-! Composition at a real System V call instruction. A source fault
or divergent computation does not enter the continuation of the call. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Std.ExtHashMap
open Cde (Region Ty Dim)

variable {env : Dim.Env} {R : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData} {r : Cde.Scalar} {out : Slot}
    {name : String} {args : Array Slot} {src : Except Semantics.Fault r.denote}

open Kraken.Stack

theorem load_bound {xs : List Slot} {i : Nat} (le : i ≤ 8)
    (run : (Build.loadArgs i xs).run s = .ok ((),u)) : i + xs.length ≤ 8 := by
  induction xs generalizing s i with
  | nil => simpa
  | cons a xs ih =>
    rw [Build.loadArgs] at run
    obtain ⟨x,mid,got,work⟩ := Build.bind_ok run
    have hx : argument i = .ok x := by
      cases h : argument i <;> simp [h,ofExcept] at got ⊢
      all_goals first | contradiction | exact (Prod.mk.inj (Except.ok.inj got)).1
    obtain ⟨_,_,_,tail⟩ := Build.bind_ok work
    have := ih (argument_bound hx) tail
    simp only [List.length_cons]
    omega

theorem arg_sp (r : Reg64s) (x : UInt64) (i : Nat) :
    arg {r with rsp := x} i = arg r i := by
  cases h : argument i with
  | error => simp [arg,h]
  | ok reg =>
    have := argument_bound h
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> rfl

theorem call_step {k : Nat} {tail : Program}
    (ready : Prepared g s w name [] r src args) (le : args.size ≤ 8)
    (hd : g.image.program.drop k = call name args.size ++ tail)
    (regs : Installed g.c w args d.regs) (aligned : d.regs.rsp.toBitVec.toNat % 16 = 0)
    (df : d.df = false) (mem : d.dmem =⋆ Reserve g.extra d.regs.rsp.toBitVec ⋆ g.saved w) :
    Observes g.image src (fun val q => Back d g.extra (g.saved w)
      (g.image.pc (k + (call name args.size).length)) r val q ∧ q.data.regs.rdi = q.data.regs.rax)
        (g.image.atPC k d) := by
  have fit := g.runtime.fit
  have room : callBytes args.size ≤ g.extra := ready.room
  by_cases small : args.size ≤ 6
  · have code : call name args.size =
        [callOp name,Frame.op (.mov (.reg .rdi) (.reg .rax))] := by simp [call,small,callOp,op,Frame.op]
    rw [code] at hd ⊢
    have access : d.dmem =⋆ Reserve g.extra d.regs.rsp.toBitVec ⋆
        outgoing args.size d.regs.rsp.toBitVec 0 0 (g.saved w) := by simpa [outgoing,small] using mem
    have run := invoke_at (d := d) ready (k := k) (Frame.head (tail := _ :: tail) hd)
      g.runtime.room fit (by simp [callBytes,small]) aligned df (by omega) (by omega) regs access
    simp only [outgoing,small,↓reduceIte] at run
    refine run.after ?_
    rintro val ⟨out,pc⟩ ⟨rfl,sp,df,saved,store,adm,decode⟩
    apply g.image.lift
    apply move_result (Frame.head (Frame.next hd))
    exact Eventually.done _ ⟨⟨rfl,sp,df,saved,store,adm,decode⟩,rfl⟩
  · have code : call name args.size = [Frame.op (.push (highArg args.size)),
        Frame.op (.push (.reg .r10)),callOp name,Frame.op (.add (.reg .rsp) (.imm (.int64 16))),
        Frame.op (.mov (.reg .rdi) (.reg .rax))] := by simp [call,small,highArg,callOp,op,Frame.op]
    rw [code] at hd ⊢
    simp only [List.cons_append,List.nil_append] at hd
    simp only [callBytes,small,↓reduceIte] at room
    let b := g.extra-16
    have total : b+16 = g.extra := by unfold b; omega
    have fits : b+16 ≤ 2^64 := by omega
    rw [← total] at mem
    refine Observes.before (g.image.lift (stack_args small hd fits df mem)) ?_
    rintro ⟨t,pc⟩ ⟨rfl,eq,clear,store⟩
    change t.regs = _ at eq
    have sp : t.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8-8 := by rw [eq]; rfl
    have align : t.regs.rsp.toBitVec.toNat % 16 = 0 := by
      rw [sp,BitVec.sub_sub,show (8 : BitVec 64)+8 = 16 from rfl,BitVec.toNat_sub,
        show (16 : BitVec 64).toNat = 16 from rfl,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
      omega
    have installed : Installed g.c w args t.regs := by
      intro i hi
      rw [eq,arg_sp]
      exact regs i hi
    have high : 8 ≤ args.size → highWord args.size d = t.regs.r11 := by
      intro lower
      rw [eq,highWord,show args.size = 8 by omega]
      rfl
    have callAt := Frame.next (Frame.next hd)
    have run := invoke_at (d := t) (x := d.regs.r10) (y := highWord args.size d) (bytes := b)
      ready (Frame.head callAt) (by omega) (by omega)
      (by simp only [callBytes,small,↓reduceIte]; omega) align clear (by intro; rw [eq]) high installed store
    refine run.after ?_
    rintro val ⟨out,pc⟩ ⟨rfl,top,df,saved,hm,adm,decode⟩
    change out.regs.rsp = _ at top
    rw [sp] at hm
    have restored := release small _ fits _ hm
    rw [total] at restored
    have final : out.regs.rsp + 16 = d.regs.rsp := by
      rw [top,eq]
      change d.regs.rsp-8-8+16 = _
      bv_decide
    have sv : SavedRegs d out := by
      unfold SavedRegs at saved
      rw [eq] at saved
      exact saved
    apply g.image.lift
    apply cleanup (Frame.head (Frame.next callAt))
    intro flags
    apply move_result (Frame.head (Frame.next (Frame.next callAt)))
    exact Eventually.done _ ⟨⟨rfl,final,df,sv,restored,adm,decode⟩,rfl⟩

theorem call_result {st : σ.denoteIn env}
    (ctx : Scope g R s) (pre : State g R s σ st w d)
    (ready : Prepared g s w name [] r src args)
    {sig : Signature} (built : (Build.call name sig args).run s = .ok (out,z))
    (pl : Placed g z) :
    Observes g.image src (fun y => At g.image g.origin z (Read g R s z σ (.scalar r) st w out y))
      (g.image.atPC (pos g.origin s) d) := by
  let start := {s with callees := s.callees.push (name,sig)}
  have first : Extends s start := ⟨List.prefix_refl _,Nat.le_refl _,rfl,rfl,.inl rfl⟩
  have work : (Build.invoke name args).run start = .ok (out,z) := by
    by_cases eq : (sig.args.size == args.size) = true
    · simpa [Build.call,eq] using built
    · simp [Build.call,eq] at built
      contradiction
  unfold Build.invoke at work
  obtain ⟨_,u,moves,tail⟩ := Build.bind_ok work
  obtain ⟨_,v,op,save⟩ := Build.bind_ok tail
  obtain rfl : push u (.call name args.size) = v := (Prod.mk.inj (Except.ok.inj op)).2
  have before := (first.trans (Forward.loadArgs _ _ moves)).trans (Extends.push u (.call name args.size))
  have link := (pl.before (Forward.save _ save)).1
  have available := ready.available (.refl _ _)
  have installed := load_args moves (w := w) (c := g.c)
    (fun j hj => by simpa only [Array.getElem_toList] using available j (by simpa using hj))
    link.init pre.1 pre.2.1
  refine Observes.before installed ?_
  intro q hq
  apply At.cases hq
  rintro data ⟨⟨_,sp,kept⟩,mem,_,loaded⟩
  have regs : Installed g.c w args data.regs := by
    intro i hi
    have h := loaded i (by simpa)
    rw [Array.getElem_toList,Nat.zero_add] at h
    exact h
  have le : args.size ≤ 8 := by simpa using load_bound (by decide) moves
  have access := (helper_memory g w _).mp mem
  rw [← sp] at access
  obtain ⟨tail,hd⟩ := link.last
  have align : data.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [sp]; exact g.c.aligned
  have run := call_step ready le (tail := tail) (k := pos g.origin u) hd regs align kept.2.2 access
  refine run.after ?_
  rintro x ⟨outData,pc⟩ ⟨⟨rfl,sp',df,saved,hm,adm,decode⟩,val⟩
  rw [sp] at hm
  have store : g.c.storage w outData := (helper_memory g w _).mpr hm
  have ins : g.c.inside outData := ⟨⟨_,store⟩,sp'.trans sp,saved.2.1.trans kept.1,
    saved.1.trans kept.2.1,df⟩
  have done := save_exec save (ctx.advance before) pl ins store
  rw [pos_push,show word outData.regs .arg0 = outData.regs.rax from val] at done
  refine eventually_weaken _ _ _ _ ?_ done
  rintro q ⟨pc,h⟩
  obtain ⟨inside,early,safe,w',memory,keep,read⟩ := h.before before
  exact ⟨pc,w',pre.kept ctx keep inside memory,keep,early,safe,_,read,adm,decode⟩

end LeanGen.X64.Preservation
