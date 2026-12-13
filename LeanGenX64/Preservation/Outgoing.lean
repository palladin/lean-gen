import LeanGenX64.Preservation.Fill

/-! A partially applied call retains the evaluated arguments until the
last operand has been computed. Arrays are read from the caller's frame
or from its immutable inputs, including repeated references. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Std.ExtHashMap Kraken.X64.SysV
open Cde (Region Ty Dim)
open CdeTop (Param ProcArgs)
open X64Cde (kernelOperations operand expressionAction)

variable {env : Dim.Env} {R : Relation env} {g : World} {s u z : BuildState} {w w' : Words}
    {σ : Region} {t : Ty} {d : MachineData} {k r : Cde.Scalar} {ps : List Param}
    {v : Slot} {raw : UInt64} {xs : Array k.denote} {n off : Nat}

def World.saved (g : World) (w : Words) :=
  (cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.part w) ⋆ g.memory

theorem Contents.readable {a : Dim} {ys : Vector k.denote (a.eval env)}
    (h : Contents env g w (.array a (.scalar k)) ys raw) (closed : g.c.borrow = .empty) :
    Readable (g.saved w) k ys.toArray raw := by
  rcases h with input | ⟨off,rfl,align,fits,owned,base,stored⟩
  · exact Readable.frame input
  have res : Resident env g w (.array a (.scalar k)) ys off :=
    ⟨.array base,align,fits,owned,stored⟩
  intro i hi
  let j : Fin (a.eval env) := ⟨i, by simpa using hi⟩
  have child := res.child j
  have step : extent env (.scalar k) = k.width/8 := by
    simp [extent,cellCount,leafType,nativeType,LeanGen.Native.NativeType.bytes]
  have width : Width (k.width/8) := leaf_width (.scalar k)
  have size := child.fits
  have pos := width.pos
  have room : (off+i*(k.width/8))/8 < g.c.capacity := by
    unfold Fits at size
    rw [closed,step] at size
    change off + i * (k.width/8) + k.width/8 ≤ g.c.capacity * 8 ∨
      bufferStart ≤ off + i * (k.width/8) ∧ off + i * (k.width/8) + k.width/8 ≤ bufferStart + 0 at size
    omega
  have aligned := child.aligned
  rw [step] at aligned
  obtain ⟨x, ⟨ok,eq⟩, enc⟩ := child.stored
  obtain ⟨tail,cell,_⟩ := stack_cell (w := w) room (width.fit aligned)
  unfold Encoded at enc
  rw [step,storeValue_bytes] at enc
  have addr : g.c.address off = g.c.sp + off.toUInt64 := by
    rw [Activation.address,ite_eq_left (by have := g.c.space; unfold bufferStart; omega)]
  change localBytes w (off+i*(k.width/8)) (k.width/8) = _ at enc
  rw [enc] at cell
  refine ⟨x,ok,eq,(tail ⋆ g.c.borrow.part w) ⋆ g.memory,?_⟩
  rw [World.saved,cell,addr,Nat.toUInt64,UInt64.ofNat_add,UInt64.add_assoc]
  simp only [sep_assoc]
  rfl

def Available (c : Activation) (w : Words) (args : Array Slot) : Prop :=
  ∀ i (hi : i < args.size), ∃ x, Holds c w args[i] x

def Installed (c : Activation) (w : Words) (args : Array Slot) (regs : Reg64s) : Prop :=
  ∀ i (hi : i < args.size), Holds c w args[i] (arg regs i)

theorem Available.push {c : Activation} {args : Array Slot} (a : Available c w args)
    (h : Holds c w v raw) : Available c w (args.push v) := by
  intro i hi
  rw [Array.getElem_push]
  split
  · exact a i _
  · exact ⟨_,h⟩

theorem Installed.push {c : Activation} {args : Array Slot} {regs : Reg64s}
    (h : Installed c w (args.push v) regs) :
    Installed c w args regs ∧ Holds c w v (arg regs args.size) := by
  constructor
  · intro i hi
    simpa only [Array.getElem_push_lt hi] using h i (by simp; omega)
  · simpa only [Array.getElem_push_eq] using h args.size (by simp)

def Executes (m : Image) (bytes : Nat) (name : String) (P : DataMem → Prop)
    (d : MachineData) (ra : Int64) (k : Cde.Scalar) (result : Except Semantics.Fault k.denote) : Prop :=
  ∃ idx, m.program[idx]? = some (.label name) ∧
    Observes m result (fun x q =>
      q.pc = ra ∧ Ret bytes P ra d q.data ∧ Admissible (.scalar k) q.data.regs.rax ∧
        Runtime.decode k q.data.regs.rax = x) (m.atPC idx d)

/-- With seven argument words a padding cell occupies the eighth word on the stack. -/
def padding (n : Nat) (d : MachineData) (y : UInt64) (P : DataMem → Prop) :=
  if n = 7 then Frame.Cell y.toBitVec (d.regs.rsp.toBitVec+16) ⋆ P else P

def callFrame (n : Nat) (d : MachineData) (x y : UInt64) (P : DataMem → Prop) :=
  Frame.Arguments n d x y (padding n d y P)

/-- Instantiating the remaining arguments suffices to obtain a complete
call. Stability under extra temporary slots allows left-to-right evaluation. -/
structure Prepared (g : World) (s : BuildState) (w : Words) (name : String)
    (ps : List Param) (r : Cde.Scalar) (fn : Semantics.Proc r ps) (args : Array Slot) : Prop where
  plain : CanPassArrays g ps
  available : ∀ {w'}, Kept s w w' → Available g.c w' args
  linked : ∃ j : Nat, g.image.program[j]? = some (.label name)
  room : callBytes (args.size + arity ps) ≤ g.extra
  finish : ∀ {w'}, Kept s w w' → ∀ (xs : ProcArgs ps) (d : MachineData) (ra : Int64)
    (n : Nat) (x y : UInt64), n = args.size + arity ps →
    Installed g.c w' args (given n d x y) →
    Conforms (given n d x y) (g.saved w') args.size (actuals ps xs) →
    Kraken.X64.SysV.Call (g.extra-callBytes n) (callFrame n d x y (g.saved w')) ra d →
    Executes g.image (g.extra-callBytes n) name (callFrame n d x y (g.saved w')) d ra r
      (Semantics.applyBody ps fn xs)

variable {name : String} {fn : Semantics.Proc r ps} {args : Array Slot}

theorem Prepared.later (h : Prepared g s w name ps r fn args)
    (e : Extends s u) (keep : Kept s w w') : Prepared g u w' name ps r fn args :=
  ⟨h.plain, fun k => h.available (keep.trans e.size k),h.linked,h.room,fun k => h.finish (keep.trans e.size k)⟩

theorem Prepared.start {f : Semantics.Function ps r}
    (plain : CanPassArrays g ps) (h : Callee g.image g.extra name ps r (Semantics.applyInputs ps f)) :
    Prepared g s w name ps r (Semantics.enter ps f) #[] := by
  obtain ⟨idx,label,room,run⟩ := h
  refine ⟨plain, fun _ i hi => by simp at hi, ⟨_,label⟩,by simpa using room,?_⟩
  intro w' _ xs d ra n x y hn _ inputs call
  simp at hn
  subst n
  rw [Semantics.applyBody_enter]
  refine ⟨_,label,run xs d x y ra (padding _ d y (g.saved w')) ?_ call⟩
  unfold padding
  split
  · exact Native.Conforms.frame inputs
  · exact inputs

theorem Prepared.scalar {f : Semantics.Proc r (.base k :: ps)} {x : k.denote}
    (prior : Prepared g s w name (.base k :: ps) r f args)
    (a : Operand g s w v raw) (h : Raw env g (.scalar k) x raw) :
    Prepared g s w name ps r (f x) (args.push v) := by
  refine ⟨fun i hi => prior.plain i (List.mem_cons_of_mem _ hi),fun keep => (prior.available keep).push (a.2.2.kept a.1 keep),
    prior.linked,?_,?_⟩
  · have eq : _ := prior.room
    simp only [Array.size_push,arity] at eq ⊢
    apply Nat.le_trans _ eq
    exact Nat.le_of_eq (congrArg callBytes (by omega))
  intro w' keep xs d ra n a₁ a₂ hn installed inputs call
  obtain ⟨prev,last⟩ := installed.push
  have eq := last.unique (a.2.2.kept a.1 keep)
  have run := prior.finish keep (ProcArgs.cons (.base k) ps x xs) d ra n a₁ a₂
    (by simp only [Array.size_push,arity] at hn ⊢; omega) prev
  rw [Semantics.applyBody_cons, ProcArgs.uncons_cons,actuals,ProcArgs.uncons_cons] at run
  rw [Array.size_push] at inputs
  exact run ⟨eq.symm ▸ h,inputs⟩ call

theorem Prepared.array {f : Semantics.Proc r (.array k :: ps)} {a : Dim}
    {x : Vector k.denote (a.eval env)} {l : Slot} {len : UInt64}
    (prior : Prepared g s w name (.array k :: ps) r f args) (ctx : Scope g R s)
    (size : Operand g s w l len) (eq : len.toNat = a.eval env)
    (ptr : Operand g s w v raw) (h : Contents env g w (.array a (.scalar k)) x raw) :
    Prepared g s w name ps r (f x.toArray) ((args.push l).push v) := by
  refine ⟨fun i hi => prior.plain i (List.mem_cons_of_mem _ hi),fun keep => ((prior.available keep).push
    (size.2.2.kept size.1 keep)).push (ptr.2.2.kept ptr.1 keep),
    prior.linked,?_,?_⟩
  · have eq : _ := prior.room
    simp only [Array.size_push,arity] at eq ⊢
    apply Nat.le_trans _ eq
    exact Nat.le_of_eq (congrArg callBytes (by omega))
  intro w' keep xs d ra n a₁ a₂ hn installed inputs call
  obtain ⟨prev,last⟩ := installed.push
  obtain ⟨prev,first⟩ := prev.push
  have e := last.unique (ptr.2.2.kept ptr.1 keep)
  rw [Array.size_push] at e
  have le := first.unique (size.2.2.kept size.1 keep)
  have run := prior.finish keep (ProcArgs.cons (.array k) ps x.toArray xs) d ra n a₁ a₂
    (by simp only [Array.size_push,arity] at hn ⊢; omega) prev
  rw [Semantics.applyBody_cons,ProcArgs.uncons_cons,actuals,ProcArgs.uncons_cons] at run
  rw [Array.size_push,Array.size_push] at inputs
  exact run ⟨by rw [le,eq,Vector.size_toArray], e.symm ▸ (h.kept ctx keep).readable (prior.plain k (List.Mem.head _)),
    inputs⟩ call

end LeanGen.X64.Preservation
