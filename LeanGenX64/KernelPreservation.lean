import LeanGenX64.Preservation.Selected

/-! Every successfully compiled Cde kernel, including the unary selector
and stack paths, in Kraken's System V x86-64 semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation
open CdeTop (Param ProcArgs Kernel)
open X64Cde (kernelOperations)
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

variable {ps : List Param} {r : Cde.Scalar} {name : String} {m : Image}
    {mid final : BuildState} {ret : Slot} {src : ProcArgs ps → Except Semantics.Fault r.denote}

/-- One stack bound works for every input and every placement of the
compiled program. The bound includes the return address and stack arguments. -/
def Agrees {ps : List Param} {r : Cde.Scalar} (name : String) (program : Program)
    (source : ProcArgs ps → Except Semantics.Fault r.denote) : Prop :=
  ∃ need : Nat, need ≤ 32832 ∧ need % 16 = 0 ∧
    ModuleAgrees program need name ps r source

/-- Only one word of scratch stack is required in the absence of external calls. -/
theorem RuntimeLinked.of_no_calls (m : Image)
    (abort : callOp "abort" ∉ m.program) (cast : callOp "lean_gen_cast" ∉ m.program)
    (f32 : callOp "lean_gen_f32" ∉ m.program) (f64 : callOp "lean_gen_f64" ∉ m.program) :
    RuntimeLinked m 8 where
  room := Nat.le_refl _
  fit := by decide
  abort h := (abort h).elim
  cast _ h := (cast (List.mem_of_getElem? h)).elim
  f32 _ h := (f32 (List.mem_of_getElem? h)).elim
  f64 _ h := (f64 (List.mem_of_getElem? h)).elim

end LeanGen.X64.Preservation

namespace LeanGen.X64
open CdeTop (Param Kernel ProcArgs)
open Preservation

variable {ps : List Param} {r : Cde.Scalar} {name : String} {program : Program}

/-- The instructions returned by the compiler agree with the direct evaluator
for valid calls. Bounds faults and divergence have their own observations. -/
theorem compileKernel_correct (p : Kernel ps r)
    (compiled : X64Cde.kernelProgram name p = .ok program) :
    Agrees (ps := ps) (r := r) name program (Semantics.evalKernel p) := by
  cases selected : leaf? ⟨name,ps,r,(p X64Cde.top).describe {}⟩ with
  | some f =>
    obtain ⟨rfl,rfl⟩ := Leaf.signature selected
    obtain ⟨_,f',rfl,chosen | ⟨no,_⟩⟩ := X64Cde.kernelProgram_source compiled
    · obtain rfl := Option.some.inj (selected.symm.trans chosen)
      refine ⟨0,by decide,rfl,?_⟩
      intro m front tail link extra total rt budget fit
      refine selected_callee (k := front.length) (i := 0) (tail := tail)
        (fun h e => Native.Leaf.source_correct generator p h e) selected ?_ (by have := rt.room; omega)
      rw [link,List.append_assoc,List.drop_left]
      simp [segment,lower]
    · rw [no] at selected
      contradiction
  | none =>
    obtain ⟨ret,mid,final,entered,last,rfl⟩ := kernel_entry compiled selected
    have closed : Closed empty := fun h => h
    have entries : Entries empty name ps r (Semantics.evalKernel p) ret mid := entered
    obtain ⟨bound,_⟩ := shape closed entries last
    obtain ⟨small,aligned⟩ := cost_bound ps bound
    refine ⟨_,small,aligned,?_⟩
    intro m front tail link extra total rt budget fit
    refine regular closed entries last (idx := front.length) (offset := 0) (tail := tail)
      ?_ (need := 0) rt (by omega) fit (fun h => False.elim h)
    rw [link,List.append_assoc,List.drop_left]
    rfl

theorem compileKernel_spec (p : Kernel ps r) (spec : ProcArgs ps → r.denote)
    (compiled : X64Cde.kernelProgram name p = .ok program)
    (correct : ∀ xs, Semantics.evalKernel p xs = .ok (spec xs)) :
    Agrees (ps := ps) (r := r) name program (fun xs => .ok (spec xs)) := by
  rw [← funext correct]
  exact compileKernel_correct p compiled

end LeanGen.X64
