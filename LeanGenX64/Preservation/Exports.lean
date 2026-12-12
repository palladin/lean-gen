import LeanGenX64.Preservation.Selected

/-! Procedure contracts compose in program order. A caller can use each
earlier definition with the stack space left below its own frame. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open CdeTop (Param ProcArgs)
open X64Cde (kernelOperations callee procedureAction)
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

variable {env : Cde.Dim.Env} {ps : List Param} {r : Cde.Scalar} {name : String}
    {fs : Module} {need : Nat} {fn : Semantics.Function ps r} {f : Function}

/-- The semantic linker returns curried functions. Each invocation applies
all arguments before comparing with the machine result. -/
abbrev Implements (fs : Module) (need : Nat) (name : String) (ps : List Param) (r : Cde.Scalar)
    (fn : Semantics.Function ps r) : Prop :=
  ModuleAgrees (lower (Module.plan fs)) need name ps r (Semantics.applyInputs ps fn)

theorem Implements.grow {more : Nat} (h : Implements fs need name ps r fn) (le : need ≤ more) :
    Implements fs more name ps r fn :=
  fun m front tail eq extra bytes rt room => h m front tail eq extra bytes rt (by omega)

def imports (env : Cde.Dim.Env) (fs : Module) (need : Nat) : Relation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol ps r a b := Implements fs need (callee b).name ps r a

/-- Record the function's position before expanding individual steps. -/
def Located (fs : Module) (f : Function) :=
  ∃ left right : List Step, Native.Module.directives fs = left ++ f.code ++ right

theorem Located.place {m : Image} {front tail : Program} (h : Located fs f)
    (link : m.program = front ++ lower (Module.plan fs) ++ tail) :
    ∃ idx offset after, m.program.drop idx = segment f.code offset ++ after := by
  obtain ⟨left,right,found⟩ := h
  have eq : lower (Module.plan fs) = segment (left ++ f.code ++ right) 0 := by
    simp [lower,Module.plan,found,segment]
  refine ⟨front.length + (segment left 0).length,left.length + 0,
    segment right ((left ++ f.code).length+0) ++ tail,?_⟩
  rw [← List.drop_drop,link,eq,segment_append,segment_append]
  simp only [List.append_assoc,List.drop_left]

theorem selected_implements {t : CdeTop.Link.Term} (valid : Native.Leaf.Inline fn t)
    (selected : leaf? ⟨name,ps,r,t⟩ = some f) (loc : Located fs f) :
    Implements fs need name ps r fn := by
  obtain ⟨rfl,rfl⟩ := Leaf.signature selected
  intro m front tail link extra bytes rt room fit
  obtain ⟨idx,offset,after,placed⟩ := loc.place link
  exact selected_callee (valid rfl rfl) selected placed (by have := rt.room; omega)

theorem regular_implements {body : kernelOperations.Proc ps r}
    (compiled : Build.function name (.scalar r) (procedureAction body) = .ok f)
    (entered : ∀ (xs : ProcArgs ps) (ret : Slot) (mid : BuildState),
      (procedureAction body).run {name} = .ok (ret,mid) →
        Entry (dimensions ps xs) r (imports (dimensions ps xs) fs need) {name}
          (actuals ps xs) (Semantics.applyInputs ps fn xs) ret mid)
    (loc : Located fs f) :
    ∃ bytes, bytes ≤ 32832 ∧ bytes % 16 = 0 ∧ Implements fs (need+bytes) name ps r fn := by
  obtain ⟨final,run,layout⟩ := Frame.function_layout compiled
  obtain ⟨ret,mid,built,last⟩ := Build.bind_ok (a := procedureAction body) (b := Build.load .arg0) run
  let R := fun env => imports env fs need
  have closed : Closed R := fun h => h
  have entries : Entries R name ps r (Semantics.applyInputs ps fn) ret mid :=
    fun xs => entered xs ret mid built
  obtain ⟨bound,_⟩ := shape closed entries last
  obtain ⟨small,aligned⟩ := cost_bound ps bound
  refine ⟨_,small,aligned,?_⟩
  intro m front tail link extra bytes rt room fit
  obtain ⟨idx,offset,after,placed⟩ := loc.place link
  rw [layout] at placed
  refine regular closed entries last placed rt room fit ?_
  intro env ps' r' a b h k budget fits
  exact h m front tail link extra k rt budget fits

end LeanGen.X64.Preservation
