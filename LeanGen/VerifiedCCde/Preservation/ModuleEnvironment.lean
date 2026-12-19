import LeanGen.VerifiedCCde.Preservation.ModuleLayout
import LeanGen.VerifiedCCde.Preservation.InternalCall

/-! The caller supplies the linked function blocks and host services. The target definition and its signature follow from the checked tree. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

/-- Memory at entry to the module or to a nested procedure. -/
structure Within (w : World) (origin f : Store) : Prop where
  unit : f.act.unit = 0
  active : Activation f.mem.next f
  changes : Changes w origin.mem.next origin.mem f.mem

def Installed (u : Checked) (w : World) (f : Store) :=
  ∀ d ∈ u.ast.functions, d.body.isSome →
    ∃ b blk, w.program.resolve 0 d.symbol = some b ∧ f.mem.blocks b = some blk ∧
      blk.alive ∧ blk.kind = .function (some 0) d.symbol

structure ModuleReady (u : Checked) (w : World) (origin : Store) : Prop where
  unit : origin.act.unit = 0
  activation : Activation origin.mem.next origin
  functions : Installed u w origin
  host : ∀ f, Within w origin f → Runtime w f.mem.next f {imports := u.ast.functions}

variable {u : Checked} {origin f g : Store} {w : World} {E : EnvSpec}
    {fn : Function} {cs : Array Composite} {c : Context} {d : FunctionDecl} {body : FunctionBody}
    {as : List Argument} {ids : List Nat}

theorem Within.working (h : Within w origin f) (work : Working w f.mem.next f g) :
    Within w origin g :=
  ⟨work.future.unit.trans h.unit,work.act.current,
    h.changes.trans ((work.future.changes (Nat.le_refl _)).lower h.changes.next)⟩

theorem Within.placed (h : Within w origin f)
    (bound : Placed (f.beginCall d body) 0 as g ids) : Within w origin g :=
  ⟨bound.unit.trans h.unit,bound.active,h.changes.trans ((bound.changes w).lower h.changes.next)⟩

theorem ModuleReady.start (h : ModuleReady u w origin) : Within w origin origin :=
  ⟨h.unit,h.activation,.refl _⟩

theorem ModuleReady.noRuntime (unit : origin.act.unit = 0)
    (act : Activation origin.mem.next origin) (functions : Installed u w origin)
    (names : ∀ d ∈ u.ast.functions, d.name ≠ "abort" ∧ ¬serviceName d.name) :
    ModuleReady u w origin := by
  refine ⟨unit,act,functions,fun f _ => ⟨?_,?_⟩⟩
  · rintro ⟨decl,mem,eq⟩
    exact False.elim ((names decl mem).1 eq)
  · rintro _ valid ⟨decl,mem,rfl⟩
    exact False.elim ((names decl mem).2 valid)

theorem EmittedFunction.runtime (loc : EmittedFunction u.ast fn cs c)
    (host : ModuleReady u w origin) (here : Within w origin f) :
    Runtime w f.mem.next f c := by
  have avail := host.host f here
  exact ⟨fun h => avail.abort (loc.imports _ h),
    fun name valid h => avail.service name valid (loc.imports _ h)⟩

theorem EmittedFunction.site (loc : EmittedFunction u.ast fn cs c)
    (host : ModuleReady u ⟨u.source,E⟩ origin) (here : Within ⟨u.source,E⟩ origin f) :
    ∃ b, InternalSite ⟨u.source,E⟩ f fn.name
      (entry fn.name (scalar fn.result) c) (functionBody c) b := by
  let d := entry fn.name (scalar fn.result) c
  obtain ⟨b,blk,res,block,live,kind⟩ := host.functions d loc.member rfl
  have lt : b < origin.mem.next := Nat.lt_of_not_ge fun le => by
    rw [host.activation.memory.bounded b le] at block; cases block
  have typed := ((VerifiedCC.Main.sourceCheck_ok_iff _).mp u.accepted).1.2.1
  have unique := VerifiedCC.Frontend.Typed.funcsNodup typed
  have lookup : u.ast.functions.toList.find? (·.symbol == fn.name) = some d :=
    VerifiedCC.Proof.WellTyped.find_symbol_eq unique (Array.mem_toList_iff.mpr loc.member)
  refine ⟨b,?_,⟨blk,here.changes.function lt (Nat.le_refl _) block kind,live,?_⟩,?_,rfl,?_⟩
  · rw [here.unit]; exact res
  · rw [here.unit]; exact kind
  · rw [here.unit]
    change (match u.ast.functions.toList.find? (·.symbol == fn.name) with
      | some x => x.body.map (x, ·)
      | none => none) = _
    rw [lookup]
    rfl
  · rintro (bad | ⟨_,⟨i,other⟩,mem,bad⟩)
    · cases bad
    change (i,other) ∈ ([(0,u.ast)] : List (Nat × LeanCFrontend.Ast.Program)).flatMap
      (fun (u,p) => (p.functions.toList.filter fun d =>
        decide (symOf u d.symbol d.linkage = ⟨none,fn.name⟩)).map (u,·)) at mem
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map,
      List.mem_filter,decide_eq_true_eq,Prod.mk.injEq] at mem
    obtain ⟨x,⟨hx,eq⟩,_,rfl⟩ := mem
    have same := congrArg Sym.name eq
    have symbol : x.symbol = fn.name := by
      unfold symOf at same; split at same <;> exact same
    have found := VerifiedCC.Proof.WellTyped.find_symbol_eq unique hx
    rw [symbol,lookup] at found
    cases found
    cases bad

end LeanGen.VerifiedCCde.Preservation
