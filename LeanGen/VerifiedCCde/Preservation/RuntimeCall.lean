import LeanGen.VerifiedCCde.Preservation.Function

/-! The external-call boundary for runtime imports. Scalar arguments do not
share new blocks with the host. A call records the function signature it used. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {name : String} {ty : FunType} {xs : List UInt64}
    {args : Array Expr} {fn : Expr} {rs : List RExpr} {fps : List Footprint}
    {ec : ExprCont} {k : Cont} {stk : List Frame} {m m' : Mem} {b home : Nat}

variable {ts : List CType} {vs : List Val} {abis : List AbiVal}

/-- All blocks already reachable by the environment are shared. -/
def Shared (m : Mem) : Prop :=
  ∀ b blk, Mem.Reachable m [] b → m.blocks b = some blk → blk.shared = true

private theorem shared_numeric (h : Shared m) (numeric : ∀ v ∈ vs, ∃ n, v = .int n) :
    ∀ b blk, Mem.Reachable m vs b → m.blocks b = some blk → blk.shared = true := by
  rintro b blk ⟨alive, reach⟩ atBlock
  apply h b blk _ atBlock
  refine ⟨alive, ?_⟩
  rcases reach with exposed | ⟨v, mem, via⟩ | stored
  · exact .inl exposed
  · obtain ⟨_, rfl⟩ := numeric _ mem
    cases via
  · exact .inr (.inr stored)

private theorem shared_only (h : Shared m) (numeric : ∀ v ∈ vs, ∃ n, v = .int n)
    (expose : Mem.ExposeClosure vs m m') :
    m' = m := by
  cases expose with
  | done => rfl
  | step share =>
    cases share with
    | mk reach atBlock privateBlock =>
      rw [shared_numeric h numeric _ _ reach atBlock] at privateBlock
      contradiction

/-- Linking and contract facts supplied by the runtime. No evaluation result
or simulated C step is assumed. -/
structure ImportLink (w : World) (f : Store) (name : String) (ty : FunType)
    (ts : List CType) (vs : List Val) (b home : Nat) : Prop where
  target : LP64 w
  resolves : w.program.resolve f.act.unit name = some b
  external : ∃ blk, f.mem.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function none name
  typed : (w.environment.contract name).type = some (home, ty)
  compatible : ExtCallOK w.program w.environment f.mem f.act.unit name ty ts vs
    home ty (w.environment.contract name).knr
  result : noAbiTy w.program.target ty.ret.ty = false
  shared : Shared f.mem
  pre : ∀ mem : Mem, (w.environment.contract name).pre (w.program.profile f.act.unit).std f.log
    (vs.map mem.argView) mem.sharedView

/-- Built-in runtime functions still take word arguments. -/
abbrev Imported (w : World) (f : Store) (name : String) (ty : FunType) (xs : List UInt64)
    (b home : Nat) := ImportLink w f name ty (argTypes xs) (values xs) b home

/-- Scalar arguments evaluated in the caller, with their unique external representation. -/
structure CallArgs (w : World) (f : Store) (args : Array Expr) (ts : List CType)
    (vs : List Val) (abis : List AbiVal) : Prop where
  types : args.toList.map (·.ty.ty) = ts
  eval : Arguments w f (args.toList.map RExpr.src) vs
  numeric : ∀ v ∈ vs, ∃ n, v = .int n
  scalar : ∀ t ∈ ts, ∃ i, t = .int i
  abi : ToAbiList w.program.target (w.program.comps f.act.unit) (w.program.enums f.act.unit)
    f.mem (ts.zip vs) f.mem abis
  unique : ∀ {mem vals}, ToAbiList w.program.target (w.program.comps f.act.unit)
    (w.program.enums f.act.unit) f.mem (ts.zip vs) mem vals → mem = f.mem ∧ vals = abis
  length : abis.length = vs.length

def bindImport (w : World) (f : Store) (name : String) (ty : FunType) (home : Nat) :=
  f.mem.bindExt name home ty (w.environment.contract name).knr

theorem ImportLink.allows (h : ImportLink w f name ty ts vs b home)
    (vals : valsOf rs = some (.ptr (.blk b 0) :: vs, fps)) : AllowsCall w f rs := by
  intro p vs fs id blk sym mem eq atId block kind
  rw [vals] at eq; cases eq
  cases atId
  obtain ⟨_, hb, _, extern⟩ := h.external
  rw [hb] at block; cases block
  rw [extern] at kind; cases kind
  exact h.pre mem

theorem ImportLink.start (h : ImportLink w f name ty ts vs b home)
    (arguments : CallArgs w f args ts vs abis)
    (vals : valsOf rs = some (.ptr (.blk b 0) :: vs, fps)) (reads : ∀ g ∈ fps, Reads g) :
    Starts w f fn args ty rs ec k stk (some (.extCall name abis))
      (waiting name abis ty.ret (.hole fps.flatten) ec k f.act stk (bindImport w f name ty home)) := by
  obtain ⟨_, block, live, kind⟩ := h.external
  refine .external .here vals (noConflict_reads reads) rfl block live kind ?_ h.result ?_
    (h.pre f.mem) ?_ ?_ (.done (shared_numeric h.shared arguments.numeric))
  · rw [arguments.types]; exact h.compatible
  · rw [arguments.types]
    rintro ⟨t, mem, _, rfl⟩
    obtain ⟨_, eq⟩ := arguments.scalar _ (List.mem_of_mem_drop mem)
    contradiction
  · rw [arguments.types]; exact arguments.abi
  · exact arguments.length

private theorem Arguments.rootDetails {vs : List Val} {fn' args' ty' gen rt kids t e}
    (h : Arguments w f rs vs)
    (plug : Plug (invoking fn args ty rs) (.op (.call fn' args' ty' gen) rt kids) t e) :
    kids = rs ∧ e = t ∧ args' = args ∧ ty' = ty := by
  cases plug with
  | here => exact ⟨rfl, rfl, rfl, rfl⟩
  | kid mem sub =>
    have inert := (h.quiet (List.mem_of_getElem? mem)).safe _ _ _ sub
    exact (inert.notCall _ _ _ _ _ _ rfl).elim

theorem ImportLink.unique {l : Option Event} {s : State}
    (h : ImportLink w f name ty ts vs b home) (arguments : CallArgs w f args ts vs abis)
    (ready : Arguments w f rs (.ptr (.blk b 0) :: vs))
    (vals : valsOf rs = some (.ptr (.blk b 0) :: vs, fps))
    (start : Starts w f fn args ty rs ec k stk l s) :
    l = some (.extCall name abis) ∧ s =
      waiting name abis ty.ret (.hole fps.flatten) ec k f.act stk (bindImport w f name ty home) := by
  obtain ⟨_, hb, _, external⟩ := h.external
  cases start with
  | internal plug got _ addr block _ kind
  | internalVol plug got _ addr block _ kind
  | internalVa plug got _ addr block _ kind =>
    obtain ⟨rfl, _⟩ := ready.rootDetails plug
    rw [vals] at got; cases got
    cases addr
    rw [hb] at block; cases block
    rw [external] at kind; cases kind
  | external plug got _ addr block _ kind compatible _ _ _ abi _ share =>
    obtain ⟨eq, rfl, rfl, rfl⟩ := ready.rootDetails plug
    rw [eq, vals] at got; cases got
    cases addr
    rw [hb] at block; cases block
    rw [external] at kind; cases kind
    obtain ⟨rfl, rfl, rfl⟩ := compatible.1.2.2.2.1 _ _ h.typed
    rw [arguments.types] at abi
    obtain ⟨eq, rfl⟩ := arguments.unique abi
    subst_vars
    have same := shared_only h.shared arguments.numeric share
    rw [same]
    exact ⟨rfl, rfl⟩

theorem ImportLink.call {Q : Config → Prop} (h : ImportLink w f name ty ts vs b home)
    (arguments : CallArgs w f args ts vs abis) (hc : NotAsm ec)
    (post : ∀ fp, Reaches w Q
      (waiting name abis ty.ret (.hole fp) ec k f.act stk (bindImport w f name ty home),
        f.log ++ [.extCall name abis])) :
    Reaches w Q (.expr (.src (callExpr name ty args)) ec k f.act stk f.mem, f.log) := by
  suffices Exec w.program w.environment f.log (fun s => Reaches w Q (s, f.log))
      (.expr (.src (callExpr name ty args)) ec k f.act stk f.mem) from
    (Reaches.of_exec (w := w) (Q := Reaches w Q) this).bind (fun _ result => result)
  have ops : Arguments w f ((functionRef name ty :: args.toList).map RExpr.src)
      (.ptr (.blk b 0) :: vs) := .cons (.function h.resolves) arguments.eval
  refine exec_call (fn := functionRef name ty) (w := w) (f := f) hc (ops.advance hc ?_)
  intro ts ready done
  obtain ⟨fps, vals, reads, _⟩ := ready.result done
  refine .done (ready.invoke hc done (h.allows vals) ⟨_, _, h.start arguments vals reads⟩ ?_)
  intro l s start
  obtain ⟨rfl, rfl⟩ := h.unique arguments ready vals start
  exact ⟨trivial, post fps.flatten⟩

theorem Imported.call {Q : Config → Prop} (h : Imported w f name ty xs b home)
    (arguments : RuntimeArgs w f args xs) (hc : NotAsm ec)
    (post : ∀ fp, Reaches w Q
      (waiting name (abiArgs xs) ty.ret (.hole fp) ec k f.act stk (bindImport w f name ty home),
        f.log ++ [.extCall name (abiArgs xs)])) :
    Reaches w Q (.expr (.src (callExpr name ty args)) ec k f.act stk f.mem, f.log) := by
  refine ImportLink.call h ⟨arguments.types, arguments.eval, ?_, ?_, toAbiWord h.target _,
    fun abi => toAbiWord_unique h.target abi, by simp [values, abiArgs]⟩ hc post
  · intro v mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, rfl⟩
  · intro t mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, rfl⟩

end LeanGen.VerifiedCCde.Preservation
