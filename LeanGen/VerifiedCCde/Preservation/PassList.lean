import LeanGen.VerifiedCCde.Preservation.PassValue

/-! Every possible binding of the call operands gives the same parameter cells. The parameter blocks are fresh, distinct and live. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep
open Argument (params)

inductive Stored (f : Store) : Nat → List Argument → Prop where
  | nil {i} : Stored f i []
  | cons {i : Nat} {b : Nat} {a : Argument} {as} :
    f.act.locals s!"a{i}" = some b →
    Encoded f.mem b 0 a.chunk a.size a.value →
    Stored f (i+1) as → Stored f i (a :: as)

structure Placed (f : Store) (i : Nat) (as : List Argument) (g : Store) (ids : List Nat) : Prop where
  unit : g.act.unit = f.act.unit
  body : g.act.body = f.act.body
  fn : g.act.fn = f.act.fn
  log : g.log = f.log
  active : Activation g.mem.next g
  next : f.mem.next ≤ g.mem.next
  changes : ∀ w, Changes w f.mem.next f.mem g.mem
  prior : ∀ j : Nat, j < i → g.act.locals s!"a{j}" = f.act.locals s!"a{j}"
  blocks : ∀ b, b < f.mem.next → g.mem.blocks b = f.mem.blocks b
  stored : Stored g i as
  fresh : ∀ b ∈ ids, f.mem.next ≤ b ∧ b < g.mem.next
  live : LiveDistinct g.mem ids

variable {w : World} {f g : Store} {a : Argument} {as : List Argument}
    {b i j base : Nat} {ids : List Nat} {m : Mem}

@[simp] theorem param_eq : s!"a{i}" = s!"a{j}" ↔ i = j := by
  change "a" ++ toString i = "a" ++ toString j ↔ _
  simp [Nat.toString_eq_repr]

theorem Activation.current (h : Activation base f) : Activation f.mem.next f :=
  ⟨h.memory,Nat.le_refl _,h.bound,h.unique⟩

theorem Placed.cons (lp : LP64 w) (act : Activation base f)
    (tail : Placed (Argument.place f i a) (i+1) as g ids) :
    Placed f i (a :: as) g (f.mem.next :: ids) := by
  have large : f.mem.next < (Argument.place f i a).mem.next := by rw [Argument.next]; exact Nat.lt_succ_self _
  have fresh : ∀ b ∈ ids, f.mem.next < b ∧ b < g.mem.next := by
    intro b mem
    obtain ⟨lo,hi⟩ := tail.fresh b mem
    exact ⟨Nat.lt_of_lt_of_le large lo,hi⟩
  have bound : g.act.locals s!"a{i}" = some f.mem.next := by
    rw [tail.prior i (Nat.lt_succ_self _)]
    simp [Argument.place,Argument.reserve,Store.replace,Store.allocate,Act.bind,Argument.formalAt,parameterAt]
  obtain ⟨blk,hb,ok,more⟩ := (Argument.places lp act i a).2
  have get := (tail.blocks _ large).trans hb
  refine ⟨tail.unit,tail.body,tail.fn,tail.log,tail.active,
    Nat.le_trans (Nat.le_of_lt large) tail.next,?_,?_,?_,
    .cons bound ⟨blk,get,ok,more⟩ tail.stored,?_,?_,?_⟩
  · intro w
    have first : Changes w f.mem.next f.mem (Argument.place f i a).mem :=
      (Changes.allocate f.mem a.size a.size _).trans (.write _ (Nat.le_refl _) 0 a.encoded)
    exact first.trans ((tail.changes w).lower (Nat.le_of_lt large))
  · intro j lt
    rw [tail.prior j (by omega)]
    simp [Argument.place,Argument.reserve,Store.replace,Store.allocate,Act.bind,
      Argument.formalAt,parameterAt,Nat.ne_of_lt lt]
  · intro b lt
    exact (tail.blocks b (Nat.lt_trans lt large)).trans (Argument.earlier lt)
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le large tail.next⟩
    · exact ⟨Nat.le_of_lt (fresh _ rest).1,(fresh _ rest).2⟩
  · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (fresh _ h).1,tail.live.1⟩
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨blk,get,ok.2.1⟩
    · exact tail.live.2 _ rest

theorem placeArguments (lp : LP64 w) (act : Activation base f) (i : Nat) (as : List Argument) :
    ∃ g ids, Placed f i as g ids ∧
      BindParams w.program f.act f.mem (params i as) (as.map Argument.value) g.act g.mem ids ∧
      ∀ a' m' bs, BindParams w.program f.act f.mem (params i as) (as.map Argument.value) a' m' bs →
        a' = g.act ∧ m' = g.mem ∧ bs = ids := by
  induction as generalizing f i with
  | nil =>
    refine ⟨f,[],⟨rfl,rfl,rfl,rfl,act.current,Nat.le_refl _,fun _ => .refl _,fun _ _ => rfl,
      fun _ _ => rfl,.nil,by simp,by simp [LiveDistinct]⟩,.nil,?_⟩
    intro _ _ _ step
    cases step
    exact ⟨rfl,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨g,ids,placed,run,only⟩ := ih (Argument.places lp act i a).1 (i+1)
    refine ⟨g,_,placed.cons lp act,(Argument.bind_iff lp act).mpr ⟨_,rfl,run⟩,?_⟩
    intro d m bs step
    obtain ⟨tail,rfl,bound⟩ := (Argument.bind_iff lp act).mp step
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ bound
    exact ⟨rfl,rfl,rfl⟩

end LeanGen.VerifiedCCde.Preservation
