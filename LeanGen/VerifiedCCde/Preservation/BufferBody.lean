import LeanGen.VerifiedCCde.Preservation.ReadOnly

/-! Instantiate the full statement theorem at the mutable array ABI. The return postcondition observes the same allocation supplied by the caller. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Dim)
open CdeTop (ArrayScope)
open Native (Actual)
variable {M : Session} {f : Store} {n data slot : Nat} {k r : Cde.Scalar} {xs : Array k.denote}

theorem bufferAt (M : Session) (k : Cde.Scalar) (data slot : Nat) :
    (bufferAtlas M k data slot).roots (ArrayScope k (.param slot)) = some (bufferPlace k data) := by
  simp [bufferAtlas,Atlas.push]

theorem bufferOnly {q : Place} {ρ : Cde.Region}
    (get : (bufferAtlas M k data slot).roots ρ = some q) :
    ρ = ArrayScope k (.param slot) ∧ q = bufferPlace k data := by
  simp only [bufferAtlas,Atlas.push,vacant] at get
  split at get
  · cases get; exact ⟨by assumption,rfl⟩
  · contradiction

theorem bufferSites (M : Session) (k : Cde.Scalar) (data slot : Nat) :
    Sites (bufferAtlas M k data slot) (ArrayScope k (.param slot)) := by
  have empty : Sites (vacant M) .empty := by
    refine ⟨?_,?_,?_⟩
    · intro _ _ _ _ get; cases get
    · intro _ _ get; cases get
    · intro _ _ path; cases path
  exact empty.push (.array (.scalar k)) (by intro _ _ get; cases get)

variable {cs : Array Composite} {args : List Actual} {env : Dim.Env} {R : Relation env} {s : Context}

def bufferContext (M : Session) (k : Cde.Scalar) (data : Nat) (args : List Actual)
    (env : Dim.Env) (s : Context) : Assertion :=
  fun f => Header M k (env s.dimensions.size) data s.params.size f ∧
    ReadOnly M.base data f 0 args

theorem Formals.bufferDomain (M : Session) (k : Cde.Scalar) (data : Nat)
    (h : Formals env (empty env) {composites := cs} args R s) :
    let n := Dim.param s.dimensions.size
    Domain M (bufferAtlas M k data s.dimensions.size) (ArrayScope k n)
      (R.bind (outputLocation env k n) (outputPtr s k)) (pushArray s k) []
      (bufferContext M k data args env s) := by
  let n := Dim.param s.dimensions.size
  let P := bufferContext M k data args env s
  let Γ := bufferAtlas M k data s.dimensions.size
  have dims : Dimensions M.world M.base P {composites := cs} env := by intro i e found; simp at found
  obtain ⟨bind,ds⟩ := h.bindings M.lp (storage := objects env Γ M.world)
    Bindings.empty dims (fun _ pre => pre.2.supplied)
  have dom : Domain M Γ (ArrayScope k n) R (pushArray s k) [] P := by
    refine ⟨bufferSites ..,rfl,⟨fun _ h => h.1.working,by simp,
      fun _ _ h work keep _ => ⟨h.1.keep work keep,h.2.keep keep⟩⟩,
      h.calls (fun h => False.elim h),bind.advance (Nat.le_refl _),?_,?_,?_⟩
    · intro i e found f pre g keep
      change (s.dimensions.push (read (varExpr (formal s word 8))))[i]? = some e at found
      rw [Array.getElem?_push] at found
      split at found
      · rename_i eq
        subst i
        cases found
        have v := SizeValue.ofInteger ((keep.input pre.1.len).value M.lp).integer
        rw [show (env s.dimensions.size).toUInt64.toNat = env s.dimensions.size from
          Nat.mod_eq_of_lt pre.1.fits] at v
        exact v
      · exact ds i e found f pre g keep
    · intro g pre r q get
      obtain ⟨rfl,rfl⟩ := bufferOnly get
      exact .inl pre.1.old
    · intro g pre r q get off bs ok
      obtain ⟨rfl,rfl⟩ := bufferOnly get
      exact ⟨pre.1.write off bs (ok k n rfl),pre.2.write off bs⟩
  let v := formal (pushParam s (formal s word 8)) (ptr (VerifiedCCde.scalar k)) 8
  let ty := Cde.Ty.array n (.scalar k)
  apply dom.bind (r := ArrayScope k n) (t := .ptr ty (ArrayScope k n))
    Cde.Location.fst (read (varExpr v))
  intro g pre dest keep
  have ptr := (keep.pointer pre.1.ptr).value M.lp
  have target : DataType M.world (VerifiedCCde.ptr (VerifiedCCde.scalar k)) .ptr 8 :=
    DataType.pointer M.lp (by
      obtain ⟨i,eq,_⟩ := intTy_ty (scalar_plain k).1
      intro fn; rw [eq]; simp)
  have pos : v = arrayVar (s.params.size+1) k := by
    simp only [v,formal,pushParam,Array.size_push]
    rfl
  rw [pos]
  exact ⟨_,.root (bufferAt ..),target,Points.read (.named _) rfl ptr.val⟩

theorem ParameterNames.pushArray (names : ParameterNames s) (k : Cde.Scalar) :
    ParameterNames (pushArray s k) := by
  intro p mem
  simp only [Preservation.pushArray,pushParam,Array.mem_push] at mem
  rcases mem with (prev | rfl) | rfl
  · exact names p prev
  · exact ⟨s.params.size,rfl⟩
  · exact ⟨s.params.size+1,by simp [formal]⟩

theorem WritableEntry.runs {out : Except Semantics.Fault (r.denote × Array k.denote)}
    (entry : WritableEntry env k r (empty env) {composites := cs} args xs out M.final)
    (given : ReadOnly M.base data M.root 0 args)
    (arg : Mutable M.root (afterInputs 0 args) k xs data) (act : Activation M.root.mem.next M.root)
    (base : M.base = M.root.mem.next)
    (body : M.root.act.body = functionBody M.final)
    (table : List.IsPrefix M.final.composites.toList M.layouts.toList) (fit : LayoutsFit M.root M.world M.final) :
    BodyRuns M.world (functionBody M.final) M.root out r Prod.fst
      (fun x d => Inputs d 0 args ∧ Mutable d (afterInputs 0 args) k x.2 data) := by
  obtain ⟨S,t,h,size,a,b,derivation,eval,code⟩ := entry
  have pos : t.params.size = afterInputs 0 args := h.after
  rw [eval,← pos]
  rw [← pos] at arg
  have dom := h.bufferDomain M k data
  have head := Header.input act base arg
  have stack : Stack env (bufferAtlas M k data t.dimensions.size) M.world M.root.mem
      (ArrayScope k (.param t.dimensions.size)) (xs.toVector.cast size,()) :=
    ⟨⟨_,_,bufferAt ..,arg.input.2.2.2.contents M.lp head.fits size⟩,trivial⟩
  rw [size] at head
  have names := h.names (by simp [ParameterNames])
  refine dom.function (st := (xs.toVector.cast size,())) derivation code
    (names.pushArray k) h.locals h.block ⟨⟨head,given⟩,stack⟩ body table fit
    (fun (v,ys,_) => (v,ys.toArray)) Prod.fst
    (fun x d => Inputs d 0 args ∧ Mutable d t.params.size k x.2 data) ?_
  rintro ⟨v,ys,_⟩ g ⟨⟨header,inputs⟩,⟨q,sz,found,cells⟩,_⟩
  obtain ⟨_,rfl⟩ := bufferOnly found
  exact ⟨rfl,inputs.supplied.inputs,header.output (ys := ys) cells⟩

theorem bufferRuns {p : CdeTop.MutArrayKernel k r}
    (code : (p.body backend (.here (bufferPtr k))).run (pushArray {} k) = .ok ((),M.final))
    (all : ∀ xs : Array k.denote,
      let env := bufferEnv xs
      let a := p.body (Semantics.backendWith env) (.here (bufferLocation k env))
      CdeTop.Operations.Derives ((empty env).bind (bufferLocation k env) (bufferPtr k))
          (.stm (bufferScope k) (.scalar r)) a (p.body backend (.here (bufferPtr k))) ∧
        Semantics.runMutArray p xs = (a (xs.toVector, ())).map (fun (v, ys, _) => (v, ys.toArray)))
    (arg : Mutable M.root 0 k xs data) (act : Activation M.root.mem.next M.root)
    (base : M.base = M.root.mem.next)
    (body : M.root.act.body = functionBody M.final)
    (table : M.layouts = M.final.composites) (fit : LayoutsFit M.root M.world M.final) :
    BodyRuns M.world (functionBody M.final) M.root (Semantics.runMutArray p xs) r Prod.fst
      (fun x d => Mutable d 0 k x.2 data) := by
  obtain ⟨derivation,eval⟩ := all xs
  have entry : WritableEntry (bufferEnv xs) k r (empty _) {} [] xs (Semantics.runMutArray p xs)
      M.final :=
    ⟨_,{},.nil,rfl,_,_,derivation,eval,code⟩
  have run := entry.runs (M := M) (cs := #[]) (by trivial) arg act base body
    (by rw [table]; exact List.prefix_refl _) fit
  intro cont stk
  exact (run cont stk).mono (by
    rintro x _ ⟨g,i,bs,hx,⟨_,result⟩,eq⟩
    exact ⟨g,i,bs,hx,result,eq⟩)

end LeanGen.VerifiedCCde.Preservation
