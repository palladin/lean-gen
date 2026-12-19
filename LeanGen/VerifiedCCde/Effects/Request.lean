import LeanGen.VerifiedCCde.Effects.Statement

/-! Composition at the boundary between Cde expressions and the host.
Each argument uses the ordinary expression proof. The result cell is
private to the continuation and survives later calls and local writes. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E S H : Type} {src : Handler E S} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}

private theorem argument {f : Store} {w : World} {e : Expr} {x : UInt64}
    (lp : LP64 w) (value : ScalarValue w f e .u64 x) :
    Word w f (cast word e) x.toBitVec := by
  obtain ⟨v,ev,eq⟩ := value.argument lp
  exact ((Represents.word v).2.symm.trans eq : v = x) ▸ ev

private theorem arguments {w : World} {s m n d : Context} {base : Nat} {P : Assertion}
    {a b c : Expr} {x y z : Except Semantics.Fault UInt64}
    (lp : LP64 w)
    (l : Evaluation w base P s m x (fun f => ScalarValue w f a .u64))
    (mid : Evaluation w base P m n y (fun f => ScalarValue w f b .u64))
    (r : Evaluation w base P n d z (fun f => ScalarValue w f c .u64)) :
    Evaluation w base P s d (do return Args.mk (← x) (← y) (← z))
      (fun f args => RuntimeArgs w f #[cast word a,cast word b,cast word c] (words args)) := by
  have two := l.pair (Z := together (fun f => ScalarValue w f a .u64)
    (fun f => ScalarValue w f b .u64)) mid Prod.mk fun _ _ _ l m => ⟨l,m⟩
  have three := two.pair (Z := fun f args =>
    RuntimeArgs w f #[cast word a,cast word b,cast word c] (words args)) r
    (fun xy z => Args.mk xy.1 xy.2 z) fun _ _ _ pair last =>
      RuntimeArgs.triple (argument lp pair.1) (argument lp pair.2) (argument lp last)
  cases x <;> cases y <;> exact three

private theorem bind_reply {s : Context} {M : Session} {P : Assertion} {Γ : Atlas}
    {names : List String} {id : Nat} {steps : Array InitStep}
    (dom : Domain M Γ ρ R s names P) (v : LocalVar)
    (name : v.name = s!"v{s.locals.size}") (ty : v.type = word) (lo : M.base ≤ id)
    (prior : PriorName (declared s v steps).locals.size v.name) (r : UInt64) :
    Domain M Γ ρ (R.bind (σ := ρ) (t := .u64) (fun _ => .ok r) ⟨pure (read (varExpr v))⟩)
      (declared s v steps) names (fun z => P z ∧ Holds M.world z v id 8 8 r.toNat) := by
  let J := fun z => Holds M.world z v id 8 8 r.toNat
  have saved : Domain M Γ ρ R (declared s v steps) names (fun z => P z ∧ J z) := by
    apply (dom.advance (Growth.declare name _)).enrich _
    · exact fun _ _ _ snap eq => eq.cell prior snap
    · intro f pre snap r p hit off bs
      apply snap.other _ off bs
      intro eq
      exact dom.fresh pre name lo snap.bound (eq.symm ▸ dom.roots f pre hit)
  apply saved.bind (r := ρ) (t := .u64)
  intro z ph dest keep
  exact ⟨r.toBitVec,⟨ty,.pure (keep.cell prior ph.2).read⟩,(Represents.word r).2⟩

theorem Valid.request (agree : HandlersAgree src host.handle rel) (op : E)
    {a b c a' b' c'}
    {f : (Source env).Exp ρ .u64 → LeanGen.Effects.Stmt E S env ρ t}
    {g : Exp ρ .u64 → Stm ρ t}
    (l : Derives R (.exp ρ .u64) a a') (mid : Derives R (.exp ρ .u64) b b')
    (r : Derives R (.exp ρ .u64) c c')
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y)) :
    Valid host rel R (perform env src op a b c f) (lower host.sig op a' b' c' g) := by
  constructor
  · intro fixed s val last code
    change (do let v ← helper (host.sig.name op) (← a'.run) (← b'.run) (← c'.run)
               (g ⟨pure v⟩).run : Build Unit) s = _ at code
    obtain ⟨_,_,ha,rest⟩ := bind_ok code
    obtain ⟨_,_,hb,rest⟩ := bind_ok rest
    obtain ⟨_,_,hc,rest⟩ := bind_ok rest
    obtain ⟨v,_,make,body⟩ := bind_ok rest
    have ga : Growth _ _ := static l fixed ha
    have gb : Growth _ _ := static mid fixed hb
    have gc : Growth _ _ := static r fixed hc
    exact (((ga.trans gb).trans gc).trans (Extends.helper make).1.growth).trans
      (ih.growth (fixed.bind (fun _ => .error .outOfBounds) v) body)
  intro M Γ s last names P svc dom code space res st h i hi start pre tail k stk
  change (do let v ← helper (host.sig.name op) (← a'.run) (← b'.run) (← c'.run)
             (g ⟨pure v⟩).run : Build Unit) s = _ at code
  obtain ⟨ea,m,ha,rest⟩ := bind_ok code
  obtain ⟨eb,n,hb,rest⟩ := bind_ok rest
  obtain ⟨ec,d,hc,rest⟩ := bind_ok rest
  obtain ⟨_,_,make,body⟩ := bind_ok rest
  have used := (Extends.helper make).2.1
  obtain ⟨rfl,rfl⟩ := helper_ok make
  let name := host.sig.name op
  let p := importing d name helperType
  let v := temporary d
  let e := helperExpr name ea eb ec
  let j := initialized p v e
  have ga : Growth s m := static l dom.fixed ha
  have gb : Growth m n := static mid dom.fixed hb
  have gc : Growth n d := static r dom.fixed hc
  have before := (ga.trans gb).trans gc
  have imp : Growth d p := (Extends.importing ..).growth
  have idx : v.name = s!"v{p.locals.size}" := by unfold p importing; split <;> rfl
  have init : Growth p j := Growth.declare idx _
  have after : Growth j last :=
    ih.growth (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr v))) body
  have area := (space.left after).left (imp.trans init)
  have va := dom.expression l ha (area.left (gb.trans gc)) st
  have vb := (dom.advance ga).expression mid hb ((area.right ga).left gc) st
  have vc := (dom.advance (ga.trans gb)).expression r hc (area.right (ga.trans gb)) st
  have vals := arguments M.lp va vb vc
  have app : Appends d j [.init v.name #[.store #[] e]] := by
    simp [Appends,j,initialized,declared,p,importing]; split <;> rfl
  rw [(vals.appended.trans (app.trans after.appended)).emitted, List.append_assoc,
    List.append_assoc,List.singleton_append]
  refine Evaluation.before (g := fun args =>
    (f (fun _ => .ok (src op args h).1) (st,(src op args h).2)).record
      ⟨op,args,(src op args h).1⟩) vals pre ?_
  intro args z _ entry _ actual
  have here := dom.advance (before.trans imp)
  obtain ⟨mem,decl,prior⟩ := ((space.left after).right (before.trans imp)).fresh idx
  obtain ⟨id,active⟩ := here.workspace.slots z entry.1 _ mem
  have work := here.workspace.working z entry.1
  have slot := active.slot M.lp (work.declared decl)
  obtain ⟨home,link,allow⟩ := svc op ((space.left after).covers.uses _ used) z work args i
  obtain ⟨equal,related⟩ := agree op args h i hi
  let reply := (src op args h).1
  let received := z.responded M.world name home (words args) reply
  have restore : Restores M.world z received :=
    ⟨rfl,work.act.respond.memory,.respond link,fun _ _ => rfl⟩
  have ok := ((here.state st).resume (Nat.le_refl _) entry restore).1
  have fresh := here.fresh ok.1 idx active.1 slot.bound
  have post := here.setCounter ok active.1 fresh reply.toNat
  have saved := bind_reply here v idx rfl active.1 prior reply
  have wrote := (slot.afterResponse (name := name) (home := home) (xs := words args)
    (result := reply)).written reply.toNat
  rw [wrap_unsigned (n := 8) reply.toNat_lt] at wrote
  apply Checks.of_exec
  refine exec_nullSeq (.done (invoke link actual equal.symm allow slot ?_))
  exact (ih.runs svc saved body (space.right ((before.trans imp).trans init)) res st _ _ related
    _ ⟨⟨post.1,wrote⟩,post.2⟩ tail k stk).mono fun _ _ _ result =>
      ⟨result.1,completion.weaken (env := env) (ρ := ρ) res
        (fun _ _ h => ⟨h.1.1,h.2⟩) result.2⟩

end LeanGen.VerifiedCCde.Effects
