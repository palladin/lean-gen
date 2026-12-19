import LeanGen.VerifiedCCde.Preservation.Active

/-! Separate linking and host assumptions from the shape of the C
locals. The host interfaces may be used after arbitrary private writes
and across calls. No assumption is needed for an absent import. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

/-- Changes visible to a host contract during a function body. The
relation mentions raw operations on memory and the log, independently
of C statements and source evaluation. -/
inductive Future (w : World) (base : Nat) (root : Store) : Store → Prop where
  | start : Future w base root root
  | resume {f g : Store} (h : Future w base root f) (frame : Restores w f g) : Future w base root g
  | allocate {f : Store} (h : Future w base root f) (v : LocalVar) (n al : Nat) :
      Future w base root (f.allocate v n al)
  | release {f : Store} (h : Future w base root f) (ids : List Nat)
      (privateIds : ∀ b ∈ ids, base ≤ b) : Future w base root (f.release ids)
  | write {f : Store} (h : Future w base root f) {b : Nat} (privateId : base ≤ b)
      (off : Nat) (bytes : List AByte) :
      Future w base root { f with mem := writeBytes f.mem b off bytes }
  | numeric {f : Store} (h : Future w base root f) {b : Nat} {blk : VerifiedCC.C.Block}
      (bound : f.mem.blocks b = some blk) (kind : blk.kind = .object true)
      (off : Nat) (bytes : List AByte) (plain : NumericBytes bytes) :
      Future w base root { f with mem := writeBytes f.mem b off bytes }
  | respond {f : Store} (h : Future w base root f) {name : String} {home : Nat}
      {xs : List UInt64} (service : serviceName name) (imported : Available w f name xs home)
      (r : UInt64) : Future w base root (f.responded w name home xs r)

structure Runtime (w : World) (base : Nat) (root : Store) (u : Context) : Prop where
  abort : Uses u "abort" → ∀ f, Activation base f → Future w base root f → AbortAvailable w f
  service : ∀ name, serviceName name → Uses u name → ∀ f, Activation base f →
    Future w base root f → ∀ x y z, ∃ home, Available w f name [x,y,z] home

structure Working (w : World) (base : Nat) (root f : Store) : Prop where
  act : Activation base f
  future : Future w base root f

variable {w : World} {base b : Nat} {root f g : Store} {u : Context} {v : LocalVar}
    {bs : List AByte} {ids : List Nat} {name : String} {home : Nat} {xs : List UInt64}

theorem Future.body (h : Future w base root f) : f.act.body = root.act.body := by
  induction h <;> first | rfl | assumption | rw [‹Restores _ _ _›.act]; assumption

theorem Future.unit (h : Future w base root f) : f.act.unit = root.act.unit := by
  induction h <;> first | rfl | assumption | rw [‹Restores _ _ _›.act]; assumption

theorem Runtime.empty (none : u.imports = #[]) : Runtime w base root u := by
  constructor
  · rintro ⟨_,mem,_⟩
    simp [none] at mem
  · rintro _ _ ⟨_,mem,_⟩
    simp [none] at mem

theorem Working.start (h : Activation base root) : Working w base root root := ⟨h,.start⟩

theorem Working.reserve (h : Working w base root f) (lp : LP64 w) (ok : PlainLocal v) :
    Working w base root (f.reserveValue v) :=
  ⟨h.act.reserveValue lp ok, h.future.allocate ..⟩

theorem Working.replace (h : Working w base root f) (lo : base ≤ b) (xs : List AByte) :
    Working w base root (f.replace b xs) :=
  ⟨h.act.replace _ _, h.future.write lo 0 xs⟩

theorem Working.release {names : List String} (h : Working w base root f)
    (occ : Occupied w base f names ids) (uniq : names.Nodup) :
    Working w base root (f.release ids) := by
  refine ⟨h.act.release (occ.live h.act uniq), h.future.release ids ?_⟩
  intro b mem
  obtain ⟨_,_,a⟩ := occ.inverse mem
  exact a.1

theorem Working.respond (h : Working w base root f) (valid : serviceName name)
    (available : Available w f name xs home) (r : UInt64) :
    Working w base root (f.responded w name home xs r) :=
  ⟨h.act.respond,h.future.respond valid available r⟩

theorem Working.declared (h : Working w base root f) (decl : root.act.localVar v.name = some v) :
    f.act.localVar v.name = some v := by
  unfold Act.localVar
  rw [h.future.body]
  exact decl

theorem Store.snapshot_as_replace {r : UInt64} :
    f.snapshotResult w name home xs b r = (f.responded w name home xs r).replace b
      ((bytesOfInt 8 r.toNat).map AByte.int) := by
  unfold snapshotResult
  exact congrArg (fun m => { (f.responded w name home xs r) with mem := m }) Store.write_mem

theorem Future.fn (h : Future w base root f) : f.act.fn = root.act.fn := by
  induction h <;> first | rfl | assumption | rw [‹Restores _ _ _›.act]; assumption

theorem Future.changes (h : Future w base root f) (lo : base ≤ root.mem.next) :
    Changes w base root.mem f.mem := by
  induction h with
  | start => exact .refl _
  | resume _ frame ih => exact ih.trans (frame.changes.lower (Nat.le_trans lo ih.next))
  | allocate _ _ _ _ ih => exact ih.trans (.allocate ..)
  | release _ _ privateIds ih => exact ih.trans (.release _ _ privateIds)
  | write _ privateId _ _ ih => exact ih.trans (.write _ privateId _ _)
  | numeric _ bound kind _ _ plain ih => exact ih.trans (.numeric _ bound kind _ _ plain)
  | respond _ _ imp _ ih =>
    obtain ⟨_, link⟩ := imp.linked
    exact ih.trans (.respond link)

end LeanGen.VerifiedCCde.Preservation
