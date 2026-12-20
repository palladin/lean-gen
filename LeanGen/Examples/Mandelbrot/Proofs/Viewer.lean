import LeanGen.Examples.Mandelbrot.Correctness
import LeanGen.Examples.Mandelbrot.Viewer.Frames
import LeanGen.Examples.Mandelbrot.Proofs.Canvas

/-! The viewer's IO actions in Lean's world-passing semantics. The foreign
renderer and SDL operations are abstract. Clock readings are unrestricted. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

abbrev Viewer := Spec.Session IO ByteArray

namespace Viewer

abbrev Cursor := Spec.Cursor ByteArray

abbrev World := ST.Internal.Void IO.RealWorld

def exec {α : Type} (action : IO α) (w : World) : EST.Out IO.Error IO.RealWorld α := action w

private theorem exec_bind {α β : Type} (x : IO α) (f : α → IO β) (w : World) :
    exec (x >>= f) w = match exec x w with
      | .ok a w' => exec (f a) w'
      | .error e w' => .error e w' := by
  change EST.bind x f w = _
  unfold EST.bind exec
  cases x w <;> rfl

private theorem exec_pure {α : Type} (a : α) (w : World) :
    exec (pure a) w = .ok a w := rfl

/-- A failed open skips the body and close. On either exit from the body,
close runs in the resulting world. A close error takes precedence. -/
theorem bracket_eq {α : Type} (create close : IO Unit) (body : Unit → IO α) (w : World) :
    exec (Window.bracket create close body) w =
      match exec create w with
      | .error e w' => .error e w'
      | .ok _ w' =>
        match exec (body ()) w' with
        | .ok a u => match exec close u with
          | .ok _ t => .ok a t
          | .error e t => .error e t
        | .error e u => match exec close u with
          | .ok _ t => .error e t
          | .error e' t => .error e' t := by
  rw [Window.bracket, exec_bind]
  cases exec create w with
  | error => rfl
  | ok _ w' =>
    change exec ((tryFinally' (body ()) fun _ => close) >>= fun p => pure p.1) w' = _
    rw [exec_bind]
    have finalizer : exec (tryFinally' (body ()) fun _ => close) w' =
        tryFinally' (m := EST IO.Error IO.RealWorld) (body ()) (fun _ => close) w' := rfl
    rw [finalizer]
    simp only [exec, MonadFinally.tryFinally']
    cases body () w' <;> rename_i u <;> simp only <;> cases close u <;> rfl

variable (v : Viewer)

theorem run_unfold (c : Cursor) (w : World) :
    exec (v.run c) w = match exec (v.advance c) w with
      | .ok (.inl d) w' => exec (v.run d) w'
      | .ok (.inr _) w' => .ok () w'
      | .error e w' => .error e w' := by
  rw [Spec.Session.run, repeatM.Internal.eq_of_monadTail, repeatM.body, exec_bind]
  cases exec (v.advance c) w with
  | error => rfl
  | ok r w' => cases r <;> rfl

theorem advance_quit (c : Cursor) (w w' : World) (quit : exec v.window.shouldQuit w = .ok true w') :
    exec (v.advance c) w = .ok (.inr ()) w' := by
  simp [Spec.Session.advance, exec_bind, exec_pure, quit]

structure Position where
  cursor : Cursor
  world : World

/-- One successful iteration of the function passed to `repeatM`. -/
def Next (a b : Position) : Prop :=
  exec (v.advance a.cursor) a.world = .ok (.inl b.cursor) b.world

variable {v} {a b : Position}

private theorem bind_ok {α β : Type} {x : IO α} {f : α → IO β} {w w' : World} {y : β}
    (h : exec (x >>= f) w = .ok y w') :
    ∃ a u, exec x w = .ok a u ∧ exec (f a) u = .ok y w' := by
  rw [exec_bind] at h
  cases hx : exec x w <;> simp [hx] at h
  exact ⟨_, _, rfl, h⟩

/-- The exact sequence of actions, with all intermediate worlds and the
animation timestamp. The buffer passed to present is the next input. -/
theorem Next.actions (h : v.Next a b) :
    ∃ w₁ ms w₂ w₃ w₄,
      exec v.window.shouldQuit a.world = .ok false w₁ ∧
      exec v.clock.elapsedMs w₁ = .ok ms w₂ ∧
      exec (v.draw ms a.cursor.pixels) w₂ = .ok b.cursor.pixels w₃ ∧
      exec (v.window.present b.cursor.pixels) w₃ = .ok () w₄ ∧
      exec (v.tick a.cursor.fps) w₄ = .ok b.cursor.fps b.world := by
  unfold Next Spec.Session.advance at h
  obtain ⟨quit, w₁, poll, rest⟩ := bind_ok h
  cases quit with
  | true => simp [exec_pure] at rest
  | false =>
    obtain ⟨ms, w₂, clock, render⟩ := bind_ok rest
    obtain ⟨data, w₃, draw, display⟩ := bind_ok render
    obtain ⟨_, w₄, present, update⟩ := bind_ok display
    obtain ⟨fps, w', tick, result⟩ := bind_ok update
    simp only [exec_pure, EST.Out.ok.injEq, Sum.inl.injEq] at result
    rw [← result.1, ← result.2]
    exact ⟨w₁, ms, w₂, w₃, w₄, poll, clock, draw, present, tick⟩

/-- Primitive ownership obligations at the IO boundary. Polling, the clock and
the meter preserve permission to write. Drawing hands a completed buffer to
presentation, which must finish borrowing the buffer before returning. -/
structure BufferProtocol (v : Viewer) where
  writable : World → ByteArray → Prop
  filled : World → ByteArray → Prop
  poll : ∀ {w w' buf}, writable w buf →
    exec v.window.shouldQuit w = .ok false w' → writable w' buf
  clock : ∀ {w w' buf ms}, writable w buf →
    exec v.clock.elapsedMs w = .ok ms w' → writable w' buf
  draw : ∀ {w w' buf ms dst}, writable w buf →
    exec (v.draw ms buf) w = .ok dst w' → filled w' dst
  present : ∀ {w w' buf}, filled w buf →
    exec (v.window.present buf) w = .ok () w' → writable w' buf
  tick : ∀ {w w' buf fps next}, writable w buf →
    exec (v.tick fps) w = .ok next w' → writable w' buf

/-- The only numerical assumption about the FFI. The native wrapper implements
the successful Cde buffer operations on exact-size inputs. -/
def NativeCorrect : Prop :=
  ∀ (ms : UInt64) (xs : Array UInt32), xs.size = width * height →
    ∀ ys, Optimized.runKernel ms xs = .ok ((width * height).toUInt64, ys) →
      Frames.Writes ms (pack xs) (pack ys)

theorem render_correct (native : NativeCorrect) (ms : UInt64) {buf : ByteArray}
    (valid : Valid buf) : Frames.render ms buf = pure (image ms) := by
  obtain ⟨xs, size, rfl⟩ := valid
  apply Frames.render_eq (by simp [pack, ByteArray.size, size])
  exact native ms xs size _ (drawFrame_exact ms xs size)

/-- Keep the same polling, animation clock, presentation and FPS actions.
Use the stateful canvas of the high-level demo. -/
def spec (v : Viewer) : Viewer := { v with draw := Spec.paint Frames.canvas }

/-- A prefix counts completed frames. Quitting or throwing is a separate exit. -/
inductive Prefix (v : Viewer) (start : Position) : Nat → Position → Prop
  | zero : Prefix v start 0 start
  | succ {n : Nat} {p q : Position} :
    Prefix v start n p → v.Next p q → Prefix v start (n + 1) q

variable {n : Nat}

/-- The buffer returned by the last presentation can be reused at any loop
boundary if the primitive operations respect their ownership contracts. -/
theorem Prefix.reusable (p : v.Prefix a n b) (rules : v.BufferProtocol)
    (initial : rules.writable a.world a.cursor.pixels) :
    rules.writable b.world b.cursor.pixels := by
  induction p with
  | zero => exact initial
  | succ _ step ih =>
    obtain ⟨_, _, _, _, _, poll, clock, render, showFrame, meter⟩ := step.actions
    have ready := rules.clock (rules.poll ih poll) clock
    exact rules.tick (rules.present (rules.draw ready render) showFrame) meter

theorem Prefix.run_eq (p : v.Prefix a n b) :
    exec (v.run a.cursor) a.world = exec (v.run b.cursor) b.world := by
  induction p with
  | zero => rfl
  | succ _ step ih =>
    unfold Next at step
    rw [ih, run_unfold, step]

theorem Prefix.quit (p : v.Prefix a n b) {w : World}
    (quit : exec v.window.shouldQuit b.world = .ok true w) :
    exec (v.run a.cursor) a.world = .ok () w := by
  rw [p.run_eq, run_unfold, advance_quit _ _ _ _ quit]

theorem Prefix.error (p : v.Prefix a n b) {w : World} {e : IO.Error}
    (failed : exec (v.advance b.cursor) b.world = .error e w) :
    exec (v.run a.cursor) a.world = .error e w := by
  rw [p.run_eq, run_unfold, failed]

/-- A completed frame in the high-level viewer. The presentation and the next
iteration receive the same image, sampled between polling and FPS accounting. -/
def Presented (v : Viewer) (a b : Position) : Prop :=
  ∃ w₁ ms w₂ w₃,
    exec v.window.shouldQuit a.world = .ok false w₁ ∧
    exec v.clock.elapsedMs w₁ = .ok ms w₂ ∧
    b.cursor.pixels = image ms ∧
    exec (v.window.present (image ms)) w₂ = .ok () w₃ ∧
    exec (v.tick a.cursor.fps) w₃ = .ok b.cursor.fps b.world

/-- An infinite execution with the same window, clock and presentations in both sessions. -/
def Infinite (v : Viewer) (a : Position) : Prop :=
  ∃ path : Nat → Position, path 0 = a ∧ ∀ i,
    v.Next (path i) (path (i + 1)) ∧ v.spec.Next (path i) (path (i + 1)) ∧
    Valid (path i).cursor.pixels ∧ v.Presented (path i) (path (i + 1))

section
variable (native : NativeCorrect) (renderer : v.draw = Frames.render)
include native renderer

/-- Equality of IO actions also handles a failure in any of the window operations. -/
theorem advance_correct {c : Cursor} (valid : Valid c.pixels) :
    v.advance c = v.spec.advance c := by
  simp only [Spec.Session.advance, spec, renderer, render_correct native _ valid, paint_correct _ valid,
    Spec.Session.clock, Spec.Session.tick]

theorem Next.frame (h : v.Next a b) (initial : Valid a.cursor.pixels) : v.Presented a b := by
  obtain ⟨w₁, ms, w₂, u, w₃, poll, clock, draw, present, tick⟩ := h.actions
  rw [renderer, render_correct native ms initial, exec_pure] at draw
  obtain ⟨pixels, rfl⟩ := EST.Out.ok.inj draw
  exact ⟨w₁, ms, w₂, w₃, poll, clock, pixels.symm, pixels.symm ▸ present, tick⟩

/-- Every finite prefix of the viewer, with the same IO worlds and buffers,
is also a prefix of the specification. Even the next (possibly failing) action agrees. -/
theorem Prefix.correct (p : v.Prefix a n b) (initial : Valid a.cursor.pixels) :
    v.spec.Prefix a n b ∧ Valid b.cursor.pixels ∧ v.advance b.cursor = v.spec.advance b.cursor := by
  induction p with
  | zero => exact ⟨.zero, initial, advance_correct native renderer initial⟩
  | @succ n fromPos toPos _ step ih =>
    obtain ⟨prior, valid, same⟩ := ih
    obtain ⟨_, ms, _, _, _, _, pixels, _⟩ := step.frame native renderer valid
    have next : Valid toPos.cursor.pixels := pixels.symm ▸ valid_image ms
    exact ⟨.succ prior (by unfold Next; rw [← same]; exact step), next,
      advance_correct native renderer next⟩

/-- The two loop bodies admit the same finite executions in either direction. -/
theorem prefix_iff (initial : Valid a.cursor.pixels) :
    v.Prefix a n b ↔ v.spec.Prefix a n b := by
  refine ⟨fun p => (p.correct native renderer initial).1, ?_⟩
  intro p
  induction p with
  | zero => exact .zero
  | succ _ step ih =>
    have same := (ih.correct native renderer initial).2.2
    exact .succ ih (by unfold Next; rw [same]; exact step)

/-- Including early quits and exceptions, any finite exit gives the same IO result. -/
theorem Prefix.finished (p : v.Prefix a n b) (initial : Valid a.cursor.pixels)
    (stop : ¬ ∃ d, v.Next b d) :
    exec (v.run a.cursor) a.world = exec (v.spec.run a.cursor) a.world := by
  obtain ⟨prior, _, same⟩ := p.correct native renderer initial
  rw [p.run_eq, prior.run_eq, run_unfold, run_unfold v.spec, ← same]
  cases result : exec (v.advance b.cursor) b.world with
  | error => rfl
  | ok r w => cases r with
    | inr => rfl
    | inl c => exact (stop ⟨⟨c, w⟩, result⟩).elim

/-- An infinite execution is an unbounded sequence of successful iterations.
Every frame in it is correct and available to the next iteration. -/
theorem infinite_correct (path : Nat → Position)
    (start : (path 0).cursor.pixels = Frames.empty)
    (live : ∀ i, v.Next (path i) (path (i + 1))) :
    ∀ i, v.spec.Next (path i) (path (i + 1)) ∧ Valid (path i).cursor.pixels ∧
      v.Presented (path i) (path (i + 1)) := by
  intro i
  have prior : v.Prefix (path 0) i (path i) := by
    induction i with
    | zero => exact .zero
    | succ i ih => exact .succ ih (live i)
  obtain ⟨_, valid, same⟩ := prior.correct native renderer (start.symm ▸ valid_empty)
  exact ⟨by unfold Next; rw [← same]; exact live i, valid, (live i).frame native renderer valid⟩

/-- Starting with the actual empty buffer, the viewer and the specification
either reach the same finite exit or share an infinite sequence of specified
presentations. This concerns the IO model, where each primitive supplies a reply. -/
theorem run_correct (start : a.cursor.pixels = Frames.empty) :
    (∃ n b, v.Prefix a n b ∧ v.spec.Prefix a n b ∧ (¬ ∃ d, v.Next b d) ∧
      exec (v.run a.cursor) a.world = exec (v.spec.run a.cursor) a.world) ∨
    v.Infinite a := by
  by_cases exits : ∃ n b, v.Prefix a n b ∧ ¬ ∃ d, v.Next b d
  · obtain ⟨n, b, steps, stop⟩ := exits
    have initial : Valid a.cursor.pixels := start.symm ▸ valid_empty
    exact .inl ⟨n, b, steps, (prefix_iff native renderer initial).mp steps, stop,
      steps.finished native renderer initial stop⟩
  · let Reachable := { b : Position // ∃ n, v.Prefix a n b }
    have progress (b : Reachable) : ∃ d : Reachable, v.Next b.val d.val := by
      obtain ⟨n, steps⟩ := b.property
      have more : ∃ d, v.Next b.val d :=
        Classical.byContradiction fun stuck => exits ⟨n, b.val, steps, stuck⟩
      obtain ⟨d, step⟩ := more
      exact ⟨⟨d, n + 1, .succ steps step⟩, step⟩
    let path : Nat → Reachable := Nat.rec ⟨a, 0, .zero⟩ (fun _ b => (progress b).choose)
    have live (i : Nat) : v.Next (path i).val (path (i + 1)).val := (progress (path i)).choose_spec
    have agrees := infinite_correct native renderer (fun i => (path i).val) start live
    exact .inr ⟨fun i => (path i).val, rfl, fun i => ⟨live i, agrees i⟩⟩

end

/-- Both sessions start after the same successful open and initial time sample,
then present the specified image at every step. -/
def Live (window : Window IO ByteArray) (nowMs : IO Nat) (w : World) : Prop :=
  ∃ w₀ start w₁,
    exec (window.create Spec.title width height) w = .ok () w₀ ∧
    exec nowMs w₀ = .ok start w₁ ∧
    Infinite ⟨window, nowMs, start, Frames.render⟩ ⟨⟨Frames.empty, { startMs := start }⟩, w₁⟩

/-- The complete native application agrees with the high-level demo, including
startup, quit, IO errors, cleanup and possibly unbounded animation. -/
theorem demo_correct (native : NativeCorrect) (window : Window IO ByteArray)
    (nowMs : IO Nat) (w : World) :
    exec (Spec.demoWith window nowMs Frames.render Frames.empty) w =
      exec (Spec.demo window nowMs Frames.canvas Frames.empty) w ∨ Live window nowMs w := by
  unfold Spec.demo Spec.demoWith
  rw [bracket_eq, bracket_eq]
  cases opened : exec (window.create Spec.title width height) w with
  | error => exact .inl rfl
  | ok _ w₀ =>
    simp only [exec_bind]
    cases sampled : exec nowMs w₀ with
    | error => exact .inl rfl
    | ok start w₁ =>
      let session : Viewer := ⟨window, nowMs, start, Frames.render⟩
      let pos : Position := ⟨⟨Frames.empty, { startMs := start }⟩, w₁⟩
      rcases run_correct (v := session) (a := pos) native rfl rfl with finite | live
      · obtain ⟨_, _, _, _, _, same⟩ := finite
        left
        simp only
        rw [same]
        rfl
      · exact .inr ⟨w₀, start, w₁, opened, sampled, live⟩

end Viewer
end LeanGen.Examples.Mandelbrot
