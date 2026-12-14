/-!
# An operation-trace model for timing side channels

Lean cannot state how long compiled code runs. This module gives the next best thing that can be
stated and proved: a **trace** of the operations a computation performs, and the memory indices it
reads, in order. A function is *constant-trace* in a secret input when the trace is the same for
every value of that input (the public inputs held fixed).

**How the trace is produced.** The secret-handling functions are written once, generically over a
monad with a `Tick` operation, and call `Tick.tick` for each primitive operation they perform
(`Ev.op`) and each table read (`Ev.read`, with its index). Control flow is ordinary Lean control
flow: a branch on a secret that performs different operations on its two sides produces different
traces, and a loop whose length depends on a secret produces traces of different lengths.

* The code the binaries run is the `Id` instance, where `tick` does nothing: for example
  `X25519.ladderXZ k u := Id.run (ladderXZM k u)`, and `Id.run` of a computation whose ticks do
  nothing is the computation itself (`loop_id`).
* The theorems use `Rec`, which records every event (`trace`).

**What the model does not see** (stated wherever a theorem uses it): the cost of a primitive
operation itself. In particular `Nat` arithmetic is GMP-backed and its cost depends on operand
sizes, `UInt8`/`UInt64` operations are assumed to take the same time for all values, and
branches *inside* an operation that is recorded as one event are not visible. Which pieces of
code count as one primitive operation is a choice made in the code, documented at each use; Lean
does not check that every operation is ticked. A constant-trace theorem therefore says: the
sequence of these operations and indices does not depend on the secret. It is not a statement
about time.
-/

namespace LeanTLS.Leak

/-- One observable step: an operation (by name), or a read of `table` at `index`. -/
inductive Ev where
  | op (name : String)
  | read (table : String) (index : Nat)
  deriving DecidableEq, Repr

/-- A monad that can report events. -/
class Tick (m : Type → Type) where
  tick : Ev → m Unit

/-- What the binaries run: events are dropped. -/
instance : Tick Id := ⟨fun _ => pure ()⟩

/-- A computation together with the events it reported, in order. -/
structure Rec (α : Type) where
  val : α
  evs : List Ev

instance : Monad Rec where
  pure a := ⟨a, []⟩
  bind x f := ⟨(f x.val).val, x.evs ++ (f x.val).evs⟩

/-- What the theorems run: every event is recorded. -/
instance : Tick Rec := ⟨fun e => ⟨(), [e]⟩⟩

/-- The trace of a computation. -/
def trace {α : Type} (x : Rec α) : List Ev := x.evs

@[simp] theorem Rec.pure_val {α : Type} (a : α) : (pure a : Rec α).val = a := rfl
@[simp] theorem Rec.pure_evs {α : Type} (a : α) : (pure a : Rec α).evs = [] := rfl
@[simp] theorem Rec.bind_val {α β : Type} (x : Rec α) (f : α → Rec β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem Rec.bind_evs {α β : Type} (x : Rec α) (f : α → Rec β) :
    (x >>= f).evs = x.evs ++ (f x.val).evs := rfl
@[simp] theorem Rec.tick_evs (e : Ev) : (Tick.tick e : Rec Unit).evs = [e] := rfl

/-- Report a fixed list of events. -/
def emitAll {m : Type → Type} [Monad m] [Tick m] : List Ev → m Unit
  | [] => pure ()
  | e :: es => do Tick.tick e; emitAll es

@[simp] theorem emitAll_id (es : List Ev) : (emitAll es : Id Unit) = pure () := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [emitAll, ih]; rfl

@[simp] theorem emitAll_evs (es : List Ev) : (emitAll es : Rec Unit).evs = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [emitAll, ih]

/-- A loop over `l` whose body is the pure step `f`, reporting the events `es` per iteration.
The step is straight-line code: it is one fixed sequence of the operations named in `es`. -/
def loop {m : Type → Type} [Monad m] [Tick m] {α β : Type} (es : List Ev) (l : List α)
    (f : β → α → β) (init : β) : m β :=
  l.foldlM (fun acc a => do emitAll es; pure (f acc a)) init

/-- In `Id` (the binaries) a loop is the plain fold. -/
@[simp] theorem loop_id {α β : Type} (es : List Ev) (l : List α) (f : β → α → β) (init : β) :
    Id.run (loop es l f init) = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loop, List.foldlM_cons, List.foldl_cons, emitAll_id] at ih ⊢
    exact ih (f init a)

/-- In `Id`, a loop is `pure` of the fold (the form to rewrite with inside a `do` block). -/
theorem loop_eq_pure {α β : Type} (es : List Ev) (l : List α) (f : β → α → β) (init : β) :
    (loop es l f init : Id β) = pure (l.foldl f init) :=
  loop_id es l f init

/-- Recorded, a loop computes the fold and reports `es` once per element. -/
@[simp] theorem loop_val {α β : Type} (es : List Ev) (l : List α) (f : β → α → β) (init : β) :
    (loop es l f init : Rec β).val = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loop, List.foldlM_cons, List.foldl_cons] at ih ⊢
    simp [ih]

@[simp] theorem loop_evs {α β : Type} (es : List Ev) (l : List α) (f : β → α → β) (init : β) :
    (loop es l f init : Rec β).evs = (List.replicate l.length es).flatten := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loop, List.foldlM_cons] at ih ⊢
    simp [ih, List.replicate_succ]

/-- A loop whose body is the pure step `f`, reporting the events `E a` for element `a`; for
loops where the operations performed depend on the (public) position only. -/
def loopE {m : Type → Type} [Monad m] [Tick m] {α β : Type} (E : α → List Ev) (l : List α)
    (f : β → α → β) (init : β) : m β :=
  l.foldlM (fun acc a => do emitAll (E a); pure (f acc a)) init

@[simp] theorem loopE_id {α β : Type} (E : α → List Ev) (l : List α) (f : β → α → β) (init : β) :
    Id.run (loopE E l f init) = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loopE, List.foldlM_cons, List.foldl_cons, emitAll_id] at ih ⊢
    exact ih (f init a)

@[simp] theorem loopE_val {α β : Type} (E : α → List Ev) (l : List α) (f : β → α → β) (init : β) :
    (loopE E l f init : Rec β).val = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loopE, List.foldlM_cons, List.foldl_cons] at ih ⊢
    simp [ih]

@[simp] theorem loopE_evs {α β : Type} (E : α → List Ev) (l : List α) (f : β → α → β) (init : β) :
    (loopE E l f init : Rec β).evs = (l.map E).flatten := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [loopE, List.foldlM_cons] at ih ⊢
    simp [ih]

/-- Branch-free select on naturals: `x` if `b`, else `y`, computed arithmetically. -/
@[inline] def selN (b : Bool) (x y : Nat) : Nat := x * b.toNat + y * (1 - b.toNat)

theorem selN_eq (b : Bool) (x y : Nat) : selN b x y = if b then x else y := by
  cases b <;> simp [selN]

end LeanTLS.Leak
