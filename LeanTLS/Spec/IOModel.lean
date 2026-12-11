import LeanTLS.Server
/-!
# A pure model of the connection engine, and properties of whole connections

The client (`clientConnect`), the server (`Server.serverAccept`) and the operations on an open
connection (`readOp`, `writeOp`, `closeOp`, `keyUpdateOp`) are `Prog` programs (`Client.lean`).
The binaries run them with `Prog.interp` over sockets. Here they run over a pure `World`:

* `input` — what each receive returns, in order (`some bytes`, or `none` for a receive that timed
  out); when the list is used up, the stream has ended;
* `out` — everything sent, one entry per send, in order;
* `tape`, `pos` — the random tape and how much of it is used; `draws` logs every draw;
* `clock`, `ticks` — the clock readings, in order (any sequence: the clock is an input too);
* `recvs` — the wait of every receive; `st` — the connection state.

`run_eq_interp` shows the model is `Prog.interp` with pure effects, the same interpreter the
binaries use. Every theorem below holds for every input stream and every random tape.

Trusted, not modelled: that the socket delivers and accepts bytes in order (the shells' `recv`
and `send`), that an `IO.Ref` holds the state, and that `IO.getRandomBytes` returns uniformly
random bytes (the model's tape).
-/
namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng

/-- The bytes `tape[p], …, tape[p+n-1]`. -/
def seg (tape : Nat → UInt8) (p n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => tape (p + i)⟩

@[simp] theorem seg_size (t : Nat → UInt8) (p n : Nat) : (seg t p n).size = n := by
  simp [seg, ByteArray.size]

structure World where
  /-- what each receive returns, in order (`none`: a receive that timed out); then end of stream -/
  input : List (Option ByteArray)
  /-- everything sent, in order -/
  out : List ByteArray := []
  /-- the random tape -/
  tape : Nat → UInt8
  /-- the first unused position of the tape -/
  pos : Nat := 0
  /-- every random draw so far: `(start, length)` -/
  draws : List (Nat × Nat) := []
  /-- the clock: the `i`-th reading gives `clock i` (milliseconds) -/
  clock : Nat → Int := fun _ => 0
  /-- how many clock readings so far -/
  ticks : Nat := 0
  /-- the wait (ms) of every receive so far -/
  recvs : List Nat := []
  /-- the connection state -/
  st : St := {}

/-- One receive from the input stream. -/
def recvOf : List (Option ByteArray) → Option (Option ByteArray) × List (Option ByteArray)
  | [] => (some none, [])
  | none :: r => (none, r)
  | some b :: r => (some (some b), r)

/-- Run a program in the world: its result (or failure message) and the world afterwards. -/
def run : Prog α → World → Except String α × World
  | .pure a, w => (.ok a, w)
  | .send b k, w => run k { w with out := w.out ++ [b] }
  | .trySend b k, w => run k { w with out := w.out ++ [b] }
  | .recv ms k, w =>
    run (k (recvOf w.input).1) { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] }
  | .random n k, w =>
    run (k (seg w.tape w.pos n)) { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] }
  | .now k, w => run (k (w.clock w.ticks)) { w with ticks := w.ticks + 1 }
  | .get k, w => run (k w.st) w
  | .set s k, w => run k { w with st := s }
  | .fail m, w => (.error m, w)

/-- The model's effects, in a pure state-and-exception monad. -/
def modelEffects : Effects (ExceptT String (StateM World)) where
  send b := modify fun w => { w with out := w.out ++ [b] }
  trySend b := modify fun w => { w with out := w.out ++ [b] }
  recv ms := modifyGet fun w =>
    ((recvOf w.input).1, { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] })
  random n := modifyGet fun w =>
    (seg w.tape w.pos n, { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] })
  now := modifyGet fun w => (w.clock w.ticks, { w with ticks := w.ticks + 1 })
  get := do return (← getThe World).st
  set s := modify fun w => { w with st := s }
  fail msg := throw msg

/-- **The model is the binaries' interpreter.** `run` is `Prog.interp` (the function `connect`,
`accept` and every `Conn` operation call) with the pure effects `modelEffects`. -/
theorem run_eq_interp (p : Prog α) (w : World) :
    run p w = (((p.interp modelEffects).run).run w : Except String α × World) := by
  induction p generalizing w with
  | pure a => rfl
  | send b k ih => simp only [run, Prog.interp, ih]; rfl
  | trySend b k ih => simp only [run, Prog.interp, ih]; rfl
  | recv ms k ih => simp only [run, Prog.interp, ih]; rfl
  | random n k ih => simp only [run, Prog.interp, ih]; rfl
  | now k ih => simp only [run, Prog.interp, ih]; rfl
  | get k ih => simp only [run, Prog.interp, ih]; rfl
  | set s k ih => simp only [run, Prog.interp, ih]; rfl
  | fail m => rfl

/-! ## Running composed programs -/

theorem bind_def (x : Prog α) (f : α → Prog β) : x >>= f = x.bind f := rfl

@[simp] theorem run_pure (a : α) (w : World) : run (pure a : Prog α) w = (.ok a, w) := rfl

theorem run_bind (x : Prog α) (f : α → Prog β) (w : World) :
    run (x >>= f) w = match run x w with
      | (.ok a, w') => run (f a) w'
      | (.error e, w') => (.error e, w') := by
  rw [bind_def]
  induction x generalizing w with
  | pure a => rfl
  | send b k ih => exact ih _
  | trySend b k ih => exact ih _
  | recv ms k ih => exact ih _ _
  | random n k ih => exact ih _ _
  | now k ih => exact ih _ _
  | get k ih => exact ih _ _
  | set s k ih => exact ih _
  | fail m => rfl

@[simp] theorem run_emit (b : ByteArray) (w : World) :
    run (emit b) w = (.ok (), { w with out := w.out ++ [b] }) := rfl
@[simp] theorem run_emitTry (b : ByteArray) (w : World) :
    run (emitTry b) w = (.ok (), { w with out := w.out ++ [b] }) := rfl
@[simp] theorem run_getSt (w : World) : run getSt w = (.ok w.st, w) := rfl
@[simp] theorem run_setSt (s : St) (w : World) : run (setSt s) w = (.ok (), { w with st := s }) := rfl
@[simp] theorem run_modifySt (f : St → St) (w : World) :
    run (modifySt f) w = (.ok (), { w with st := f w.st }) := rfl
@[simp] theorem run_abort (m : String) (w : World) : run (abort m : Prog α) w = (.error m, w) := rfl
@[simp] theorem run_draw (n : Nat) (w : World) :
    run (draw n) w = (.ok (seg w.tape w.pos n),
      { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] }) := rfl
@[simp] theorem run_clock (w : World) :
    run clock w = (.ok (w.clock w.ticks), { w with ticks := w.ticks + 1 }) := rfl
@[simp] theorem run_recvBytes (ms : Nat) (w : World) :
    run (recvBytes ms) w =
      (.ok (recvOf w.input).1, { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] }) := rfl

/-! Running a program that starts with a primitive effect (all by definition). -/
@[simp] theorem run_pure_bind (a : α) (f : α → Prog β) (w : World) :
    run (pure a >>= f) w = run (f a) w := rfl
@[simp] theorem run_getSt_bind (f : St → Prog β) (w : World) : run (getSt >>= f) w = run (f w.st) w := rfl
@[simp] theorem run_setSt_bind (s : St) (f : Unit → Prog β) (w : World) :
    run (setSt s >>= f) w = run (f ()) { w with st := s } := rfl
@[simp] theorem run_modifySt_bind (g : St → St) (f : Unit → Prog β) (w : World) :
    run (modifySt g >>= f) w = run (f ()) { w with st := g w.st } := rfl
@[simp] theorem run_emit_bind (b : ByteArray) (f : Unit → Prog β) (w : World) :
    run (emit b >>= f) w = run (f ()) { w with out := w.out ++ [b] } := rfl
@[simp] theorem run_emitTry_bind (b : ByteArray) (f : Unit → Prog β) (w : World) :
    run (emitTry b >>= f) w = run (f ()) { w with out := w.out ++ [b] } := rfl
@[simp] theorem run_abort_bind (m : String) (f : α → Prog β) (w : World) :
    run (abort m >>= f) w = (.error m, w) := rfl
@[simp] theorem run_draw_bind (n : Nat) (f : ByteArray → Prog β) (w : World) :
    run (draw n >>= f) w = run (f (seg w.tape w.pos n))
      { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] } := rfl
@[simp] theorem run_clock_bind (f : Int → Prog β) (w : World) :
    run (clock >>= f) w = run (f (w.clock w.ticks)) { w with ticks := w.ticks + 1 } := rfl
@[simp] theorem run_recvBytes_bind (ms : Nat) (f : Option (Option ByteArray) → Prog β) (w : World) :
    run (recvBytes ms >>= f) w = run (f (recvOf w.input).1)
      { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] } := rfl

/-! ## Facts that hold for every program (T28, T34) -/

/-- Draws `ds` are consecutive segments of the tape from position `p` to position `q`. -/
def Consec : Nat → List (Nat × Nat) → Nat → Prop
  | p, [], q => p = q
  | p, (a, n) :: ds, q => a = p ∧ Consec (p + n) ds q

theorem Consec_append : ∀ (p : Nat) (ds : List (Nat × Nat)) (q : Nat) (es : List (Nat × Nat)) (r : Nat),
    Consec p ds q → Consec q es r → Consec p (ds ++ es) r
  | p, [], q, es, r, h1, h2 => by simp only [Consec] at h1; subst h1; simpa using h2
  | p, (a, n) :: ds, q, es, r, h1, h2 => by
    simp only [Consec] at h1
    exact ⟨h1.1, Consec_append _ ds q es r h1.2 h2⟩

/-- **Append-only output, one-way input, an unread tape, consecutive draws.** For every program
and world: what was sent stays sent (the run only appends to `out`); the tape is never changed;
every random draw is the next unused segment of the tape (the draws of the run are consecutive
segments from the old position to the new one), so no tape byte is ever drawn twice. -/
theorem run_frame (p : Prog α) (w : World) :
    (∃ l, (run p w).2.out = w.out ++ l) ∧ (run p w).2.tape = w.tape ∧
    ∃ ds, (run p w).2.draws = w.draws ++ ds ∧ Consec w.pos ds (run p w).2.pos := by
  induction p generalizing w with
  | pure a => exact ⟨⟨[], by simp [run]⟩, rfl, [], by simp [run], rfl⟩
  | fail m => exact ⟨⟨[], by simp [run]⟩, rfl, [], by simp [run], rfl⟩
  | send b k ih =>
    obtain ⟨⟨l, hl⟩, ht, ds, hd, hc⟩ := ih { w with out := w.out ++ [b] }
    exact ⟨⟨b :: l, by simp [run, hl]⟩, ht, ds, hd, hc⟩
  | trySend b k ih =>
    obtain ⟨⟨l, hl⟩, ht, ds, hd, hc⟩ := ih { w with out := w.out ++ [b] }
    exact ⟨⟨b :: l, by simp [run, hl]⟩, ht, ds, hd, hc⟩
  | recv ms k ih => exact ih _ _
  | now k ih => exact ih _ _
  | get k ih => exact ih _ _
  | set s k ih => exact ih _
  | random n k ih =>
    obtain ⟨⟨l, hl⟩, ht, ds, hd, hc⟩ := ih (seg w.tape w.pos n)
      { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] }
    refine ⟨⟨l, hl⟩, ht, (w.pos, n) :: ds, by simp [run, hd], ?_⟩
    exact ⟨rfl, hc⟩

/-- **The tape before the current position is never read.** Two worlds that differ only in the
tape, where the tapes agree from the current position on, run every program to the same result
and the same world (apart from the tape). So a value drawn earlier (a private key, say) cannot
influence anything later except through what the program computed from it. -/
theorem run_tape_local (p : Prog α) (w : World) (t : Nat → UInt8)
    (ht : ∀ i, w.pos ≤ i → t i = w.tape i) :
    (run p { w with tape := t }).1 = (run p w).1 ∧
    (run p { w with tape := t }).2 = { (run p w).2 with tape := t } := by
  induction p generalizing w with
  | pure a => exact ⟨rfl, rfl⟩
  | fail m => exact ⟨rfl, rfl⟩
  | send b k ih => exact ih { w with out := w.out ++ [b] } ht
  | trySend b k ih => exact ih { w with out := w.out ++ [b] } ht
  | recv ms k ih => exact ih _ { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] } ht
  | now k ih => exact ih _ { w with ticks := w.ticks + 1 } ht
  | get k ih => exact ih _ w ht
  | set s k ih => exact ih { w with st := s } ht
  | random n k ih =>
    have hs : seg t w.pos n = seg w.tape w.pos n := by
      simp only [seg]; congr 1; apply Array.ext_iff.mpr; simp
      intro i hi; exact ht _ (by omega)
    have := ih (seg w.tape w.pos n) { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] }
      (fun i hi => ht i (by simp at hi; omega))
    simp only [run]
    rw [hs]
    exact this

/-! ## What one side sends under its keys (T31)

The spec is written from RFC 8446 §5.2–§5.3 and §7.2–§7.3, not from `Dir`: under traffic secret
`sec` the keys are `trafficKeys sec`, the first record has sequence number 0 and each next record
the next number. -/

/-- Concatenation of the sends. -/
def flat : List ByteArray → ByteArray
  | [] => .empty
  | b :: l => b ++ flat l

theorem flat_append (l1 l2 : List ByteArray) : flat (l1 ++ l2) = flat l1 ++ flat l2 := by
  induction l1 with
  | nil => simp [flat]
  | cons b l ih => simp [flat, ih, ByteArray.append_assoc]

theorem flat_snoc (l : List ByteArray) (b : ByteArray) : flat (l ++ [b]) = flat l ++ b := by
  rw [flat_append]; simp [flat]

/-- Records protecting messages `ms` under traffic secret `sec`, sequence numbers `s, s+1, …`. -/
def sealedRun (sec : ByteArray) (s : Nat) : List (UInt8 × ByteArray) → ByteArray
  | [] => .empty
  | (ty, c) :: ms => sealRecord (trafficKeys sec).key (trafficKeys sec).iv s ty c ++ sealedRun sec (s + 1) ms

theorem sealedRun_append (sec : ByteArray) : ∀ (s : Nat) (ms1 ms2 : List (UInt8 × ByteArray)),
    sealedRun sec s (ms1 ++ ms2) = sealedRun sec s ms1 ++ sealedRun sec (s + ms1.length) ms2
  | s, [], ms2 => by simp [sealedRun]
  | s, (ty, c) :: ms1, ms2 => by
    simp only [List.cons_append, sealedRun, sealedRun_append sec (s + 1) ms1 ms2, ByteArray.append_assoc,
      List.length_cons]
    congr 3; omega

/-- Everything sent under a sequence of traffic secrets: each secret's records from sequence
number 0. -/
def epochBytes : List (ByteArray × List (UInt8 × ByteArray)) → ByteArray
  | [] => .empty
  | (sec, ms) :: es => sealedRun sec 0 ms ++ epochBytes es

theorem epochBytes_append (es1 es2 : List (ByteArray × List (UInt8 × ByteArray))) :
    epochBytes (es1 ++ es2) = epochBytes es1 ++ epochBytes es2 := by
  induction es1 with
  | nil => simp [epochBytes]
  | cons e es ih => obtain ⟨sec, ms⟩ := e; simp [epochBytes, ih, ByteArray.append_assoc]

/-- The direction for traffic secret `sec` after `n` records. -/
def dirAt (sec : ByteArray) (n : Nat) : Dir := { keys := trafficKeys sec, secret := sec, seq := n }

theorem dirAt_zero (sec : ByteArray) : dirAt sec 0 = Dir.ofSecret sec := rfl

/-- A message a side may protect: at most 2^14 bytes of content (§5.1) of type alert,
handshake or application data. -/
def MsgOK (m : UInt8 × ByteArray) : Prop := m.2.size ≤ maxPlaintextLen ∧ (m.1 = 21 ∨ m.1 = 22 ∨ m.1 = 23)

/-- **The sending invariant**, for a side whose keys are installed and whose plaintext output was
`pre`: everything sent after `pre` is records under a sequence of traffic secrets, each numbered
0, 1, 2, … with no gap and no repeat; the stored sending direction is the last secret's with the
next unused sequence number; every protected message is `MsgOK`. -/
def SealInv (pre : ByteArray) (w : World) : Prop :=
  ∃ (es : List (ByteArray × List (UInt8 × ByteArray))) (sec : ByteArray) (ms : List (UInt8 × ByteArray)),
    w.st.wr = some (dirAt sec ms.length) ∧ flat w.out = pre ++ epochBytes (es ++ [(sec, ms)]) ∧
    ∀ e ∈ es ++ [(sec, ms)], ∀ m ∈ e.2, MsgOK m

theorem seal_dirAt (sec : ByteArray) (n : Nat) (ty : UInt8) (c : ByteArray) (r : ByteArray) (d' : Dir)
    (h : (dirAt sec n).seal ty c = some (r, d')) :
    r = sealedRun sec n [(ty, c)] ∧ d' = dirAt sec (n + 1) := by
  unfold Dir.seal at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [sealedRun, dirAt]
  · cases h

theorem sealAll_go_dirAt (ty : UInt8) (data : ByteArray) (sec : ByteArray) : ∀ (fuel off n : Nat)
    (acc out : ByteArray) (d' : Dir), Dir.sealAll.go ty data fuel off (dirAt sec n) acc = some (out, d') →
    ∃ cs : List ByteArray, out = acc ++ sealedRun sec n (cs.map (ty, ·)) ∧ d' = dirAt sec (n + cs.length) ∧
      ∀ c ∈ cs, c.size ≤ maxPlaintextLen
  | 0, off, n, acc, out, d', h => by
    simp only [Dir.sealAll.go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [sealedRun], by simp, by simp⟩
  | fuel + 1, off, n, acc, out, d', h => by
    have hsz : (data.extract off (off + min 16384 (data.size - off))).size ≤ maxPlaintextLen := by
      rw [show maxPlaintextLen = 16384 from rfl]; simp only [ByteArray.size_extract]; omega
    simp only [Dir.sealAll.go] at h
    split at h
    · cases h
    · rename_i r d1 hs
      obtain ⟨hr, hd⟩ := seal_dirAt sec n ty _ r d1 hs
      subst hr hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[data.extract off (off + min 16384 (data.size - off))], by simp, by simp,
          by simpa using hsz⟩
      · obtain ⟨cs, h1, h2, h3⟩ := sealAll_go_dirAt ty data sec fuel _ (n + 1) _ out d' h
        refine ⟨data.extract off (off + min 16384 (data.size - off)) :: cs, ?_, ?_, ?_⟩
        · rw [h1]; simp only [List.map_cons, sealedRun, ByteArray.append_assoc, ByteArray.empty_append]
        · rw [h2]; simp only [List.length_cons]; congr 1; omega
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hsz
          · exact h3 c hc

/-- `Dir.sendStep` from `dirAt sec n` sends exactly the next records under `sec`. -/
theorem sendStep_dirAt (ty : UInt8) (data : ByteArray) (sec : ByteArray) (n : Nat) (out : ByteArray)
    (d' : Dir) (h : Dir.sendStep ty data (dirAt sec n) = (some out, d')) :
    ∃ cs : List ByteArray, out = sealedRun sec n (cs.map (ty, ·)) ∧ d' = dirAt sec (n + cs.length) ∧
      ∀ c ∈ cs, c.size ≤ maxPlaintextLen := by
  unfold Dir.sendStep at h
  split at h
  · rename_i o d0 hs
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨cs, h1, h2, h3⟩ := sealAll_go_dirAt ty data sec _ _ n _ _ _ hs
    exact ⟨cs, by simpa using h1, h2, h3⟩
  · simp at h

/-- Appending records under the current secret keeps the invariant. -/
theorem SealInv_extend (pre : ByteArray) (w : World) (es : List (ByteArray × List (UInt8 × ByteArray)))
    (sec : ByteArray) (ms : List (UInt8 × ByteArray))
    (hout : flat w.out = pre ++ epochBytes (es ++ [(sec, ms)])) (hok : ∀ e ∈ es ++ [(sec, ms)], ∀ m ∈ e.2, MsgOK m)
    (more : List (UInt8 × ByteArray)) (hm : ∀ m ∈ more, MsgOK m) (st' : St)
    (hst : st'.wr = some (dirAt sec (ms.length + more.length))) :
    SealInv pre { w with st := st', out := w.out ++ [sealedRun sec ms.length more] } := by
  refine ⟨es, sec, ms ++ more, by simpa using hst, ?_, ?_⟩
  · simp only [flat_snoc, hout, epochBytes_append, epochBytes, sealedRun_append, Nat.zero_add,
      ByteArray.append_assoc]
    simp
  · intro e he m hm'
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hok e (by simp [he]) m hm'
    · simp only [List.mem_append] at hm'
      rcases hm' with hm' | hm'
      · exact hok (sec, ms) (by simp) m hm'
      · exact hm m hm'

theorem alertBody_size (a : Nat) : (alertBody a).size = 2 := by simp [alertBody, ByteArray.size_append]

theorem markFailed_inv (pre : ByteArray) (alert : Option Nat) (w : World) (h : SealInv pre w) :
    (run (markFailed alert) w).1 = .ok () ∧ SealInv pre (run (markFailed alert) w).2 ∧
    (run (markFailed alert) w).2.st.failed = true := by
  obtain ⟨es, sec, ms, hwr, hout, hok⟩ := h
  simp only [markFailed, run_getSt_bind]
  split
  · rename_i a _
    simp only [hwr, alertRecord, Option.map]
    cases hs : (dirAt sec ms.length).seal 21 (alertBody a) with
    | some p =>
      obtain ⟨r, d'⟩ := p
      obtain ⟨rfl, rfl⟩ := seal_dirAt sec _ _ _ r d' hs
      simp only [run_setSt_bind, run_emitTry]
      refine ⟨by simp, ?_, by simp⟩
      have := SealInv_extend pre w es sec ms hout hok [(21, alertBody a)]
        (by intro m hm; simp at hm; subst hm; exact ⟨by simp [alertBody_size, maxPlaintextLen], by simp⟩)
        { w.st with failed := true, wr := some (dirAt sec (ms.length + 1)) } (by simp)
      simpa using this
    | none =>
      simp only [run_setSt]
      exact ⟨by simp, ⟨es, sec, ms, by simp [hwr], hout, hok⟩, by simp⟩
  · simp only [run_setSt]
    exact ⟨by simp, ⟨es, sec, ms, by simp [hwr], hout, hok⟩, by simp⟩

/-! ## Invariants preserved by programs -/

/-- `p` preserves `I`: from every world satisfying `I`, the world after running `p` does. -/
def Pres (I : World → Prop) (p : Prog α) : Prop := ∀ w, I w → I (run p w).2

theorem Pres.bind {I : World → Prop} {x : Prog α} {f : α → Prog β} (hx : Pres I x)
    (hf : ∀ a, Pres I (f a)) : Pres I (x >>= f) := by
  intro w hw
  rw [run_bind]
  have h := hx w hw
  rcases hrun : run x w with ⟨r, w'⟩
  rw [hrun] at h
  cases r with
  | error e => exact h
  | ok a => exact hf a w' h

theorem run_bind_ok {x : Prog α} {f : α → Prog β} {w w' : World} {a : α} (h : run x w = (.ok a, w')) :
    run (x >>= f) w = run (f a) w' := by
  rw [run_bind, h]

theorem run_bind_error {x : Prog α} {f : α → Prog β} {w w' : World} {e : String}
    (h : run x w = (.error e, w')) : run (x >>= f) w = (.error e, w') := by
  rw [run_bind, h]

theorem Pres.pure {I : World → Prop} (a : α) : Pres I (pure a : Prog α) := fun _ h => h
theorem Pres.abort {I : World → Prop} (m : String) : Pres I (abort m : Prog α) := fun _ h => h

/-- An invariant about sends and the sending direction only. -/
def SendOnly (I : World → Prop) : Prop :=
  ∀ w w', w'.out = w.out → w'.st.wr = w.st.wr → I w → I w'

theorem SealInv_sendOnly (pre : ByteArray) : SendOnly (SealInv pre) := by
  intro w w' ho hw ⟨es, sec, ms, h1, h2, h3⟩
  exact ⟨es, sec, ms, hw ▸ h1, ho ▸ h2, h3⟩

theorem markFailed_ok (a : Option Nat) (w : World) : (run (markFailed a) w).1 = .ok () := by
  simp only [markFailed, run_getSt_bind]
  split
  · split
    · simp
    · simp
  · simp

theorem failConn_run (a : Option Nat) (m : String) (w : World) :
    run (failConn a m : Prog α) w = (.error m, (run (markFailed a) w).2) := by
  simp only [failConn, run_bind]
  have := markFailed_ok a w
  revert this
  cases run (markFailed a) w with
  | mk r w' => cases r <;> simp

theorem markFailed_pres (pre : ByteArray) (a : Option Nat) : Pres (SealInv pre) (markFailed a) :=
  fun w h => (markFailed_inv pre a w h).2.1

theorem failConn_pres (pre : ByteArray) (a : Option Nat) (m : String) :
    Pres (SealInv pre) (failConn a m : Prog α) := by
  intro w h; rw [failConn_run]; exact markFailed_pres pre a w h

/-- Sending under the current direction keeps the invariant (for alert, handshake and application
data records). -/
theorem sendSealed_pres (pre : ByteArray) (ty : UInt8) (data : ByteArray) (hty : ty = 21 ∨ ty = 22 ∨ ty = 23) :
    Pres (SealInv pre) (sendSealed ty data) := by
  intro w h
  obtain ⟨es, sec, ms, hwr, hout, hok⟩ := h
  simp only [sendSealed, run_getSt_bind]
  split
  · exact ⟨es, sec, ms, hwr, hout, hok⟩
  · simp only [hwr]
    cases hs : Dir.sendStep ty data (dirAt sec ms.length) with
    | mk o d' =>
      cases o with
      | none => exact failConn_pres pre none _ w ⟨es, sec, ms, hwr, hout, hok⟩
      | some out =>
        obtain ⟨cs, h1, h2, h3⟩ := sendStep_dirAt ty data sec ms.length out d' hs
        subst h1 h2
        simp only [run_setSt_bind, run_emit]
        have := SealInv_extend pre w es sec ms hout hok (cs.map (ty, ·))
          (by intro m hm; simp only [List.mem_map] at hm; obtain ⟨c, hc, rfl⟩ := hm; exact ⟨h3 c hc, hty⟩)
          { w.st with wr := some (dirAt sec (ms.length + cs.length)) } (by simp)
        simpa using this

/-- After a KeyUpdate the sending direction is the next generation's, from sequence number 0. -/
theorem SealInv_next (pre : ByteArray) (w : World) (h : SealInv pre w) :
    SealInv pre { w with st := { w.st with wr := w.st.wr.map Dir.next } } := by
  obtain ⟨es, sec, ms, hwr, hout, hok⟩ := h
  refine ⟨es ++ [(sec, ms)], nextTrafficSecret sec, [], ?_, ?_, ?_⟩
  · simp [hwr, Dir.next, dirAt, Dir.ofSecret]
  · simp [hout, epochBytes_append, epochBytes, sealedRun]
  · intro e he m hm
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hok e (by simpa using he) m hm
    · simp at hm

theorem writeOp_pres (pre : ByteArray) (data : ByteArray) : Pres (SealInv pre) (writeOp data) := by
  unfold writeOp; split
  · exact Pres.pure ()
  · exact sendSealed_pres pre 23 data (by simp)

theorem keyUpdateOp_pres (pre : ByteArray) (req : Bool) : Pres (SealInv pre) (keyUpdateOp req) := by
  unfold keyUpdateOp
  refine Pres.bind (sendSealed_pres pre 22 _ (by simp)) (fun _ w h => ?_)
  exact SealInv_next pre w h

theorem closeOp_pres (pre : ByteArray) : Pres (SealInv pre) closeOp := by
  intro w h
  obtain ⟨es, sec, ms, hwr, hout, hok⟩ := h
  simp only [closeOp, run_getSt_bind]
  split
  · exact ⟨es, sec, ms, hwr, hout, hok⟩
  · simp only [hwr]
    cases hs : Dir.sendStep 21 (alertBody 0) (dirAt sec ms.length) with
    | mk o d' =>
      cases o with
      | none => exact ⟨es, sec, ms, by simp [hwr], hout, hok⟩
      | some out =>
        obtain ⟨cs, h1, h2, h3⟩ := sendStep_dirAt 21 _ sec ms.length out d' hs
        subst h1 h2
        simp only [run_setSt_bind, run_emitTry]
        have := SealInv_extend pre w es sec ms hout hok (cs.map (21, ·))
          (by intro m hm; simp only [List.mem_map] at hm; obtain ⟨c, hc, rfl⟩ := hm; exact ⟨h3 c hc, by simp⟩)
          { w.st with wr := some (dirAt sec (ms.length + cs.length)) } (by simp)
        simpa using this

/-! ### Reading records changes only the receive buffer -/

theorem recvBefore_frame (ms : Nat) (dl : Option Int) (w : World) :
    ∃ r w1, run (recvBefore ms dl) w = (.ok r, w1) ∧ w1.out = w.out ∧ w1.st = w.st := by
  cases dl with
  | none => exact ⟨_, _, rfl, rfl, rfl⟩
  | some d =>
    simp only [recvBefore, run_clock_bind]
    split
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩

theorem readRecord_frame (ms : Nat) (dl : Option Int) : ∀ (n : Nat) (w : World),
    ∃ r w1, run (readRecord ms dl n) w = (.ok r, w1) ∧ w1.out = w.out ∧
      ∃ rb, w1.st = { w.st with rbuf := rb }
  | 0, w => ⟨_, _, rfl, rfl, w.st.rbuf, rfl⟩
  | n + 1, w => by
    simp only [readRecord, run_getSt_bind]
    split
    · exact ⟨_, _, rfl, rfl, w.st.rbuf, rfl⟩
    · exact ⟨_, _, rfl, rfl, _, rfl⟩
    · obtain ⟨r, w1, hr, ho, hs⟩ := recvBefore_frame ms dl w
      rw [run_bind_ok hr]
      split
      · exact ⟨_, _, rfl, ho, w.st.rbuf, by simp [hs]⟩
      · exact ⟨_, _, rfl, ho, w.st.rbuf, by simp [hs]⟩
      · split
        · exact ⟨_, _, rfl, ho, w.st.rbuf, by simp [hs]⟩
        · simp only [run_modifySt_bind]
          obtain ⟨r2, w2, h1, h2, rb, h3⟩ := readRecord_frame ms dl n
            { w1 with st := { w1.st with rbuf := w1.st.rbuf ++ _ } }
          exact ⟨r2, w2, h1, by rw [h2, ho], rb, by rw [h3]; simp [hs]⟩

theorem readRecord_pres (I : World → Prop) (hI : SendOnly I) (ms : Nat) (dl : Option Int) (n : Nat) :
    Pres I (readRecord ms dl n) := by
  intro w h
  obtain ⟨_, w1, hr, ho, rb, hs⟩ := readRecord_frame ms dl n w
  rw [hr]
  exact hI w _ ho (by rw [hs]) h

theorem handlePost_pres (pre : ByteArray) (t : Bool) : ∀ n, Pres (SealInv pre) (handlePost t n)
  | 0 => Pres.pure ()
  | n + 1 => by
    intro w h
    simp only [handlePost, run_getSt_bind]
    split
    · exact h
    · simp only [run_setSt_bind]
      have h1 : SealInv pre { w with st := { w.st with hsbuf := _ } } :=
        SealInv_sendOnly pre w _ rfl rfl h
      split
      · exact handlePost_pres pre t n _ h1
      · simp only [run_modifySt_bind]
        split
        · refine Pres.bind (sendSealed_pres pre 22 _ (by simp))
            (fun _ => Pres.bind (fun w h => by simp only [run_modifySt]; exact SealInv_next pre w h)
              (fun _ => handlePost_pres pre t n)) _ ?_
          exact SealInv_sendOnly pre w _ rfl rfl h
        · exact handlePost_pres pre t n _ (SealInv_sendOnly pre w _ rfl rfl h)
      · exact failConn_pres pre _ _ _ h1

theorem readLoop_pres (pre : ByteArray) (t : Bool) (ms : Nat) (dl : Option Int) :
    ∀ n, Pres (SealInv pre) (readLoop t ms dl n)
  | 0 => failConn_pres pre _ _
  | n + 1 => by
    intro w h
    simp only [readLoop, run_getSt_bind]
    split
    · exact h
    split
    · exact h
    obtain ⟨r, w1, hr, ho, rb, hs⟩ := readRecord_frame ms dl recvFuel w
    rw [run_bind_ok hr]
    simp only [run_getSt_bind]
    have h1 := SealInv_sendOnly pre w w1 ho (by rw [hs]) h
    split
    · exact h1
    · split
      · simp only [run_setSt_bind]
        have h2 := SealInv_sendOnly pre w1 { w1 with st := { w1.st with rd := _ } } rfl rfl h1
        split
        · exact readLoop_pres pre t ms dl n _ h2
        · exact h2
      · simp only [run_setSt_bind]
        have h2 := SealInv_sendOnly pre w1 { w1 with st := { w1.st with rd := _, hsbuf := _ } } rfl rfl h1
        exact Pres.bind (handlePost_pres pre t _) (fun _ => readLoop_pres pre t ms dl n) _ h2
      · simp only [run_setSt_bind, run_pure]
        exact SealInv_sendOnly pre w1 _ rfl rfl h1
      · exact failConn_pres pre _ _ _ h1

theorem readOp_pres (pre : ByteArray) (t : Bool) (ms : Nat) (total : Option Nat) :
    Pres (SealInv pre) (readOp t ms total) := by
  unfold readOp; split
  · exact readLoop_pres pre t ms none _
  · intro w h
    simp only [run_clock_bind]
    exact readLoop_pres pre t ms _ _ _ (SealInv_sendOnly pre w _ rfl rfl h)

end LeanTLS.Model
