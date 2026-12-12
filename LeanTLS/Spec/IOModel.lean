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
`sec` with AEAD key length `kl` (16 for TLS_AES_128_GCM_SHA256, 32 for
TLS_CHACHA20_POLY1305_SHA256, fixed for a connection) the keys are `trafficKeys sec kl`, the first record has sequence number 0 and each next record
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
def sealedRun (sec : ByteArray) (kl : Nat) (s : Nat) : List (UInt8 × ByteArray) → ByteArray
  | [] => .empty
  | (ty, c) :: ms => sealRecord (trafficKeys sec kl).key (trafficKeys sec kl).iv s ty c ++ sealedRun sec kl (s + 1) ms

theorem sealedRun_append (sec : ByteArray) (kl : Nat) : ∀ (s : Nat) (ms1 ms2 : List (UInt8 × ByteArray)),
    sealedRun sec kl s (ms1 ++ ms2) = sealedRun sec kl s ms1 ++ sealedRun sec kl (s + ms1.length) ms2
  | s, [], ms2 => by simp [sealedRun]
  | s, (ty, c) :: ms1, ms2 => by
    simp only [List.cons_append, sealedRun, sealedRun_append sec kl (s + 1) ms1 ms2, ByteArray.append_assoc,
      List.length_cons]
    congr 3; omega

/-- Everything sent under a sequence of traffic secrets: each secret's records from sequence
number 0. -/
def epochBytes (kl : Nat) : List (ByteArray × List (UInt8 × ByteArray)) → ByteArray
  | [] => .empty
  | (sec, ms) :: es => sealedRun sec kl 0 ms ++ epochBytes kl es

theorem epochBytes_append (kl : Nat) (es1 es2 : List (ByteArray × List (UInt8 × ByteArray))) :
    epochBytes kl (es1 ++ es2) = epochBytes kl es1 ++ epochBytes kl es2 := by
  induction es1 with
  | nil => simp [epochBytes]
  | cons e es ih => obtain ⟨sec, ms⟩ := e; simp [epochBytes, ih, ByteArray.append_assoc]

/-- The direction for traffic secret `sec` after `n` records. -/
def dirAt (sec : ByteArray) (kl : Nat) (n : Nat) : Dir := { keys := trafficKeys sec kl, secret := sec, seq := n }

theorem dirAt_zero (sec : ByteArray) (kl : Nat) : dirAt sec kl 0 = Dir.ofSecret sec kl := rfl

/-- A message a side may protect: at most 2^14 bytes of content (§5.1) of type alert,
handshake or application data. -/
def MsgOK (m : UInt8 × ByteArray) : Prop := m.2.size ≤ maxPlaintextLen ∧ (m.1 = 21 ∨ m.1 = 22 ∨ m.1 = 23)

/-- **The sending invariant**, for a side whose keys are installed and whose plaintext output was
`pre`: everything sent after `pre` is records under a sequence of traffic secrets, each numbered
0, 1, 2, … with no gap and no repeat; the stored sending direction is the last secret's with the
next unused sequence number; every protected message is `MsgOK`; and **no secret protects more
than `keyRecordLimit` records** (RFC 9846 §5.5). -/
def SealInv (pre : ByteArray) (w : World) : Prop :=
  ∃ (kl : Nat) (es : List (ByteArray × List (UInt8 × ByteArray))) (sec : ByteArray) (ms : List (UInt8 × ByteArray)),
    w.st.wr = some (dirAt sec kl ms.length) ∧ flat w.out = pre ++ epochBytes kl (es ++ [(sec, ms)]) ∧
    (∀ e ∈ es ++ [(sec, ms)], ∀ m ∈ e.2, MsgOK m) ∧
    ∀ e ∈ es ++ [(sec, ms)], e.2.length ≤ keyRecordLimit

theorem seal_dirAt (sec : ByteArray) (kl : Nat) (n : Nat) (ty : UInt8) (c : ByteArray) (r : ByteArray) (d' : Dir)
    (h : (dirAt sec kl n).seal ty c = some (r, d')) :
    r = sealedRun sec kl n [(ty, c)] ∧ d' = dirAt sec kl (n + 1) ∧ n < keyRecordLimit := by
  unfold Dir.seal at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [sealedRun, dirAt], by simp [dirAt], hn⟩
  · cases h

theorem sealAll_go_dirAt (ty : UInt8) (data : ByteArray) (sec : ByteArray) (kl : Nat) : ∀ (fuel off n : Nat)
    (acc out : ByteArray) (d' : Dir), Dir.sealAll.go ty data fuel off (dirAt sec kl n) acc = some (out, d') →
    ∃ cs : List ByteArray, out = acc ++ sealedRun sec kl n (cs.map (ty, ·)) ∧ d' = dirAt sec kl (n + cs.length) ∧
      (∀ c ∈ cs, c.size ≤ maxPlaintextLen) ∧ (cs = [] ∨ n + cs.length ≤ keyRecordLimit)
  | 0, off, n, acc, out, d', h => by
    simp only [Dir.sealAll.go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [sealedRun], by simp, by simp, .inl rfl⟩
  | fuel + 1, off, n, acc, out, d', h => by
    have hsz : (data.extract off (off + min 16384 (data.size - off))).size ≤ maxPlaintextLen := by
      rw [show maxPlaintextLen = 16384 from rfl]; simp only [ByteArray.size_extract]; omega
    simp only [Dir.sealAll.go] at h
    split at h
    · cases h
    · rename_i r d1 hs
      obtain ⟨hr, hd, hn⟩ := seal_dirAt sec kl n ty _ r d1 hs
      subst hr hd
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[data.extract off (off + min 16384 (data.size - off))], by simp, by simp,
          by simpa using hsz, .inr (by simp <;> omega)⟩
      · obtain ⟨cs, h1, h2, h3, h4⟩ := sealAll_go_dirAt ty data sec kl fuel _ (n + 1) _ out d' h
        refine ⟨data.extract off (off + min 16384 (data.size - off)) :: cs, ?_, ?_, ?_, ?_⟩
        · rw [h1]; simp only [List.map_cons, sealedRun, ByteArray.append_assoc, ByteArray.empty_append]
        · rw [h2]; simp only [List.length_cons]; congr 1; omega
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hsz
          · exact h3 c hc
        · right
          rcases h4 with h4 | h4
          · subst h4; simp; omega
          · simp only [List.length_cons]; omega

/-- `Dir.sendStep` from `dirAt sec kl n` sends exactly the next records under `sec`, never beyond
the key usage limit. -/
theorem sendStep_dirAt (ty : UInt8) (data : ByteArray) (sec : ByteArray) (kl : Nat) (n : Nat) (out : ByteArray)
    (d' : Dir) (h : Dir.sendStep ty data (dirAt sec kl n) = (some out, d')) :
    ∃ cs : List ByteArray, out = sealedRun sec kl n (cs.map (ty, ·)) ∧ d' = dirAt sec kl (n + cs.length) ∧
      (∀ c ∈ cs, c.size ≤ maxPlaintextLen) ∧ (cs = [] ∨ n + cs.length ≤ keyRecordLimit) := by
  unfold Dir.sendStep at h
  split at h
  · rename_i o d0 hs
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨cs, h1, h2, h3, h4⟩ := sealAll_go_dirAt ty data sec kl _ _ n _ _ _ hs
    exact ⟨cs, by simpa using h1, h2, h3, h4⟩
  · simp at h

/-- Appending records under the current secret keeps the invariant. -/
theorem SealInv_extend (pre : ByteArray) (w : World) (es : List (ByteArray × List (UInt8 × ByteArray)))
    (sec : ByteArray) (kl : Nat) (ms : List (UInt8 × ByteArray))
    (hout : flat w.out = pre ++ epochBytes kl (es ++ [(sec, ms)])) (hok : ∀ e ∈ es ++ [(sec, ms)], ∀ m ∈ e.2, MsgOK m)
    (hlen : ∀ e ∈ es ++ [(sec, ms)], e.2.length ≤ keyRecordLimit)
    (more : List (UInt8 × ByteArray)) (hm : ∀ m ∈ more, MsgOK m)
    (hlim : more = [] ∨ ms.length + more.length ≤ keyRecordLimit) (st' : St)
    (hst : st'.wr = some (dirAt sec kl (ms.length + more.length))) :
    SealInv pre { w with st := st', out := w.out ++ [sealedRun sec kl ms.length more] } := by
  refine ⟨kl, es, sec, ms ++ more, by simpa using hst, ?_, ?_, ?_⟩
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
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hlen e (by simp [he])
    · rcases hlim with rfl | hlim
      · simpa using hlen (sec, ms) (by simp)
      · simpa using hlim

theorem alertBody_size (a : Nat) : (alertBody a).size = 2 := by simp [alertBody, ByteArray.size_append]

/-- What `alertRecord` sends under `dirAt sec kl n`: the next records under `sec`, each a 2-byte
alert, within the key usage limit. -/
theorem alertRecord_dirAt (sec : ByteArray) (kl n a : Nat) (r : ByteArray) (wr' : Option Dir)
    (h : alertRecord (some (dirAt sec kl n)) a = some (r, wr')) :
    ∃ more : List (UInt8 × ByteArray), r = sealedRun sec kl n more ∧
      wr' = some (dirAt sec kl (n + more.length)) ∧ (∀ m ∈ more, MsgOK m) ∧
      n + more.length ≤ keyRecordLimit := by
  have hmsg : ∀ a, MsgOK ((21 : UInt8), alertBody a) :=
    fun a => ⟨by simp [alertBody_size, maxPlaintextLen], by simp⟩
  unfold alertRecord at h
  dsimp only at h
  split at h
  · cases h
  · rename_i r1 d1 hs
    obtain ⟨rfl, rfl, hn⟩ := seal_dirAt sec kl _ _ _ r1 d1 hs
    split at h
    · cases hs2 : (dirAt sec kl (n + 1)).seal 21 (alertBody 0) with
      | none => rw [hs2] at h; cases h
      | some p2 =>
        obtain ⟨r2, d2⟩ := p2
        obtain ⟨rfl, rfl, hn2⟩ := seal_dirAt sec kl _ _ _ r2 d2 hs2
        rw [hs2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[(21, alertBody a), (21, alertBody 0)], ?_, by simp <;> omega, ?_, by simp <;> omega⟩
        · rw [show [((21 : UInt8), alertBody a), (21, alertBody 0)] =
            [((21 : UInt8), alertBody a)] ++ [(21, alertBody 0)] from rfl, sealedRun_append]; rfl
        · intro m hm; simp at hm; rcases hm with rfl | rfl <;> exact hmsg _
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[(21, alertBody a)], rfl, by simp, by intro m hm; simp at hm; subst hm; exact hmsg _,
        by simp <;> omega⟩

theorem markFailed_inv (pre : ByteArray) (alert : Option Nat) (w : World) (h : SealInv pre w) :
    (run (markFailed alert) w).1 = .ok () ∧ SealInv pre (run (markFailed alert) w).2 ∧
    (run (markFailed alert) w).2.st.failed = true := by
  obtain ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩ := h
  simp only [markFailed, run_getSt_bind]
  split
  · rename_i a _
    simp only [hwr]
    cases hA : alertRecord (some (dirAt sec kl ms.length)) a with
    | some p =>
      obtain ⟨r, wr'⟩ := p
      obtain ⟨more, rfl, rfl, hm, hl⟩ := alertRecord_dirAt sec kl _ a r wr' hA
      simp only [run_setSt_bind, run_emitTry]
      refine ⟨by simp, ?_, by simp⟩
      have := SealInv_extend pre w es sec kl ms hout hok hlen more hm (.inr hl)
        { w.st with failed := true, wr := some (dirAt sec kl (ms.length + more.length)) } (by simp)
      simpa using this
    | none =>
      simp only [run_setSt]
      exact ⟨by simp, ⟨kl, es, sec, ms, by simp [hwr], hout, hok, hlen⟩, by simp⟩
  · simp only [run_setSt]
    exact ⟨by simp, ⟨kl, es, sec, ms, by simp [hwr], hout, hok, hlen⟩, by simp⟩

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
  intro w w' ho hw ⟨kl, es, sec, ms, h1, h2, h3, h4⟩
  exact ⟨kl, es, sec, ms, hw ▸ h1, ho ▸ h2, h3, h4⟩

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
  obtain ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩ := h
  simp only [sendSealed, run_getSt_bind]
  split
  · exact ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩
  · simp only [hwr]
    cases hs : Dir.sendStep ty data (dirAt sec kl ms.length) with
    | mk o d' =>
      cases o with
      | none => exact failConn_pres pre none _ w ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩
      | some out =>
        obtain ⟨cs, h1, h2, h3, h4⟩ := sendStep_dirAt ty data sec kl ms.length out d' hs
        subst h1 h2
        simp only [run_setSt_bind, run_emit]
        have := SealInv_extend pre w es sec kl ms hout hok hlen (cs.map (ty, ·))
          (by intro m hm; simp only [List.mem_map] at hm; obtain ⟨c, hc, rfl⟩ := hm; exact ⟨h3 c hc, hty⟩)
          (h4.imp (fun h => by simp [h]) (fun h => by simpa using h))
          { w.st with wr := some (dirAt sec kl (ms.length + cs.length)) } (by simp)
        simpa using this

/-- After a KeyUpdate the sending direction is the next generation's, from sequence number 0. -/
theorem SealInv_next (pre : ByteArray) (w : World) (h : SealInv pre w) :
    SealInv pre { w with st := { w.st with wr := w.st.wr.map Dir.next } } := by
  obtain ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩ := h
  refine ⟨kl, es ++ [(sec, ms)], nextTrafficSecret sec, [], ?_, ?_, ?_, ?_⟩
  · simp [hwr, Dir.next, dirAt, Dir.ofSecret, trafficKeys_sizes]
  · simp [hout, epochBytes_append, epochBytes, sealedRun]
  · intro e he m hm
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hok e (by simpa using he) m hm
    · simp at hm
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hlen e (by simpa using he)
    · simp

/-- The invariant depends only on what was sent and on the sending direction. -/
theorem SealInv_st (pre : ByteArray) (w : World) (st' : St) (h : SealInv pre w) (hw : st'.wr = w.st.wr) :
    SealInv pre { w with st := st' } :=
  SealInv_sendOnly pre w _ rfl hw h

theorem keyUpdateOp_pres (pre : ByteArray) (req : Bool) : Pres (SealInv pre) (keyUpdateOp req) := by
  intro w h
  simp only [keyUpdateOp, run_getSt_bind]
  split
  · exact h
  · refine Pres.bind (sendSealed_pres pre 22 _ (by simp)) (fun _ w h => ?_) w h
    simp only [run_modifySt]
    exact SealInv_st pre { w with st := { w.st with wr := w.st.wr.map Dir.next } } _
      (SealInv_next pre w h) rfl

theorem writeOp_pres (pre : ByteArray) (data : ByteArray) : Pres (SealInv pre) (writeOp data) := by
  unfold writeOp; split
  · exact Pres.pure ()
  · intro w h
    simp only [run_getSt_bind]
    split
    · split
      · exact Pres.bind (keyUpdateOp_pres pre false) (fun _ => sendSealed_pres pre 23 data (by simp)) w h
      · exact sendSealed_pres pre 23 data (by simp) w h
    · exact sendSealed_pres pre 23 data (by simp) w h

theorem closeOp_pres (pre : ByteArray) : Pres (SealInv pre) closeOp := by
  intro w h
  obtain ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩ := h
  simp only [closeOp, run_getSt_bind]
  split
  · exact ⟨kl, es, sec, ms, hwr, hout, hok, hlen⟩
  · simp only [hwr]
    cases hs : Dir.sendStep 21 (alertBody 0) (dirAt sec kl ms.length) with
    | mk o d' =>
      cases o with
      | none => exact ⟨kl, es, sec, ms, by simp [hwr], hout, hok, hlen⟩
      | some out =>
        obtain ⟨cs, h1, h2, h3, h4⟩ := sendStep_dirAt 21 _ sec kl ms.length out d' hs
        subst h1 h2
        simp only [run_setSt_bind, run_emitTry]
        have := SealInv_extend pre w es sec kl ms hout hok hlen (cs.map (21, ·))
          (by intro m hm; simp only [List.mem_map] at hm; obtain ⟨c, hc, rfl⟩ := hm; exact ⟨h3 c hc, by simp⟩)
          (h4.imp (fun h => by simp [h]) (fun h => by simpa using h))
          { w.st with wr := some (dirAt sec kl (ms.length + cs.length)) } (by simp)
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

theorem onKeyUpdate_pres (pre : ByteArray) (req : Bool) : Pres (SealInv pre) (onKeyUpdate req) := by
  intro w h
  simp only [onKeyUpdate, run_modifySt_bind, run_getSt_bind]
  have h1 := SealInv_sendOnly pre w
    { w with st := { w.st with rd := w.st.rd.next, kuRequested := false } } rfl rfl h
  split
  · exact keyUpdateOp_pres pre false _ h1
  · exact h1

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
      · refine Pres.bind (onKeyUpdate_pres pre _) (fun _ => handlePost_pres pre t n) _ ?_
        exact SealInv_sendOnly pre w _ rfl rfl h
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

/-! ## Exact sends: one record for an alert, close_notify, a KeyUpdate (T31–T33) -/

theorem sendStep_small (ty : UInt8) (data sec : ByteArray) (kl : Nat) (n : Nat) (h1 : data.size ≤ maxPlaintextLen)
    (hn : n < keyRecordLimit) :
    Dir.sendStep ty data (dirAt sec kl n) = (some (sealedRun sec kl n [(ty, data)]), dirAt sec kl (n + 1)) := by
  have hm : min 16384 (data.size - 0) = data.size := by
    rw [show maxPlaintextLen = 16384 from rfl] at h1; omega
  simp only [Dir.sendStep, Dir.sealAll, Dir.sealAll.go, hm, Nat.zero_add, ByteArray.extract_zero_size,
    Dir.seal, show (dirAt sec kl n).seq = n from rfl, hn, ite_true, ge_iff_le, Nat.le_refl,
    ByteArray.empty_append]
  simp [sealedRun, dirAt]

/-- **An alert is exactly one record, sealed** (§6, §5.1): when a side that has not failed
detects an error, `markFailed (some a)` sends one record, alert `a` (2 bytes, `alertBody`) under
the current sending key and sequence number, and marks the connection failed (for every
description but user_canceled, which is followed by close_notify: `markFailed_user_canceled`). -/
theorem markFailed_alert (a : Nat) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (ha : a ≠ 90) :
    run (markFailed (some a)) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody a)]]
      st := { w.st with failed := true, wr := some (dirAt sec kl (n + 1)) } }) := by
  simp only [markFailed, run_getSt_bind, hf, hwr, alertRecord, Dir.seal,
    show (dirAt sec kl n).seq = n from rfl, hn, ite_true, ha, ite_false, run_setSt_bind, run_emitTry]
  simp [sealedRun, dirAt, ByteArray.append_empty]

/-- **user_canceled is followed by close_notify** (RFC 9846 §6.1: "This alert MUST be followed by
a "close_notify""): `markFailed (some 90)` sends user_canceled and then close_notify, both sealed
under the current key with consecutive sequence numbers. -/
theorem markFailed_user_canceled (sec : ByteArray) (kl : Nat) (n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n + 1 < keyRecordLimit) :
    run (markFailed (some 90)) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody 90), (21, alertBody 0)]]
      st := { w.st with failed := true, wr := some (dirAt sec kl (n + 2)) } }) := by
  have hn' : n < keyRecordLimit := by omega
  simp only [markFailed, run_getSt_bind, hf, hwr, alertRecord, Dir.seal,
    show (dirAt sec kl n).seq = n from rfl, hn', ite_true, run_setSt_bind, run_emitTry]
  simp only [show ({ dirAt sec kl n with seq := n + 1 } : Dir).seq = n + 1 from rfl, hn, ite_true,
    Option.map_some, run_setSt_bind, run_emitTry]
  simp [sealedRun, dirAt, ByteArray.append_empty, ByteArray.append_assoc]

/-- After a failure, or without an alert, `markFailed` sends nothing. -/
theorem markFailed_quiet (a : Option Nat) (w : World) (h : w.st.failed = true ∨ a = none) :
    (run (markFailed a) w).2.out = w.out ∧ (run (markFailed a) w).2.st.failed = true ∧
    (run (markFailed a) w).2.st.wr = w.st.wr := by
  simp only [markFailed, run_getSt_bind]
  split
  · rename_i hf; rcases h with h | h <;> simp_all
  · simp

/-- Every field of the state other than `failed` and `wr` is left alone by `markFailed`. -/
theorem markFailed_fields (a : Option Nat) (w : World) :
    (run (markFailed a) w).2.st.closed = w.st.closed ∧ (run (markFailed a) w).2.st.rd = w.st.rd ∧
    (run (markFailed a) w).2.input = w.input ∧ (run (markFailed a) w).2.st.failed = true := by
  simp only [markFailed, run_getSt_bind]
  split
  · split <;> simp
  · simp

/-- **close_notify** (§6.1): `closeOp` on a connection that has not failed sends exactly one record,
the alert close_notify (`alertBody 0`), under the current sending key and sequence number. -/
theorem closeOp_sends (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) :
    run closeOp w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody 0)]]
      st := { w.st with wr := some (dirAt sec kl (n + 1)) } }) := by
  simp only [closeOp, run_getSt_bind, hf, hwr, Bool.false_eq_true, ite_false,
    sendStep_small 21 (alertBody 0) sec kl n (by simp [alertBody_size, maxPlaintextLen]) hn,
    run_setSt_bind, run_emitTry]

/-- **After a failure nothing more is sent** (§6, §6.2): on a failed connection `writeOp`,
`keyUpdateOp`, `closeOp` and `readOp` send nothing, and the connection stays failed. -/
theorem failed_silent (w : World) (hf : w.st.failed = true) (data : ByteArray) (req t : Bool) (ms : Nat)
    (total : Option Nat) :
    (run (writeOp data) w).2.out = w.out ∧ (run (keyUpdateOp req) w).2.out = w.out ∧
    (run closeOp w).2.out = w.out ∧ (run (readOp t ms total) w).2.out = w.out ∧
    (run (writeOp data) w).2.st.failed = true ∧ (run (keyUpdateOp req) w).2.st.failed = true ∧
    (run closeOp w).2.st.failed = true ∧ (run (readOp t ms total) w).2.st.failed = true := by
  have hss : ∀ ty d, run (sendSealed ty d) w = (.error "TLS: connection failed; nothing more may be sent", w) := by
    intro ty d; simp [sendSealed, hf]
  have hrl : ∀ dl (w' : World), w'.st = w.st →
      run (readLoop t ms dl readFuel) w' = (.error "TLS: connection failed", w') := by
    intro dl w' hw
    have hk : ∀ k, run (readLoop t ms dl (k + 1)) w' = (.error "TLS: connection failed", w') := by
      intro k; simp only [readLoop, run_getSt_bind, hw, hf, ite_true, run_abort]
    exact hk 1048575
  have hr : (run (readOp t ms total) w).2.out = w.out ∧ (run (readOp t ms total) w).2.st.failed = true := by
    unfold readOp; split
    · rw [hrl none w rfl]; exact ⟨rfl, hf⟩
    · simp only [run_clock_bind]; rw [hrl _ { w with ticks := w.ticks + 1 } rfl]; exact ⟨rfl, hf⟩
  have hw : run (writeOp data) w = (if data.size = 0 then (.ok (), w) else
      (.error "TLS: connection failed; nothing more may be sent", w)) := by
    unfold writeOp; split
    · rfl
    · simp only [run_getSt_bind]
      split <;> simp [hf, hss]
  have hk : (run (keyUpdateOp req) w).2 = w := by
    simp only [keyUpdateOp, run_getSt_bind]
    split
    · rfl
    · rw [run_bind_error (hss _ _)]
  refine ⟨?_, ?_, ?_, hr.1, ?_, ?_, ?_, hr.2⟩
  · rw [hw]; split <;> rfl
  · rw [hk]
  · simp [closeOp, hf]
  · rw [hw]; split <;> exact hf
  · rw [hk]; exact hf
  · simp [closeOp, hf]

/-- `sendSealed` of at most 2^14 bytes on a connection that has not failed: one record under the
current key and sequence number. -/
theorem sendSealed_small (ty : UInt8) (data sec : ByteArray) (kl : Nat) (n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit)
    (hs : data.size ≤ maxPlaintextLen) :
    run (sendSealed ty data) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(ty, data)]]
      st := { w.st with wr := some (dirAt sec kl (n + 1)) } }) := by
  simp only [sendSealed, run_getSt_bind, hf, hwr, Bool.false_eq_true, ite_false,
    sendStep_small ty data sec kl n hs hn, run_setSt_bind, run_emit]

/-- `sendSealed` on a connection that has not failed: what `Dir.sendStep` gives is sent and the
advanced direction stored; if it refuses (sequence numbers exhausted) the connection fails. -/
theorem sendSealed_run (ty : UInt8) (data : ByteArray) (d : Dir) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some d) :
    run (sendSealed ty data) w = match Dir.sendStep ty data d with
      | (some out, d') => (.ok (), { w with out := w.out ++ [out], st := { w.st with wr := some d' } })
      | (none, _) => run (failConn none "TLS: sequence numbers exhausted" : Prog Unit) w := by
  cases hs : Dir.sendStep ty data d with
  | mk o d' =>
    cases o with
    | none => simp only [sendSealed, run_getSt_bind, hf, hwr, Bool.false_eq_true, ite_false, hs]
    | some out =>
      simp only [sendSealed, run_getSt_bind, hf, hwr, Bool.false_eq_true, ite_false, hs, run_setSt_bind,
        run_emit]

/-- **Sending a KeyUpdate** (§4.6.3, §7.2; RFC 9846 §4.7.3): below the epoch limit,
`keyUpdateOp` sends one record, the KeyUpdate message, under the current (old) sending key, and
then sends with the next generation's keys (`nextTrafficSecret`) from sequence number 0. It asks
the peer to update (`update_requested`) only if asked to and no request of ours is outstanding;
it counts the KeyUpdate and remembers an outstanding request. -/
theorem keyUpdateOp_sends (req : Bool) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (hk : w.st.kuSent < maxKeyUpdates) :
    run (keyUpdateOp req) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(22, hsMsg 24 (u8 (if req && !w.st.kuRequested then 1 else 0)))]]
      st := { w.st with wr := some (dirAt (nextTrafficSecret sec) kl 0), kuSent := w.st.kuSent + 1,
                        kuRequested := w.st.kuRequested || (req && !w.st.kuRequested) } }) := by
  have hs : (hsMsg 24 (u8 (if req && !w.st.kuRequested then 1 else 0))).size ≤ maxPlaintextLen := by
    simp [hsMsg, ByteArray.size_append, maxPlaintextLen]
  have hk' : ¬ maxKeyUpdates ≤ w.st.kuSent := by omega
  simp only [keyUpdateOp, run_getSt_bind, hk', ite_false]
  rw [run_bind_ok (sendSealed_small 22 _ sec kl n w hf hwr hn hs)]
  simp [Dir.next, dirAt, Dir.ofSecret, trafficKeys_sizes]

theorem parseKeyUpdate_u8 (b : Nat) (hb : b = 0 ∨ b = 1) : parseKeyUpdate (u8 b) = .ok (b = 1) := by
  rcases hb with rfl | rfl <;> rfl


/-- **Receiving a KeyUpdate** (§4.6.3; RFC 9846 §4.7.3): `onKeyUpdate` (what `handlePost` runs
for every KeyUpdate, `handlePost_keyUpdate`) switches the receiving direction to the next
generation and clears our outstanding request; if the peer asked and the epoch limit allows, it
sends exactly one KeyUpdate (`update_not_requested`) under the old sending key and then sends
under the next generation from sequence number 0; otherwise it sends nothing. -/
theorem onKeyUpdate_spec (req : Bool) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) :
    run (onKeyUpdate req) w = (.ok (), { w with
      out := w.out ++ (if req && decide (w.st.kuSent < maxKeyUpdates) then
        [sealedRun sec kl n [(22, hsMsg 24 (u8 0))]] else [])
      st := { w.st with
        rd := w.st.rd.next
        kuRequested := false
        wr := some (if req && decide (w.st.kuSent < maxKeyUpdates) then
          dirAt (nextTrafficSecret sec) kl 0 else dirAt sec kl n)
        kuSent := if req && decide (w.st.kuSent < maxKeyUpdates) then w.st.kuSent + 1
          else w.st.kuSent } }) := by
  simp only [onKeyUpdate, run_modifySt_bind, run_getSt_bind]
  by_cases hb : (req && decide (w.st.kuSent < maxKeyUpdates)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [hb.1, hb.2, decide_true, Bool.and_self, ite_true]
    rw [keyUpdateOp_sends false sec kl n
      { w with st := { w.st with rd := w.st.rd.next, kuRequested := false } } hf hwr hn hb.2]
    simp
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ite_false, run_pure]
    simp [hwr]

/-- `handlePost` hands every KeyUpdate to `onKeyUpdate`, after taking it out of the buffer
(the decision `postHandshake`, T20, says when a message is a valid KeyUpdate). -/
theorem handlePost_keyUpdate (t : Bool) (k : Nat) (w : World) (body rest : ByteArray) (req : Bool)
    (hp : parseHs w.st.hsbuf = some (24, body, rest)) (hk : postHandshake t 24 body rest = .keyUpdate req) :
    run (handlePost t (k + 1)) w =
      run (onKeyUpdate req >>= fun _ => handlePost t k) { w with st := { w.st with hsbuf := rest } } := by
  simp only [handlePost, run_getSt_bind, hp, run_setSt_bind, hk]

/-! ## Reading: end-of-data only after close_notify (T33) -/

/-- The state's `closed` flag. -/
def ClosedIs (c : Bool) (w : World) : Prop := w.st.closed = c

theorem markFailed_closed (c : Bool) (a : Option Nat) : Pres (ClosedIs c) (markFailed a) := by
  intro w h; unfold ClosedIs; rw [(markFailed_fields a w).1]; exact h

theorem failConn_closed (c : Bool) (a : Option Nat) (m : String) : Pres (ClosedIs c) (failConn a m : Prog α) := by
  intro w h; rw [failConn_run]; exact markFailed_closed c a w h

theorem sendSealed_closed (c : Bool) (ty : UInt8) (d : ByteArray) : Pres (ClosedIs c) (sendSealed ty d) := by
  intro w h
  simp only [sendSealed, run_getSt_bind]
  split
  · exact h
  · split
    · exact failConn_closed c _ _ w h
    · split
      · simp only [run_setSt_bind, run_emit]; exact h
      · exact failConn_closed c _ _ w h

/-- Only `readLoop` sets `closed`: writing, closing and KeyUpdate leave it alone. -/
theorem ops_keep_closed (c : Bool) (data : ByteArray) (req : Bool) :
    Pres (ClosedIs c) (writeOp data) ∧ Pres (ClosedIs c) (keyUpdateOp req) ∧ Pres (ClosedIs c) closeOp := by
  refine ⟨?_, ?_, ?_⟩
  · unfold writeOp; split
    · exact Pres.pure ()
    · intro w h
      have hku : Pres (ClosedIs c) (keyUpdateOp false) := by
        intro w h
        simp only [keyUpdateOp, run_getSt_bind]
        split
        · exact h
        · exact Pres.bind (sendSealed_closed c 22 _) (fun _ w h => by simp only [run_modifySt]; exact h) w h
      simp only [run_getSt_bind]
      split
      · split
        · exact Pres.bind hku (fun _ => sendSealed_closed c 23 data) w h
        · exact sendSealed_closed c 23 data w h
      · exact sendSealed_closed c 23 data w h
  · intro w h
    simp only [keyUpdateOp, run_getSt_bind]
    split
    · exact h
    · exact Pres.bind (sendSealed_closed c 22 _) (fun _ w h => by simp only [run_modifySt]; exact h) w h
  · intro w h
    simp only [closeOp, run_getSt_bind]
    split
    · exact h
    · split
      · exact h
      · split
        · simp only [run_setSt_bind, run_emitTry]; exact h
        · simp only [run_setSt]; exact h

theorem onKeyUpdate_closed (c : Bool) (req : Bool) : Pres (ClosedIs c) (onKeyUpdate req) := by
  intro w h
  have h' : ClosedIs c { w with st := { w.st with rd := w.st.rd.next, kuRequested := false } } := by
    unfold ClosedIs; exact h
  simp only [onKeyUpdate, run_modifySt_bind, run_getSt_bind]
  split
  · exact (ops_keep_closed c ByteArray.empty false).2.1 _ h'
  · exact h'

theorem handlePost_closed (c : Bool) (t : Bool) : ∀ n, Pres (ClosedIs c) (handlePost t n)
  | 0 => Pres.pure ()
  | n + 1 => by
    intro w h
    simp only [handlePost, run_getSt_bind]
    split
    · exact h
    · simp only [run_setSt_bind]
      split
      · exact handlePost_closed c t n _ h
      · exact Pres.bind (onKeyUpdate_closed c _) (fun _ => handlePost_closed c t n) _ h
      · exact failConn_closed c _ _ _ h

theorem readOutcome_endOfData (ev : ReadEvent) (h : readOutcome ev = .endOfData) : ev = .closeNotify := by
  cases ev <;> simp_all [readOutcome]

/-- **`read` reports end-of-data only after close_notify** (§6.1). If `readLoop` (what `Conn.read`
runs, on both sides) returns `eod`, then the connection is marked closed, and either it was
already closed by an earlier read, or a record it read is one that `readStep` classifies as
close_notify (T9: an authenticated alert record whose description is 0). -/
theorem readLoop_eod (t : Bool) (ms : Nat) (dl : Option Int) : ∀ (n : Nat) (w w' : World),
    run (readLoop t ms dl n) w = (.ok .eod, w') →
    w'.st.closed = true ∧ (w.st.closed = true ∨
      ∃ d p ty hdr body, readStep d p (some (ty, hdr, body)) = .closeNotify)
  | 0, w, w', h => by simp [readLoop, failConn_run] at h
  | n + 1, w, w', h => by
    simp only [readLoop, run_getSt_bind] at h
    split at h
    · simp at h
    split at h
    · rename_i _ hc; simp at h; subst h; exact ⟨hc, Or.inl hc⟩
    obtain ⟨r, w1, hr, ho, rb, hs⟩ := readRecord_frame ms dl recvFuel w
    rw [run_bind_ok hr] at h
    simp only [run_getSt_bind] at h
    have hc1 : w1.st.closed = w.st.closed := by rw [hs]
    split at h
    · simp at h
    · split at h
      · simp only [run_setSt_bind] at h
        split at h
        · obtain ⟨h1, h2⟩ := readLoop_eod t ms dl n _ _ h
          exact ⟨h1, by rcases h2 with h2 | h2; exact Or.inl (by rw [← hc1]; exact h2); exact Or.inr h2⟩
        · simp at h
      · rename_i c d' _
        simp only [run_setSt_bind] at h
        try rw [run_bind] at h
        have hp := handlePost_closed w.st.closed t (w1.st.hsbuf.size + c.size + 1)
          { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } } hc1
        rcases hq : run (handlePost t (w1.st.hsbuf.size + c.size + 1))
          { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } } with ⟨r2, w2⟩
        rw [hq] at h hp
        cases r2 with
        | error e => simp at h
        | ok u =>
          obtain ⟨h1, h2⟩ := readLoop_eod t ms dl n _ _ h
          exact ⟨h1, by rcases h2 with h2 | h2; exact Or.inl (by rw [← hp]; exact h2); exact Or.inr h2⟩
      · rename_i ho'
        simp at h; subst h
        refine ⟨rfl, Or.inr ?_⟩
        have hev := readOutcome_endOfData _ ho'
        revert hev
        split
        · simp
        · intro hev; exact ⟨_, _, _, _, _, hev⟩
        · simp [readStep]
      · simp [failConn_run] at h

/-- **Data after close_notify is ignored** (§6.1): once a connection is closed (and has not
failed), a read returns end-of-data at once: it receives nothing, consumes nothing, sends
nothing. -/
theorem readLoop_after_close (t : Bool) (ms : Nat) (dl : Option Int) (n : Nat) (w : World)
    (hf : w.st.failed = false) (hc : w.st.closed = true) :
    run (readLoop t ms dl (n + 1)) w = (.ok .eod, w) := by
  simp [readLoop, hf, hc]


end LeanTLS.Model
