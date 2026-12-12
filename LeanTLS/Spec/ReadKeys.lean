import LeanTLS.Requirements.Engine
/-!
# The receiving keys over a whole read (RFC 8446 §4.6.3)

"Additionally, both sides MUST enforce that a KeyUpdate with the old key is received before
accepting any messages encrypted with the new key."

`gen d` is what a KeyUpdate changes in a direction: its keys and traffic secret (the sequence
number is not part of it). `kuCount t n buf` counts, by the classification `postHandshake` makes
(T20), the KeyUpdate messages at the front of the buffer `buf` that `handlePost t n` processes.

* `handlePost_rd`: `handlePost` moves the receiving direction exactly `kuCount` generations
  forward (`Dir.next`, once per KeyUpdate message) when it returns, at most that many when it
  fails.
* `readLoop_gen` / `readOp_gen`: over a whole `Conn.read` (any number of records), the receiving
  keys and secret at the end are the start's moved forward a whole number of generations: the data
  branch, the handshake branch, the KeyUpdate answer (`keyUpdateOp`, sending side only), close and
  failure keep them; only `onKeyUpdate` moves them, one generation per KeyUpdate.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record Eng Model

/-- The part of a direction a KeyUpdate changes: keys and traffic secret. -/
def gen (d : Dir) : TrafficKeys × ByteArray := (d.keys, d.secret)

/-- The number of KeyUpdate messages `handlePost t n` takes from the buffer, by `parseHs` and
`postHandshake`; counting stops at the first message refused. -/
def kuCount (t : Bool) : Nat → ByteArray → Nat
  | 0, _ => 0
  | n + 1, buf =>
    match parseHs buf with
    | none => 0
    | some (ty, body, rest) =>
      match postHandshake t ty body rest with
      | .ignore => kuCount t n rest
      | .keyUpdate _ => kuCount t n rest + 1
      | .fatal _ => 0

/-- `k` KeyUpdate generations: `Dir.next` applied `k` times. -/
def nextN : Nat → Dir → Dir
  | 0, d => d
  | k + 1, d => nextN k d.next

theorem nextN_add (k : Nat) : ∀ (j : Nat) (d : Dir), nextN (k + j) d = nextN k (nextN j d)
  | 0, _ => rfl
  | j + 1, d => by
    show nextN (k + j) d.next = nextN k (nextN j d.next)
    exact nextN_add k j d.next

theorem gen_next {d e : Dir} (h : gen d = gen e) : gen d.next = gen e.next := by
  simp only [gen, Prod.mk.injEq] at h
  simp only [gen, Dir.next, Dir.ofSecret, h.1, h.2]

theorem gen_iter (k : Nat) {d e : Dir} (h : gen d = gen e) : gen (nextN k d) = gen (nextN k e) := by
  induction k generalizing d e with
  | zero => exact h
  | succ k ih => exact ih (gen_next h)

/-- `markFailed` keeps the receiving direction and the handshake buffer. -/
theorem markFailed_rd (a : Option Nat) (w : World) :
    (run (markFailed a) w).2.st.rd = w.st.rd ∧ (run (markFailed a) w).2.st.hsbuf = w.st.hsbuf := by
  simp only [markFailed, run_getSt_bind]
  split
  · split <;> simp
  · simp

/-- Receiving direction `r` and handshake buffer `h`. -/
def RdIs (r : Dir) (h : ByteArray) (w : World) : Prop := w.st.rd = r ∧ w.st.hsbuf = h

theorem failConn_rd (r : Dir) (h : ByteArray) (a : Option Nat) (m : String) :
    Pres (RdIs r h) (failConn a m : Prog α) := by
  intro w hw; rw [failConn_run]
  obtain ⟨e1, e2⟩ := markFailed_rd a w
  exact ⟨e1.trans hw.1, e2.trans hw.2⟩

theorem sendSealed_rd (r : Dir) (h : ByteArray) (ty : UInt8) (d : ByteArray) :
    Pres (RdIs r h) (sendSealed ty d) := by
  intro w hw
  simp only [sendSealed, run_getSt_bind]
  split
  · exact hw
  · split
    · exact failConn_rd r h _ _ w hw
    · split
      · simp only [run_setSt_bind, run_emit]; exact hw
      · exact failConn_rd r h _ _ w hw

/-- **The KeyUpdate answer keeps the receiving direction**: `keyUpdateOp` changes only the sending
side. -/
theorem keyUpdateOp_rd (r : Dir) (h : ByteArray) (req : Bool) : Pres (RdIs r h) (keyUpdateOp req) := by
  intro w hw
  simp only [keyUpdateOp, run_getSt_bind]
  split
  · exact hw
  · exact Pres.bind (sendSealed_rd r h 22 _) (fun _ w hw => by simp only [run_modifySt]; exact hw) w hw

/-- `onKeyUpdate` moves the receiving direction exactly one generation. -/
theorem onKeyUpdate_rd (req : Bool) (w : World) :
    RdIs w.st.rd.next w.st.hsbuf (run (onKeyUpdate req) w).2 := by
  simp only [onKeyUpdate, run_modifySt_bind, run_getSt_bind]
  split
  · exact keyUpdateOp_rd _ _ false _ ⟨rfl, rfl⟩
  · simp only [run_pure]; exact ⟨rfl, rfl⟩

/-- **`handlePost` advances the receiving direction once per KeyUpdate message**: exactly
`kuCount` generations when it returns, at most that many when it fails. -/
theorem handlePost_rd (t : Bool) : ∀ (n : Nat) (w : World),
    ((run (handlePost t n) w).1 = .ok () →
      (run (handlePost t n) w).2.st.rd = nextN (kuCount t n w.st.hsbuf) w.st.rd) ∧
    ∃ j ≤ kuCount t n w.st.hsbuf, (run (handlePost t n) w).2.st.rd = nextN j w.st.rd
  | 0, w => ⟨fun _ => rfl, 0, Nat.zero_le _, rfl⟩
  | n + 1, w => by
    simp only [handlePost, run_getSt_bind, kuCount]
    split
    · rename_i hp; rw [hp]; exact ⟨fun _ => rfl, 0, Nat.zero_le _, rfl⟩
    · rename_i ty body rest hp
      simp only [run_setSt_bind]
      split
      · rename_i hk
        try simp only [hp, hk]
        exact handlePost_rd t n _
      · rename_i req hk
        try simp only [hp, hk]
        rw [run_bind]
        have hk := onKeyUpdate_rd req { w with st := { w.st with hsbuf := rest } }
        rcases hq : run (onKeyUpdate req) { w with st := { w.st with hsbuf := rest } } with ⟨r, w2⟩
        rw [hq] at hk
        obtain ⟨h1, h2⟩ := hk
        simp only at h1 h2
        cases r with
        | error e =>
          simp only
          exact ⟨(fun h => by cases h), 1, by omega, by rw [h1]; rfl⟩
        | ok u =>
          simp only
          obtain ⟨ih1, j, hj, ih2⟩ := handlePost_rd t n w2
          rw [h2] at hj ih1
          rw [h1] at ih1 ih2
          exact ⟨ih1, j + 1, by omega, ih2⟩
      · rename_i a hk
        try simp only [hp, hk]
        rw [failConn_run]
        obtain ⟨e1, -⟩ := markFailed_rd (some a) { w with st := { w.st with hsbuf := rest } }
        exact ⟨(fun h => by simp at h), 0, Nat.zero_le _, e1⟩

theorem readOutcome_deliver {ev : ReadEvent} {c : ByteArray} {d : Dir}
    (h : readOutcome ev = .deliver c d) : ev = .data c d ∨ ev = .userCanceled d := by
  cases ev <;> simp_all [readOutcome]

theorem readOutcome_handshake {ev : ReadEvent} {c : ByteArray} {d : Dir}
    (h : readOutcome ev = .handshake c d) : ev = .handshake c d := by
  cases ev <;> simp_all [readOutcome]

theorem gen_of_keys {d d' : Dir} (h : d'.keys = d.keys ∧ d'.secret = d.secret) : gen d' = gen d := by
  simp [gen, h.1, h.2]

/-- **Row 209 over a whole read.** Whatever `readLoop` (what `Conn.read` runs, on both sides)
returns, after any number of records: the receiving keys and traffic secret at the end are those
at the start moved forward a whole number of KeyUpdate generations (`nextN`, `Dir.next`). Records are
opened only under the current direction (`readStep`); the data and handshake branches keep its
keys and secret (`readStep_keys`), the KeyUpdate answer and failures keep the direction
(`keyUpdateOp_rd`, `markFailed_rd`), and only `onKeyUpdate`, once per KeyUpdate message, moves
it (`handlePost_rd`). -/
theorem readLoop_gen (t : Bool) (ms : Nat) (dl : Option Int) : ∀ (n : Nat) (w w' : World)
    (r : Except String ReadRes), run (readLoop t ms dl n) w = (r, w') →
    ∃ k, gen w'.st.rd = gen (nextN k w.st.rd)
  | 0, w, w', r, h => by
    simp only [readLoop, failConn_run, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨0, by rw [(markFailed_rd _ w).1]; rfl⟩
  | n + 1, w, w', r, h => by
    simp only [readLoop, run_getSt_bind] at h
    split at h
    · simp only [run_abort, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨0, rfl⟩
    split at h
    · simp only [run_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨0, rfl⟩
    obtain ⟨rr, w1, hr, -, rb, hs⟩ := readRecord_frame ms dl recvFuel w
    rw [run_bind_ok hr] at h
    simp only [run_getSt_bind] at h
    have hrd : w1.st.rd = w.st.rd := by rw [hs]
    split at h
    · simp only [run_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨0, by rw [hrd]; rfl⟩
    · split at h
      · rename_i c d' hout
        have hk : gen d' = gen w1.st.rd := by
          rcases readOutcome_deliver hout with this | this
          · revert this
            split
            · intro e; cases e
            · intro e; exact gen_of_keys (readStep_keys _ _ _ c d' (.inl e))
            · intro e; exact gen_of_keys (readStep_keys _ _ _ c d' (.inl e))
          · revert this
            split
            · intro e; cases e
            · intro e; exact gen_of_keys (readStep_keys_uc _ _ _ d' e)
            · intro e; exact gen_of_keys (readStep_keys_uc _ _ _ d' e)
        simp only [run_setSt_bind] at h
        split at h
        · obtain ⟨k, hk'⟩ := readLoop_gen t ms dl n _ _ _ h
          exact ⟨k, by rw [hk', gen_iter k (hk.trans (by rw [hrd]))]⟩
        · simp only [run_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact ⟨0, by rw [← hrd]; exact hk⟩
      · rename_i c d' hout
        have hk : gen d' = gen w1.st.rd := by
          have := readOutcome_handshake hout
          revert this
          split
          · intro e; cases e
          · intro e; exact gen_of_keys (readStep_keys _ _ _ c d' (.inr e))
          · intro e; exact gen_of_keys (readStep_keys _ _ _ c d' (.inr e))
        simp only [run_setSt_bind] at h
        rw [run_bind] at h
        have hp := handlePost_rd t (w1.st.hsbuf.size + c.size + 1)
          { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } }
        rcases hq : run (handlePost t (w1.st.hsbuf.size + c.size + 1))
          { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } } with ⟨r2, w2⟩
        rw [hq] at h hp
        obtain ⟨-, j, -, hj⟩ := hp
        simp only at hj
        have g2 : gen w2.st.rd = gen (nextN j w.st.rd) := by
          rw [hj]; exact gen_iter j (hk.trans (by rw [hrd]))
        cases r2 with
        | error e =>
          simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨j, g2⟩
        | ok u =>
          simp only at h
          obtain ⟨k, hk'⟩ := readLoop_gen t ms dl n _ _ _ h
          refine ⟨k + j, ?_⟩
          rw [hk', gen_iter k g2, nextN_add]
      · simp only [run_setSt_bind, run_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨0, by simp only; rw [hrd]; rfl⟩
      · rw [failConn_run, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨0, by rw [(markFailed_rd _ _).1, hrd]; rfl⟩

/-- `readOp` (`Conn.read`) is `readLoop` after at most one clock reading: the same holds. -/
theorem readOp_gen (t : Bool) (ms : Nat) (total : Option Nat) (w w' : World)
    (r : Except String ReadRes) (h : run (readOp t ms total) w = (r, w')) :
    ∃ k, gen w'.st.rd = gen (nextN k w.st.rd) := by
  unfold readOp at h
  cases total with
  | none => exact readLoop_gen t ms none _ w w' r h
  | some T =>
    simp only [run_clock_bind] at h
    obtain ⟨k, hk⟩ := readLoop_gen t ms _ _ _ w' r h
    exact ⟨k, hk⟩

end LeanTLS.Requirements
