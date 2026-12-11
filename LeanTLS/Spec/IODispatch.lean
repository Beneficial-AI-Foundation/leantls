import LeanTLS.Spec.IOHandshake

/-!
# What the handshake readers do with each record, and the shape of a whole server handshake

For every input stream and random tape (`World`), about the programs `connect` and `accept` run
(`clientConnect`, `Server.serverAccept`, Client.lean / Server.lean):

* the client's handshake readers (`readPlainHs`, `readServerHello`, `flightLoop`) and the server's
  (`readClientHello`, `readFirstHello`, `finishedLoop`): what happens after a change_cipher_spec
  record, a protected record of another type, a record of an unexpected type, a message that does
  not end its record before a key change, and a message the decision functions refuse;
* the alert a decision function chooses is the alert sent (`AbortsWith`, `SFails`);
* a successful server handshake sends exactly [HelloRetryRequest + CCS] then ServerHello + CCS +
  the sealed flight, and installs the application keys only after a verified client Finished;
* a successful client handshake has run `authStep` over the server's flight up to a verified
  Finished, with the chain checked unless `insecure`.
-/

namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng Server

/-! ## Failing with an alert -/

/-- The run stopped with an error after `markFailed (some a)`: the connection is marked failed
and alert `a` was sent once (`markFailed_alert`: one record, sealed under the current sending key
when there is one, plaintext before) unless it had already failed. -/
def AbortsWith (a : Nat) (w : World) (r : Except String α × World) : Prop :=
  (∃ m, r.1 = .error m) ∧ r.2 = (run (markFailed (some a)) w).2

theorem clientAbort_aborts (a : Nat) (m : String) (w : World) :
    AbortsWith a w (run (clientAbort a m : Prog α) w) := by
  unfold clientAbort; rw [failConn_run]; exact ⟨⟨_, rfl⟩, rfl⟩

theorem clientAbort_error (a : Nat) (m : String) (w : World) :
    ∃ e, run (clientAbort a m : Prog α) w = (.error e, (run (markFailed (some a)) w).2) := by
  unfold clientAbort; rw [failConn_run]; exact ⟨_, rfl⟩

/-- The server handshake ended as failed (`sFail`) after `markFailed a`. -/
def SFails (a : Option Nat) (w : World) (r : Except String AcceptResult × World) : Prop :=
  (∃ m, r.1 = .ok (.failed m)) ∧ r.2 = (run (markFailed a) w).2

theorem sFail_run (a : Option Nat) (m : String) (w : World) :
    run (sFail a m) w = (.ok (.failed m), (run (markFailed a) w).2) := by
  simp only [sFail, run_bind]
  have := markFailed_ok a w
  revert this
  cases run (markFailed a) w with
  | mk r w' => cases r <;> simp

theorem sFail_fails (a : Option Nat) (m : String) (w : World) : SFails a w (run (sFail a m) w) := by
  rw [sFail_run]; exact ⟨⟨m, rfl⟩, rfl⟩

/-- A composed run that returns normally ran its first part normally. -/
theorem run_bind_eq_ok {x : Prog α} {f : α → Prog β} {w w' : World} {b : β}
    (h : run (x >>= f) w = (.ok b, w')) : ∃ a w1, run x w = (.ok a, w1) ∧ run (f a) w1 = (.ok b, w') := by
  rw [run_bind] at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

/-! ## Client: `readPlainHs` (records before the ServerHello is processed) -/

section client
variable (ms : Nat) (dl : Int)

theorem readPlainHs_ccs (n : Nat) (hs h b : ByteArray) (w w1 : World) (hb : parseHs hs = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 20 h b), w1)) :
    (checkHsCCS (hs.size != 0) b = none →
      run (readPlainHs ms dl (n + 1) hs) w = run (readPlainHs ms dl n hs) w1) ∧
    (∀ a, checkHsCCS (hs.size != 0) b = some a → AbortsWith a w1 (run (readPlainHs ms dl (n + 1) hs) w)) := by
  refine ⟨fun hc => ?_, fun a hc => ?_⟩
  · simp only [readPlainHs, hb]; rw [run_bind, hr]; simp only [hc]
  · simp only [readPlainHs, hb]; rw [run_bind, hr]; simp only [hc]; exact clientAbort_aborts _ _ _

theorem readPlainHs_alert (n : Nat) (hs h b : ByteArray) (w w1 : World) (hb : parseHs hs = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 21 h b), w1)) :
    ∃ m, run (readPlainHs ms dl (n + 1) hs) w = (.error m, (run (markFailed none) w1).2) := by
  simp only [readPlainHs, hb]; rw [run_bind, hr]; simp only [failConn_run]; exact ⟨_, rfl⟩

theorem readPlainHs_other (n : Nat) (hs : ByteArray) (t : Nat) (h b : ByteArray) (w w1 : World)
    (hb : parseHs hs = none) (h20 : t ≠ 20) (h21 : t ≠ 21) (h22 : t ≠ 22)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record t h b), w1)) :
    AbortsWith 10 w1 (run (readPlainHs ms dl (n + 1) hs) w) := by
  simp only [readPlainHs, hb]; rw [run_bind, hr]
  dsimp only
  split <;> (try (exfalso; simp_all; done))
  exact clientAbort_aborts _ _ _

/-- What `readServerHello` does with the message `readPlainHs` returned. -/
theorem readServerHello_checks (ty : Nat) (body rest : ByteArray) (w w1 : World)
    (hr : run (readPlainHs ms dl hsFuel .empty) w = (.ok (ty, body, rest), w1)) :
    (ty ≠ 2 → AbortsWith 10 w1 (run (readServerHello ms dl) w)) ∧
    (ty = 2 → rest.size ≠ 0 → AbortsWith 10 w1 (run (readServerHello ms dl) w)) ∧
    (ty = 2 → rest.size = 0 → ∀ e, Parser.run parseServerHello body = .error e →
      AbortsWith 50 w1 (run (readServerHello ms dl) w)) ∧
    (ty = 2 → rest.size = 0 → ∀ sh, Parser.run parseServerHello body = .ok sh →
      run (readServerHello ms dl) w = (.ok (sh, body), w1)) := by
  refine ⟨fun h2 => ?_, fun h2 hz => ?_, fun h2 hz e he => ?_, fun h2 hz sh he => ?_⟩
  all_goals simp only [readServerHello]; rw [run_bind, hr]
  · simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte]; exact clientAbort_aborts _ _ _
  · subst h2; simp only [ne_eq, not_true_eq_false, ↓reduceIte, hz, not_false_eq_true]
    exact clientAbort_aborts _ _ _
  · subst h2; simp only [ne_eq, not_true_eq_false, ↓reduceIte, hz, he]; exact clientAbort_aborts _ _ _
  · subst h2; simp only [ne_eq, not_true_eq_false, ↓reduceIte, hz, he]; rfl

/-! ## Client: `flightLoop` (the server's encrypted flight) -/

variable (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))

theorem flightLoop_ccs (n : Nat) (buf : ByteArray) (f : AuthFlight) (h b : ByteArray) (w w1 : World)
    (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 20 h b), w1)) :
    (checkHsCCS (buf.size != 0) b = none →
      run (flightLoop ms dl s v (n + 1) buf f) w = run (flightLoop ms dl s v n buf f) w1) ∧
    (∀ a, checkHsCCS (buf.size != 0) b = some a →
      AbortsWith a w1 (run (flightLoop ms dl s v (n + 1) buf f) w)) := by
  refine ⟨fun hk => ?_, fun a hk => ?_⟩
  · simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]; simp only [hk]
  · simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]; simp only [hk]
    exact clientAbort_aborts _ _ _

theorem flightLoop_alert (n : Nat) (buf : ByteArray) (f : AuthFlight) (h b : ByteArray) (w w1 : World)
    (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 21 h b), w1)) :
    ∃ m, run (flightLoop ms dl s v (n + 1) buf f) w = (.error m, (run (markFailed none) w1).2) := by
  simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]; simp only [failConn_run]; exact ⟨_, rfl⟩

theorem flightLoop_protected (n : Nat) (buf : ByteArray) (f : AuthFlight) (hdr body c : ByteArray)
    (ity : UInt8) (rd' : Dir) (w w1 : World) (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 23 hdr body), w1))
    (ho : w1.st.rd.open hdr body = .ok ((c, ity), rd')) :
    (ity = 22 → run (flightLoop ms dl s v (n + 1) buf f) w =
      run (flightLoop ms dl s v n (buf ++ c) f) { w1 with st := { w1.st with rd := rd' } }) ∧
    (ity = 21 → ∃ m, run (flightLoop ms dl s v (n + 1) buf f) w =
      (.error m, (run (markFailed none) { w1 with st := { w1.st with rd := rd' } }).2)) ∧
    (ity ≠ 22 → ity ≠ 21 → AbortsWith 10 { w1 with st := { w1.st with rd := rd' } }
      (run (flightLoop ms dl s v (n + 1) buf f) w)) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  all_goals simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]
  all_goals simp only [run_getSt_bind, ho, run_setSt_bind]
  · simp [h1]
  · subst h1; simp only [failConn_run]; exact ⟨_, rfl⟩
  · simp only [h1, h2, ↓reduceIte]; exact clientAbort_aborts _ _ _

theorem flightLoop_bad_record (n : Nat) (buf : ByteArray) (f : AuthFlight) (hdr body : ByteArray)
    (a : Nat) (w w1 : World) (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 23 hdr body), w1))
    (ho : w1.st.rd.open hdr body = .error a) :
    AbortsWith a w1 (run (flightLoop ms dl s v (n + 1) buf f) w) := by
  simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]
  simp only [run_getSt_bind, ho]; exact clientAbort_aborts _ _ _

theorem flightLoop_other (n : Nat) (buf : ByteArray) (f : AuthFlight) (t : Nat) (h b : ByteArray)
    (w w1 : World) (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (h20 : t ≠ 20) (h21 : t ≠ 21) (h23 : t ≠ 23)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record t h b), w1)) :
    AbortsWith 10 w1 (run (flightLoop ms dl s v (n + 1) buf f) w) := by
  simp only [flightLoop, hc, ↓reduceIte, hb]; rw [run_bind, hr]
  dsimp only
  split <;> (try (exfalso; simp_all; done))
  exact clientAbort_aborts _ _ _

/-- A complete message in the buffer goes to `authStep`; its alert, if it refuses, is sent. -/
theorem flightLoop_msg (n : Nat) (buf : ByteArray) (f : AuthFlight) (ty : Nat) (body rest : ByteArray)
    (w : World) (hc : f.f.st ≠ .connected) (hb : parseHs buf = some (ty, body, rest)) :
    (∀ f', authStep s v f ty body = .ok f' →
      run (flightLoop ms dl s v (n + 1) buf f) w = run (flightLoop ms dl s v n rest f') w) ∧
    (∀ a m, authStep s v f ty body = .error (a, m) →
      AbortsWith a w (run (flightLoop ms dl s v (n + 1) buf f) w)) := by
  refine ⟨fun f' ha => ?_, fun a m ha => ?_⟩
  · simp only [flightLoop, hc, ↓reduceIte, hb, ha]
  · simp only [flightLoop, hc, ↓reduceIte, hb, ha]; exact clientAbort_aborts _ _ _

/-- After the server Finished (`connected`), the buffer must be empty: the Finished ended its
record. -/
theorem flightLoop_finished (n : Nat) (buf : ByteArray) (f : AuthFlight) (w : World)
    (hc : f.f.st = .connected) :
    (buf.size ≠ 0 → AbortsWith 10 w (run (flightLoop ms dl s v (n + 1) buf f) w)) ∧
    (buf.size = 0 → run (flightLoop ms dl s v (n + 1) buf f) w = (.ok f, w)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [flightLoop, hc, ↓reduceIte, h, ne_eq, not_false_eq_true]; exact clientAbort_aborts _ _ _
  · simp only [flightLoop, hc, ↓reduceIte, h, ne_eq, not_true_eq_false]; rfl

/-- **`flightLoop` returns only a verified flight.** If it returns `a`, then `a` is `connected`
(the server Finished was checked) and is what `authRun` gives on the messages read, from the
state it started with. -/
theorem flightLoop_auth : ∀ (n : Nat) (buf : ByteArray) (f : AuthFlight) (w : World) (a : AuthFlight)
    (w' : World), run (flightLoop ms dl s v n buf f) w = (.ok a, w') →
      a.f.st = .connected ∧ ∃ msgs, authRun s v f msgs = .ok a
  | 0, buf, f, w, a, w', h => by
    obtain ⟨e, he⟩ := clientAbort_error (α := AuthFlight) 10 "server flight too long" w
    simp only [flightLoop] at h; rw [he] at h; cases h
  | n + 1, buf, f, w, a, w', h => by
    have abort : ∀ (b : Nat) (m : String) (x : World), run (clientAbort b m : Prog AuthFlight) x ≠ (.ok a, w') :=
      fun b m x hh => by obtain ⟨e, he⟩ := clientAbort_error (α := AuthFlight) b m x; rw [he] at hh; cases hh
    have fail : ∀ (m : String) (x : World), run (failConn none m : Prog AuthFlight) x ≠ (.ok a, w') :=
      fun m x hh => by rw [failConn_run] at hh; cases hh
    simp only [flightLoop] at h
    split at h
    · rename_i hc
      split at h
      · exact absurd h (abort _ _ _)
      · simp only [run_pure, Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨hc, [], rfl⟩
    · split at h
      · rename_i ty body rest _
        split at h
        · rename_i f' ha
          obtain ⟨hc', msgs, hm⟩ := flightLoop_auth n rest f' w a w' h
          exact ⟨hc', (ty, body) :: msgs, by simp only [authRun, ha, hm]⟩
        · exact absurd h (abort _ _ _)
      · obtain ⟨r, w1, hr, -, -⟩ := readRecord_frame ms (some dl) recvFuel w
        rw [run_bind_ok hr] at h
        split at h
        · exact absurd h (abort _ _ _)
        · exact absurd h (fail _ _)
        · split at h
          · exact absurd h (abort _ _ _)
          · exact flightLoop_auth n _ _ _ a w' h
        · exact absurd h (fail _ _)
        · simp only [run_getSt_bind] at h
          split at h
          · exact absurd h (abort _ _ _)
          · simp only [run_setSt_bind] at h
            split at h
            · exact flightLoop_auth n _ _ _ a w' h
            · split at h
              · exact absurd h (fail _ _)
              · exact absurd h (abort _ _ _)
        · exact absurd h (abort _ _ _)
        · exact absurd h (fail _ _)

/-! ## Client: a successful handshake went through `clientKeys` and a verified flight -/

theorem clientKeys_eq (host : String) (roots : List X509.Cert) (ins : Bool) (g : Nat)
    (so : ByteArray → Option ByteArray) (tr : ByteArray) (sc : Bool) (sh : ServerHello) (shb shared : ByteArray)
    (hsh : so sh.keyShare = some shared) :
    clientKeys host roots ins ms dl g so tr sc sh shb =
      ((if !sc then emit ccsRecord else Pure.pure ()) >>= fun _ =>
        modifySt (fun s => { s with rd := Dir.ofSecret (handshakeSecrets shared (tr ++ hsMsg 2 shb)).serverHs (suiteKeyLen sh.cipherSuite),
                                    wr := some (Dir.ofSecret (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs (suiteKeyLen sh.cipherSuite)) }) >>= fun _ =>
        clock >>= fun now =>
        flightLoop ms dl (handshakeSecrets shared (tr ++ hsMsg 2 shb)).serverHs
          (if ins then none else some (fun certs => X509.validate roots certs host (now / 1000)))
          hsFuel .empty { f := { transcript := tr ++ hsMsg 2 shb } } >>= fun a =>
        sendSealed 22 (clientFinalFlight (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs a) >>= fun _ =>
        modifySt (fun s => { s with
          rd := Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master a.f.transcript).2 (suiteKeyLen sh.cipherSuite),
          wr := some (Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master a.f.transcript).1 (suiteKeyLen sh.cipherSuite)) }) >>= fun _ =>
        Pure.pure { certs := a.f.certs, leaf := a.f.leaf, group := g, suite := sh.cipherSuite }) := by
  unfold clientKeys
  split
  · rename_i hn; rw [hsh] at hn; cases hn
  · rename_i s2 hs2
    rw [hsh] at hs2; cases hs2
    cases sc <;> rfl

/-- `clientKeys` returns only after `flightLoop` returned a verified flight: the `ClientInfo` is
made of that flight's certificates and leaf. -/
theorem clientKeys_auth (host : String) (roots : List X509.Cert) (ins : Bool) (g : Nat)
    (so : ByteArray → Option ByteArray) (tr : ByteArray) (sc : Bool) (sh : ServerHello) (shb : ByteArray)
    (w w' : World) (info : ClientInfo)
    (h : run (clientKeys host roots ins ms dl g so tr sc sh shb) w = (.ok info, w')) :
    ∃ shared t msgs a, so sh.keyShare = some shared ∧
      authRun (handshakeSecrets shared (tr ++ hsMsg 2 shb)).serverHs
        (if ins then none else some (fun certs => X509.validate roots certs host (t / 1000)))
        { f := { transcript := tr ++ hsMsg 2 shb } } msgs = .ok a ∧ a.f.st = .connected ∧
      info.certs = a.f.certs ∧ info.leaf = a.f.leaf ∧ info.suite = sh.cipherSuite := by
  cases hk : so sh.keyShare with
  | none =>
    unfold clientKeys at h; rw [hk] at h
    obtain ⟨e, he⟩ := clientAbort_error (α := ClientInfo) 47 "invalid server key share" w
    rw [he] at h; cases h
  | some shared =>
    rw [clientKeys_eq ms dl host roots ins g so tr sc sh shb shared hk] at h
    have hc : ∃ wc : World, run (if !sc then emit ccsRecord else Pure.pure ()) w = (.ok (), wc) := by
      cases sc <;> exact ⟨_, rfl⟩
    obtain ⟨wc, hc1⟩ := hc
    rw [run_bind_ok hc1, run_modifySt_bind, run_clock_bind, run_bind] at h
    split at h
    · rename_i a w2 hfl
      obtain ⟨hcon, msgs, hm⟩ := flightLoop_auth ms dl _ _ _ _ _ _ _ _ hfl
      rw [run_bind] at h
      split at h
      · simp only [run_modifySt_bind, run_pure, Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨shared, _, msgs, a, rfl, hm, hcon, rfl, rfl, rfl⟩
      · cases h
    · cases h

theorem clientRetry_keys (host : String) (roots : List X509.Cert) (ins : Bool) (random sid ch : ByteArray)
    (share : ByteArray × (ByteArray → Option ByteArray)) (sh1 : ServerHello) (body1 : ByteArray)
    (g : Nat) (cookie : Option ByteArray) (su : List Nat) (w w' : World) (info : ClientInfo)
    (h : run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) w = (.ok info, w')) :
    ∃ g' so tr sc sh shb w1, run (clientKeys host roots ins ms dl g' so tr sc sh shb) w1 = (.ok info, w') := by
  unfold clientRetry at h
  dsimp only at h
  split at h
  all_goals
    repeat (obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h; try dsimp only at h)
    split at h
    · exact ⟨_, _, _, _, _, _, _, h⟩
    · obtain ⟨e, he⟩ := clientAbort_error (α := ClientInfo) _ "ServerHello after HelloRetryRequest rejected" _
      rw [he] at h; cases h
    · obtain ⟨e, he⟩ := clientAbort_error (α := ClientInfo) 10 "second HelloRetryRequest" _
      rw [he] at h; cases h

theorem clientHello1_keys (host : String) (roots : List X509.Cert) (ins : Bool) (random sid : ByteArray)
    (share : ByteArray × (ByteArray → Option ByteArray)) (su : List Nat) (w w' : World) (info : ClientInfo)
    (h : run (clientHello1 host roots ins ms dl random sid share su) w = (.ok info, w')) :
    ∃ g' so tr sc sh shb w1, run (clientKeys host roots ins ms dl g' so tr sc sh shb) w1 = (.ok info, w') := by
  unfold clientHello1 at h
  simp only [run_emit_bind] at h
  rw [run_bind] at h
  split at h
  · rename_i q w2 _
    obtain ⟨sh1, body1⟩ := q
    dsimp only at h
    split at h
    · obtain ⟨e, he⟩ := clientAbort_error (α := ClientInfo) _ "ServerHello rejected" w2
      rw [he] at h; cases h
    · exact ⟨_, _, _, _, _, _, _, h⟩
    · exact clientRetry_keys ms dl host roots ins _ _ _ _ _ _ _ _ su _ _ _ h
  · cases h

end client

/-- **A successful client handshake has checked the server's whole flight.** If `clientConnect`
(what `connect` runs) returns `info`, then `authStep` was run over the server's encrypted flight,
from the transcript through the ServerHello, until `connected` (the server Finished verified),
with the chain check `X509.validate roots · host t` unless `insecure`; `info`'s certificates and
leaf are that flight's. -/
theorem clientConnect_auth (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat)
    (su : List Nat) (w w' : World) (info : ClientInfo)
    (h : run (clientConnect host roots ins ms total su) w = (.ok info, w')) :
    ∃ shs tr t msgs a,
      authRun shs (if ins then none else some (fun certs => X509.validate roots certs host (t / 1000)))
        { f := { transcript := tr } } msgs = .ok a ∧ a.f.st = .connected ∧
      info.certs = a.f.certs ∧ info.leaf = a.f.leaf := by
  rw [clientConnect_eq] at h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h
  rw [clientStart_eq] at h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok h
  obtain ⟨g', so, tr, sc, sh, shb, w1, hk⟩ := clientHello1_keys ms _ host roots ins _ _ _ su _ _ _ h
  obtain ⟨shared, t, msgs, a, -, hm, hc, h1, h2, -⟩ := clientKeys_auth ms _ host roots ins g' so tr sc sh shb w1 w' info hk
  exact ⟨_, _, t, msgs, a, hm, hc, h1, h2⟩

/-! ## Programs that neither send nor draw -/

/-- No send and no random draw on any path. -/
inductive Quiet : Prog α → Prop
  | pure (a : α) : Quiet (.pure a)
  | fail (m : String) : Quiet (.fail m)
  | recv (ms k) : (∀ r, Quiet (k r)) → Quiet (.recv ms k)
  | now (k) : (∀ t, Quiet (k t)) → Quiet (.now k)
  | get (k) : (∀ s, Quiet (k s)) → Quiet (.get k)
  | set (s k) : Quiet k → Quiet (.set s k)

theorem Quiet.bind {p : Prog α} {f : α → Prog β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) :
    Quiet (p >>= f) := by
  show Quiet (p.bind f)
  induction hp with
  | pure a => exact hf a
  | fail => exact .fail _
  | recv ms k _ ih => exact .recv _ _ ih
  | now k _ ih => exact .now _ ih
  | get k _ ih => exact .get _ ih
  | set s k _ ih => exact .set _ _ ih

theorem Quiet.run_eq {p : Prog α} (h : Quiet p) (w : World) :
    (run p w).2.out = w.out ∧ (run p w).2.pos = w.pos ∧ (run p w).2.draws = w.draws := by
  induction h generalizing w with
  | pure => exact ⟨rfl, rfl, rfl⟩
  | fail => exact ⟨rfl, rfl, rfl⟩
  | recv ms k _ ih => exact ih _ _
  | now k _ ih => exact ih _ _
  | get k _ ih => exact ih _ _
  | set s k _ ih => exact ih _

theorem Quiet.frame {p : Prog α} (hq : Quiet p) {w w' : World} {r : Except String α}
    (h : run p w = (r, w')) : w'.out = w.out ∧ w'.pos = w.pos ∧ w'.draws = w.draws ∧ w'.tape = w.tape := by
  have q := hq.run_eq w
  have t := (run_frame p w).2.1
  rw [h] at q t
  exact ⟨q.1, q.2.1, q.2.2, t⟩

theorem quiet_getSt_bind {f : St → Prog β} (h : ∀ s, Quiet (f s)) : Quiet (getSt >>= f) := .get _ h
theorem quiet_setSt_bind {s} {f : Unit → Prog β} (h : Quiet (f ())) : Quiet (setSt s >>= f) := .set _ _ h
theorem quiet_modifySt_bind {g} {f : Unit → Prog β} (h : Quiet (f ())) : Quiet (modifySt g >>= f) :=
  .get _ fun _ => .set _ _ h
theorem quiet_pure_bind {a : α} {f : α → Prog β} (h : Quiet (f a)) : Quiet (Pure.pure a >>= f) := h
theorem quiet_pure {a : α} : Quiet (Pure.pure a : Prog α) := .pure _
theorem quiet_abort {m} : Quiet (abort m : Prog α) := .fail _
theorem quiet_setSt {s} : Quiet (setSt s) := .set _ _ (.pure _)
theorem quiet_recvBefore_bind (ms : Nat) (dl : Option Int) {f : Option (Option ByteArray) → Prog β}
    (hf : ∀ r, Quiet (f r)) : Quiet (recvBefore ms dl >>= f) := by
  cases dl with
  | none => exact .recv _ _ hf
  | some d =>
    refine Quiet.now _ fun t => ?_
    show Quiet (Prog.bind (if d ≤ t then Prog.pure none else recvBytes (min ms (d - t).toNat)) f)
    split
    · exact hf none
    · exact .recv _ _ hf

syntax "quiet_lemma" : tactic
macro_rules | `(tactic| quiet_lemma) => `(tactic| fail "no lemma")

syntax "quiet_step" : tactic
macro_rules | `(tactic| quiet_step) => `(tactic| first
  | with_reducible exact quiet_pure | with_reducible exact quiet_abort
  | with_reducible exact quiet_setSt
  | with_reducible exact Quiet.pure _ | with_reducible exact Quiet.fail _
  | with_reducible quiet_lemma
  | with_reducible apply quiet_getSt_bind | with_reducible apply quiet_setSt_bind
  | with_reducible apply quiet_modifySt_bind | with_reducible apply quiet_pure_bind
  | with_reducible apply quiet_recvBefore_bind
  | with_reducible apply Quiet.bind
  | intro _
  | split
  | dsimp only)

macro "quiet_tac" : tactic => `(tactic| repeat' quiet_step)

theorem readRecord_quiet (ms : Nat) (dl : Option Int) : ∀ n, Quiet (readRecord ms dl n)
  | 0 => .pure _
  | n + 1 => by
    have ih := readRecord_quiet ms dl n
    unfold readRecord; quiet_tac
    all_goals exact ih
macro_rules | `(tactic| quiet_lemma) => `(tactic| apply readRecord_quiet)

theorem readClientHello_quiet (ms : Nat) (c : Bool) : ∀ n hs, Quiet (readClientHello ms c n hs)
  | 0, hs => by unfold readClientHello; quiet_tac
  | n + 1, hs => by
    have ih := readClientHello_quiet ms c n
    unfold readClientHello; quiet_tac
    all_goals exact ih _
macro_rules | `(tactic| quiet_lemma) => `(tactic| apply readClientHello_quiet)

theorem readFirstHello_quiet (ms : Nat) (c : Bool) : Quiet (readFirstHello ms c) := by
  unfold readFirstHello; quiet_tac

theorem finishedLoop_quiet (chs tr : ByteArray) (e : Bool) (ms : Nat) :
    ∀ n cbuf sk, Quiet (finishedLoop chs tr e ms n cbuf sk)
  | 0, _, _ => by unfold finishedLoop; quiet_tac
  | n + 1, cbuf, sk => by
    have ih := finishedLoop_quiet chs tr e ms n
    unfold finishedLoop; quiet_tac
    all_goals exact ih _ _

/-! ## Server: `readClientHello`, `readFirstHello` -/

section server
variable (ms : Nat)

theorem readClientHello_ccs (c : Bool) (r : Nat) (hs h b : ByteArray) (w w1 : World)
    (hb : parseHs hs = none) (hr : run (readRecord ms none recvFuel) w = (.ok (.record 20 h b), w1)) :
    (c = false → ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some 10, m)), w1)) ∧
    (c = true → checkHsCCS (hs.size != 0) b = none →
      run (readClientHello ms c (r + 1) hs) w = run (readClientHello ms c r hs) w1) ∧
    (c = true → ∀ a, checkHsCCS (hs.size != 0) b = some a →
      ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some a, m)), w1)) := by
  refine ⟨fun hc => ?_, fun hc hk => ?_, fun hc a hk => ?_⟩
  all_goals rw [readClientHello]; simp only [hb]; rw [run_bind, hr]; subst hc
  · exact ⟨_, rfl⟩
  · simp only [hk]; rfl
  · simp only [hk]; exact ⟨_, rfl⟩

theorem readClientHello_alert (c : Bool) (r : Nat) (hs h b : ByteArray) (w w1 : World)
    (hb : parseHs hs = none) (hr : run (readRecord ms none recvFuel) w = (.ok (.record 21 h b), w1)) :
    ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (none, m)), w1) := by
  rw [readClientHello]; simp only [hb]; rw [run_bind, hr]; exact ⟨_, rfl⟩

theorem readClientHello_other (c : Bool) (r : Nat) (hs : ByteArray) (t : Nat) (h b : ByteArray)
    (w w1 : World) (hb : parseHs hs = none) (h20 : t ≠ 20) (h21 : t ≠ 21) (h22 : t ≠ 22)
    (hr : run (readRecord ms none recvFuel) w = (.ok (.record t h b), w1)) :
    ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some 10, m)), w1) := by
  rw [readClientHello]; simp only [hb]; rw [run_bind, hr]
  dsimp only
  split <;> (try (exfalso; simp_all; done))
  exact ⟨_, rfl⟩

/-- The first message must be a ClientHello that ends its record (`checkFirstMessage`) and parse. -/
theorem readFirstHello_checks (c : Bool) (ty : Nat) (chBody rest : ByteArray) (w w1 : World)
    (hr : run (readClientHello ms c 64 .empty) w = (.ok (.ok (ty, chBody, rest)), w1)) :
    (∀ a, checkFirstMessage ty rest = some a →
      ∃ m, run (readFirstHello ms c) w = (.ok (.error (some a, m)), w1)) ∧
    (checkFirstMessage ty rest = none → ∀ e, Parser.run parseClientHello chBody = .error e →
      ∃ m, run (readFirstHello ms c) w = (.ok (.error (some 50, m)), w1)) ∧
    (checkFirstMessage ty rest = none → ∀ ch, Parser.run parseClientHello chBody = .ok ch →
      run (readFirstHello ms c) w = (.ok (.ok (chBody, ch)), w1)) := by
  refine ⟨fun a ha => ?_, fun ha e he => ?_, fun ha ch he => ?_⟩
  all_goals simp only [readFirstHello]; rw [run_bind, hr]; dsimp only
  · simp only [ha]; exact ⟨_, rfl⟩
  · simp only [ha, he]; exact ⟨_, rfl⟩
  · simp only [ha, he]; rfl

/-! ## Server: `finishedLoop` (waiting for the client Finished) -/

variable (chs tr : ByteArray) (eo : Bool)

theorem finishedLoop_ccs (n : Nat) (cbuf : ByteArray) (sk : Nat) (h b : ByteArray) (w w1 : World)
    (hb : parseHs cbuf = none) (hr : run (readRecord ms none recvFuel) w = (.ok (.record 20 h b), w1)) :
    (checkHsCCS (cbuf.size != 0) b = none →
      run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = run (finishedLoop chs tr eo ms n cbuf sk) w1) ∧
    (∀ a, checkHsCCS (cbuf.size != 0) b = some a →
      ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some a, m)), w1)) := by
  refine ⟨fun hk => ?_, fun a hk => ?_⟩
  all_goals simp only [finishedLoop, hb]; rw [run_bind, hr]; dsimp only; simp only [hk]
  all_goals first | rfl | exact ⟨_, rfl⟩

theorem finishedLoop_alert (n : Nat) (cbuf : ByteArray) (sk : Nat) (h b : ByteArray) (w w1 : World)
    (hb : parseHs cbuf = none) (hr : run (readRecord ms none recvFuel) w = (.ok (.record 21 h b), w1)) :
    ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (none, m)), w1) := by
  simp only [finishedLoop, hb]; rw [run_bind, hr]; exact ⟨_, rfl⟩

theorem finishedLoop_protected (n : Nat) (cbuf : ByteArray) (sk : Nat) (hdr body c : ByteArray)
    (ity : UInt8) (rd' : Dir) (w w1 : World) (hb : parseHs cbuf = none)
    (hr : run (readRecord ms none recvFuel) w = (.ok (.record 23 hdr body), w1))
    (ho : w1.st.rd.open hdr body = .ok ((c, ity), rd')) :
    (ity = 22 → run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w =
      run (finishedLoop chs tr eo ms n (cbuf ++ c) sk) { w1 with st := { w1.st with rd := rd' } }) ∧
    (ity = 21 → ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w =
      (.ok (some (none, m)), { w1 with st := { w1.st with rd := rd' } })) ∧
    (ity ≠ 22 → ity ≠ 21 → ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w =
      (.ok (some (some 10, m)), { w1 with st := { w1.st with rd := rd' } })) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  all_goals simp only [finishedLoop, hb]; rw [run_bind, hr]; dsimp only
  all_goals simp only [run_getSt_bind, ho, run_setSt_bind]
  · simp [h1]
  · subst h1; exact ⟨_, rfl⟩
  · simp only [h1, h2, ↓reduceIte]; exact ⟨_, rfl⟩

theorem finishedLoop_other (n : Nat) (cbuf : ByteArray) (sk : Nat) (t : Nat) (h b : ByteArray)
    (w w1 : World) (hb : parseHs cbuf = none) (h20 : t ≠ 20) (h21 : t ≠ 21) (h23 : t ≠ 23)
    (hr : run (readRecord ms none recvFuel) w = (.ok (.record t h b), w1)) :
    ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some 10, m)), w1) := by
  simp only [finishedLoop, hb]; rw [run_bind, hr]
  dsimp only
  split <;> (try (exfalso; simp_all; done))
  exact ⟨_, rfl⟩

/-- A complete message: it must be the client Finished, correct, ending its record
(`checkClientFinished`); otherwise its alert. -/
theorem finishedLoop_msg (n : Nat) (cbuf : ByteArray) (sk : Nat) (ty : Nat) (body rest : ByteArray)
    (w : World) (hb : parseHs cbuf = some (ty, body, rest)) :
    (∀ a, checkClientFinished chs tr ty body rest = some a →
      ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some a, m)), w)) ∧
    (checkClientFinished chs tr ty body rest = none →
      run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok none, w)) := by
  refine ⟨fun a ha => ?_, fun ha => ?_⟩
  · simp only [finishedLoop, hb, ha]; exact ⟨_, rfl⟩
  · simp only [finishedLoop, hb, ha]; rfl

/-- `finishedLoop` reports success only for a message `checkClientFinished` accepts. -/
theorem finishedLoop_none : ∀ (n : Nat) (cbuf : ByteArray) (sk : Nat) (w w' : World),
    run (finishedLoop chs tr eo ms n cbuf sk) w = (.ok none, w') →
      ∃ ty body rest, checkClientFinished chs tr ty body rest = none
  | 0, cbuf, sk, w, w', h => by simp [finishedLoop] at h
  | n + 1, cbuf, sk, w, w', h => by
    simp only [finishedLoop] at h
    split at h
    · split at h
      · simp at h
      · exact ⟨_, _, _, by assumption⟩
    · obtain ⟨r, w1, hr, -, -⟩ := readRecord_frame ms none recvFuel w
      rw [run_bind_ok hr] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · exact finishedLoop_none n _ _ _ _ h
      · simp at h
      · simp only [run_getSt_bind] at h
        split at h
        · split at h
          · exact finishedLoop_none n _ _ _ _ h
          · simp at h
        · simp only [run_setSt_bind] at h
          split at h
          · exact finishedLoop_none n _ _ _ _ h
          · split at h <;> simp at h
      · simp at h
      · simp at h

/-! ## Server: the shape of a successful handshake -/

theorem sFail_not_tls (a : Option Nat) (m : String) (w w' : World) (n : Option String) (al : Bool) (su : Nat) :
    run (sFail a m) w ≠ (.ok (.tls n al su), w') := by
  rw [sFail_run]; simp

/-- `serverFinish` (ServerHello, CCS, sealed flight, client Finished, application keys) when the
handshake succeeds. -/
theorem serverFinish_tls (ident : Identity) (ch : ClientHello) (pre : ByteArray) (c : Bool) (g : Nat)
    (pub shared : ByteArray) (alpn : Bool) (su : Nat) (w w' : World) (n : Option String) (al : Bool) (su' : Nat)
    (h : run (serverFinish ident ms ch pre c g pub shared alpn su) w = (.ok (.tls n al su'), w')) :
    ∃ (sh : ByteArray) (secrets : HsSecrets) (flight tr sealed : ByteArray) (d' : Dir),
      sh = serverHello (seg w.tape w.pos 32) ch.sessionId g pub su ∧
      secrets = handshakeSecrets shared (pre ++ sh) ∧
      serverFlight secrets (pre ++ sh) ident.chain ident.key alpn (seg w.tape (w.pos + 32) 32) =
        some (flight, tr) ∧
      Dir.sendStep 22 flight (Dir.ofSecret secrets.serverHs (suiteKeyLen su)) = (some sealed, d') ∧
      w'.out = w.out ++ [shSend c sh sealed] ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets secrets.master tr).2 (suiteKeyLen su)) ∧
      w'.st.rd = Dir.ofSecret (appSecrets secrets.master tr).1 (suiteKeyLen su) ∧
      (∃ ty body rest, checkClientFinished secrets.clientHs tr ty body rest = none) ∧
      (w.pos, 32) ∈ w'.draws ∧ w'.tape = w.tape ∧ su' = su := by
  simp only [serverFinish, run_draw_bind] at h
  split at h
  · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
  · rename_i flight tr hfl
    split at h
    · rename_i sealed d' hss
      obtain ⟨_, w3, h3, h⟩ := run_bind_eq_ok h
      obtain ⟨_, w4, h4, h⟩ := run_bind_eq_ok h
      obtain ⟨fr, w5, h5, h⟩ := run_bind_eq_ok h
      simp only [run_modifySt, Prod.mk.injEq] at h3
      simp only [run_emit, Prod.mk.injEq] at h4
      obtain ⟨-, rfl⟩ := h3
      obtain ⟨-, rfl⟩ := h4
      have q := (finishedLoop_quiet _ _ _ ms 256 ByteArray.empty 0).frame h5
      cases fr with
      | some p =>
        obtain ⟨a, msg⟩ := p
        exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
      | none =>
        have hfin := finishedLoop_none ms _ _ _ 256 _ _ _ _ h5
        simp only [run_modifySt_bind, run_pure, Prod.mk.injEq, Except.ok.injEq, AcceptResult.tls.injEq] at h
        obtain ⟨⟨-, -, rfl⟩, rfl⟩ := h
        refine ⟨_, _, flight, tr, sealed, d', rfl, rfl, hfl, hss, ?_, rfl, rfl, hfin, ?_, ?_, rfl⟩
        · simp [q.1]
        · simp [q.2.2.1]
        · simpa using q.2.2.2
    · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)

theorem serverKeys_tls (ident : Identity) (ch : ClientHello) (pre : ByteArray) (c : Bool) (g : Nat)
    (peer : ByteArray) (alpn : Bool) (su : Nat) (w w' : World) (n : Option String) (al : Bool) (su' : Nat)
    (h : run (serverKeys ident ms ch pre c g peer alpn su) w = (.ok (.tls n al su'), w')) :
    ∃ shared, (keyShare g (seg w.tape w.pos 32)).2 peer = some shared ∧
      run (serverFinish ident ms ch pre c g (keyShare g (seg w.tape w.pos 32)).1 shared alpn su)
        { w with pos := w.pos + 32, draws := w.draws ++ [(w.pos, 32)] } = (.ok (.tls n al su'), w') := by
  simp only [serverKeys, run_draw_bind] at h
  split at h
  · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
  · exact ⟨_, by assumption, h⟩

/-- The ServerHello, the sealed flight and the keys of a successful `serverKeys`, from the world it
starts in. -/
theorem serverKeys_shape (ident : Identity) (ch : ClientHello) (pre : ByteArray) (c : Bool) (g : Nat)
    (peer : ByteArray) (alpn : Bool) (su : Nat) (w w' : World) (n : Option String) (al : Bool) (su' : Nat)
    (h : run (serverKeys ident ms ch pre c g peer alpn su) w = (.ok (.tls n al su'), w')) :
    ∃ (p : Nat) (pub shared sh : ByteArray) (secrets : HsSecrets) (flight tr sealed : ByteArray) (d' : Dir),
      sh = serverHello (seg w.tape p 32) ch.sessionId g pub su ∧
      secrets = handshakeSecrets shared (pre ++ sh) ∧
      serverFlight secrets (pre ++ sh) ident.chain ident.key alpn (seg w.tape (p + 32) 32) =
        some (flight, tr) ∧
      Dir.sendStep 22 flight (Dir.ofSecret secrets.serverHs (suiteKeyLen su)) = (some sealed, d') ∧
      w'.out = w.out ++ [shSend c sh sealed] ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets secrets.master tr).2 (suiteKeyLen su)) ∧
      w'.st.rd = Dir.ofSecret (appSecrets secrets.master tr).1 (suiteKeyLen su) ∧
      (∃ ty body rest, checkClientFinished secrets.clientHs tr ty body rest = none) ∧
      (p, 32) ∈ w'.draws ∧ w'.tape = w.tape ∧ su' = su := by
  obtain ⟨shared, -, hf⟩ := serverKeys_tls ms ident ch pre c g peer alpn su w w' n al su' h
  obtain ⟨sh, secrets, flight, tr, sealed, d', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    serverFinish_tls ms ident ch pre c g _ shared alpn su _ w' n al su' hf
  exact ⟨w.pos + 32, _, shared, sh, secrets, flight, tr, sealed, d', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem serverRetry_tls (ident : Identity) (b1 : ByteArray) (ch1 : ClientHello) (g su : Nat) (w w' : World)
    (n : Option String) (al : Bool) (su' : Nat)
    (h : run (serverRetry ident ms b1 ch1 g su) w = (.ok (.tls n al su'), w')) :
    ∃ b2 ch2 w2 group peer sc alpn,
      run (readFirstHello ms true)
        { w with out := w.out ++ [hrrSend (helloRetryRequest ch1.sessionId g su)] } = (.ok (.ok (b2, ch2)), w2) ∧
      checkSecondHello ch1 ch2 = none ∧ serverChoice2 ch2 g ident.key.scheme = .accept group peer sc alpn ∧
      checkRetrySuite su ch2 = none ∧
      run (serverKeys ident ms ch2 (messageHash (hsMsg 1 b1) ++ helloRetryRequest ch1.sessionId g su ++
        hsMsg 1 b2) true group peer alpn su) w2 = (.ok (.tls n al su'), w') := by
  simp only [serverRetry, run_emit_bind] at h
  obtain ⟨r, w2, h2, h⟩ := run_bind_eq_ok h
  rcases r with ⟨a, msg⟩ | ⟨b2, ch2⟩
  · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
  · dsimp only at h
    split at h
    · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
    · rename_i hc
      split at h
      · rename_i group peer sc alpn hch
        split at h
        · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
        · rename_i hrs
          exact ⟨b2, ch2, w2, group, peer, sc, alpn, h2, hc, hch, hrs, h⟩
      · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
      · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)

/-- **A successful server handshake** (`serverAccept` returns `.tls`): the server sent, in order,
at most one HelloRetryRequest with the compatibility CCS (`hrrSend`), then the ServerHello with
the CCS unless already sent and the flight `serverFlight` built sealed under the server handshake
key (`shSend`), and nothing else; the ServerHello random is a 32-byte segment of the random tape
drawn during the handshake; the server accepted a client Finished (`checkClientFinished`) and only
then installed the application keys. -/
theorem serverAccept_shape (pick : Option String → List Identity) (w w' : World) (n : Option String)
    (al : Bool) (su : Nat) (h : run (serverAccept pick ms) w = (.ok (.tls n al su), w')) :
    ∃ (pre sid : ByteArray) (c : Bool) (hrr : List ByteArray) (g p : Nat) (pub shared sh : ByteArray)
      (secrets : HsSecrets) (ident : Identity) (alpn : Bool) (flight tr sealed : ByteArray) (d' : Dir),
      ((c = false ∧ hrr = []) ∨ (c = true ∧ ∃ sid' g', hrr = [hrrSend (helloRetryRequest sid' g' su)])) ∧
      sh = serverHello (seg w.tape p 32) sid g pub su ∧
      secrets = handshakeSecrets shared (pre ++ sh) ∧
      serverFlight secrets (pre ++ sh) ident.chain ident.key alpn (seg w.tape (p + 32) 32) =
        some (flight, tr) ∧
      Dir.sendStep 22 flight (Dir.ofSecret secrets.serverHs (suiteKeyLen su)) = (some sealed, d') ∧
      w'.out = w.out ++ hrr ++ [shSend c sh sealed] ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets secrets.master tr).2 (suiteKeyLen su)) ∧
      w'.st.rd = Dir.ofSecret (appSecrets secrets.master tr).1 (suiteKeyLen su) ∧
      (∃ ty body rest, checkClientFinished secrets.clientHs tr ty body rest = none) ∧
      (p, 32) ∈ w'.draws := by
  simp only [serverAccept, run_setSt_bind, run_recvBytes_bind] at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [run_modifySt_bind] at h
        obtain ⟨r, w2, h2, h⟩ := run_bind_eq_ok h
        have q2 := (readFirstHello_quiet ms false).frame h2
        have t2 := q2.2.2.2
        rcases r with ⟨a, msg⟩ | ⟨b1, ch1⟩
        · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
        · dsimp only at h
          split at h
          · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
          · split at h
            · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
            · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
            · rename_i ident _ group peer _ alpn _
              split at h
              · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
              · obtain ⟨p, pub, shared, sh, secrets, flight, tr, sealed, d', h1, h2', h3, h4, h5, h6, h7, h8, h9,
                  h10, rfl⟩ := serverKeys_shape ms _ _ _ _ _ _ _ _ _ _ _ _ _ h
                refine ⟨_, ch1.sessionId, false, [], group, p, pub, shared, sh, secrets, ident, alpn, flight, tr, sealed, d',
                  .inl ⟨rfl, rfl⟩, ?_, h2', ?_, h4, ?_, h6, h7, h8, h9⟩
                · rw [h1, t2]
                · rw [t2] at h3; exact h3
                · rw [h5, q2.1]; simp
            · rename_i ident _ g _
              split at h
              · exact absurd h (sFail_not_tls _ _ _ _ _ _ _)
              · rename_i suite _
                obtain ⟨b2, ch2, w3, group, peer, sc, alpn, h3, -, -, -, hk⟩ :=
                  serverRetry_tls ms _ _ _ _ _ _ _ _ _ _ h
                have q3 := (readFirstHello_quiet ms true).frame h3
                have t3 := q3.2.2.2
                obtain ⟨p, pub, shared, sh, secrets, flight, tr, sealed, d', h1, h2', h3', h4, h5, h6, h7, h8, h9,
                  h10, rfl⟩ := serverKeys_shape ms _ _ _ _ _ _ _ _ _ _ _ _ _ hk
                refine ⟨_, ch2.sessionId, true, [hrrSend (helloRetryRequest ch1.sessionId g su)], group, p, pub,
                  shared, sh, secrets, ident, alpn, flight, tr, sealed, d', .inr ⟨rfl, _, g, rfl⟩, ?_, h2', ?_, h4, ?_, h6, h7,
                  h8, h9⟩
                · rw [h1, t3, t2]
                · rw [t3, t2] at h3'; exact h3'
                · rw [h5, q3.1, q2.1]; try simp
  · simp at h

/-! ## Server: reader failures are answered with the reader's alert (`sFail`) -/

/-- The world after `serverAccept`'s first receive returned `first`, a handshake record start:
fresh state with `first` in the receive buffer. -/
def afterFirstRecv (w : World) (ms : Nat) (first : ByteArray) : World :=
  { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms], st := ({ rbuf := first } : St) }

/-- After the first receive (a TLS handshake record), what `readFirstHello` gives decides:
an error is `sFail` with its alert; otherwise no identity for the name is `sFail 112`, an alert
`serverDecide` chooses is sent. -/
theorem serverAccept_first (pick : Option String → List Identity) (w : World) (first : ByteArray)
    (hi : (recvOf w.input).1 = some (some first)) (hne : first.size ≠ 0)
    (hh : isHandshakeStart first = true) (w2 : World) :
    (∀ a m, run (readFirstHello ms false) (afterFirstRecv w ms first) = (.ok (.error (a, m)), w2) →
      run (serverAccept pick ms) w = run (sFail a m) w2) ∧
    (∀ b ch, run (readFirstHello ms false) (afterFirstRecv w ms first) = (.ok (.ok (b, ch)), w2) →
      (pick ch.serverName = [] → ∃ m, run (serverAccept pick ms) w = run (sFail (some 112) m) w2) ∧
      (pick ch.serverName ≠ [] → ∀ x code, serverDecide ch ((pick ch.serverName).filterMap fun i => (idInfoOf i.key.scheme i.chain).map (i, ·)) =
          (x, .alert code) →
        ∃ m, run (serverAccept pick ms) w = run (sFail (some code) m) w2)) := by
  have hb : ¬ first.size = 0 := hne
  refine ⟨fun a m hr => ?_, fun b ch hr => ⟨fun he => ?_, fun hne' x code hd => ?_⟩⟩
  all_goals
    simp only [serverAccept, run_setSt_bind, run_recvBytes_bind, hi, hb, hh, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true, run_modifySt_bind]
    rw [run_bind]
    erw [hr]
  all_goals try dsimp only
  · simp only [he, List.isEmpty_nil, ↓reduceIte]; exact ⟨_, rfl⟩
  · split
    · rename_i hemp; exact absurd (List.isEmpty_iff.mp hemp) hne'
    · simp only [hd]; exact ⟨_, rfl⟩

/-- After the HelloRetryRequest: an error reading the second ClientHello, a second ClientHello
that changed what the identity choice used (`checkSecondHello`), an alert of `serverChoice2`, or
a different cipher suite (`checkRetrySuite`) is `sFail` with that alert. -/
theorem serverRetry_second (ident : Identity) (b1 : ByteArray) (ch1 : ClientHello) (g su : Nat) (w w2 : World) :
    (∀ a m, run (readFirstHello ms true)
        { w with out := w.out ++ [hrrSend (helloRetryRequest ch1.sessionId g su)] } = (.ok (.error (a, m)), w2) →
      run (serverRetry ident ms b1 ch1 g su) w = run (sFail a m) w2) ∧
    (∀ b ch, run (readFirstHello ms true)
        { w with out := w.out ++ [hrrSend (helloRetryRequest ch1.sessionId g su)] } = (.ok (.ok (b, ch)), w2) →
      (∀ a, checkSecondHello ch1 ch = some a → ∃ m, run (serverRetry ident ms b1 ch1 g su) w = run (sFail (some a) m) w2) ∧
      (checkSecondHello ch1 ch = none → ∀ code, serverChoice2 ch g ident.key.scheme = .alert code →
        ∃ m, run (serverRetry ident ms b1 ch1 g su) w = run (sFail (some code) m) w2) ∧
      (checkSecondHello ch1 ch = none → ∀ group peer sc alpn,
        serverChoice2 ch g ident.key.scheme = .accept group peer sc alpn → ∀ a, checkRetrySuite su ch = some a →
        ∃ m, run (serverRetry ident ms b1 ch1 g su) w = run (sFail (some a) m) w2)) := by
  refine ⟨fun a m hr => ?_, fun b ch hr => ⟨fun a ha => ?_, fun hc code hd => ?_, fun hc group peer sc alpn hd a ha => ?_⟩⟩
  · simp only [serverRetry, run_emit_bind]; rw [run_bind, hr]
  · simp only [serverRetry, run_emit_bind]; rw [run_bind, hr]; dsimp only; simp only [ha]; exact ⟨_, rfl⟩
  · simp only [serverRetry, run_emit_bind]; rw [run_bind, hr]; dsimp only; simp only [hc, hd]; exact ⟨_, rfl⟩
  · simp only [serverRetry, run_emit_bind]; rw [run_bind, hr]; dsimp only; simp only [hc, hd, ha]
    exact ⟨_, rfl⟩

end server

/-! ## After the handshake: `readLoop` acts on `readOutcome (readStep …)` -/

section read
variable (t : Bool) (ms : Nat) (dl : Option Int)

/-- One record read after the handshake, on a connection that has neither failed nor seen
close_notify: it is classified by `readStep` with the stored receiving direction and the
"handshake message pending" flag (`hsbuf` non-empty), and a `fail` outcome fails the connection
with that outcome's alert. -/
theorem readLoop_fail (n : Nat) (ty : Nat) (hdr body : ByteArray) (w w1 : World)
    (hf : w.st.failed = false) (hc : w.st.closed = false)
    (hr : run (readRecord ms dl recvFuel) w = (.ok (.record ty hdr body), w1)) (msg : String) (al : Option Nat)
    (ho : readOutcome (readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (ty, hdr, body))) = .fail msg al) :
    run (readLoop t ms dl (n + 1)) w = (.error msg, (run (markFailed al) w1).2) := by
  simp only [readLoop, run_getSt_bind, hf, hc, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, hr]
  simp only [run_getSt_bind, ho, failConn_run]

/-- A handshake record after the handshake: its content is appended to `hsbuf` under the
direction `Dir.open` returned, and the complete post-handshake messages are handled
(`handlePost`) before the next record is read. -/
theorem readLoop_handshake (n : Nat) (ty : Nat) (hdr body c : ByteArray) (d' : Dir) (w w1 : World)
    (hf : w.st.failed = false) (hc : w.st.closed = false)
    (hr : run (readRecord ms dl recvFuel) w = (.ok (.record ty hdr body), w1))
    (ho : readOutcome (readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (ty, hdr, body))) = .handshake c d') :
    run (readLoop t ms dl (n + 1)) w =
      run (handlePost t (w1.st.hsbuf.size + c.size + 1) >>= fun _ => readLoop t ms dl n)
        { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } } := by
  simp only [readLoop, run_getSt_bind, hf, hc, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, hr]
  simp only [run_getSt_bind, ho, run_setSt_bind]

/-- `handlePost` changes the receiving direction only through a KeyUpdate message: a message
`postHandshake` ignores leaves it alone, a fatal one fails the connection without touching it
(`markFailed_fields`), and an incomplete buffer ends the step; a KeyUpdate goes to `onKeyUpdate`
(`handlePost_keyUpdate`), which switches it to `rd.next`. -/
theorem handlePost_step (k : Nat) (w : World) :
    (parseHs w.st.hsbuf = none → run (handlePost t (k + 1)) w = (.ok (), w)) ∧
    (∀ ty body rest, parseHs w.st.hsbuf = some (ty, body, rest) → postHandshake t ty body rest = .ignore →
      run (handlePost t (k + 1)) w = run (handlePost t k) { w with st := { w.st with hsbuf := rest } }) ∧
    (∀ ty body rest a, parseHs w.st.hsbuf = some (ty, body, rest) → postHandshake t ty body rest = .fatal a →
      ∃ m, run (handlePost t (k + 1)) w =
        (.error m, (run (markFailed (some a)) { w with st := { w.st with hsbuf := rest } }).2)) := by
  refine ⟨fun hp => ?_, fun ty body rest hp hk => ?_, fun ty body rest a hp hk => ?_⟩
  · simp only [handlePost, run_getSt_bind, hp]; rfl
  · simp only [handlePost, run_getSt_bind, hp, run_setSt_bind, hk]
  · simp only [handlePost, run_getSt_bind, hp, run_setSt_bind, hk, failConn_run]; exact ⟨_, rfl⟩

end read

/-! ## After a failure: nothing is received -/

/-- On a failed connection `readOp` (both sides' `Conn.read`) receives nothing: the input stream
and the receive log are unchanged. -/
theorem failed_no_recv (w : World) (hf : w.st.failed = true) (t : Bool) (ms : Nat) (total : Option Nat) :
    (run (readOp t ms total) w).2.input = w.input ∧ (run (readOp t ms total) w).2.recvs = w.recvs := by
  have hrl : ∀ dl (w' : World), w'.st = w.st →
      run (readLoop t ms dl readFuel) w' = (.error "TLS: connection failed", w') := by
    intro dl w' hw
    have hk : ∀ k, run (readLoop t ms dl (k + 1)) w' = (.error "TLS: connection failed", w') := by
      intro k; simp only [readLoop, run_getSt_bind, hw, hf, ite_true, run_abort]
    exact hk 1048575
  unfold readOp; split
  · rw [hrl none w rfl]; exact ⟨rfl, rfl⟩
  · simp only [run_clock_bind]; rw [hrl _ { w with ticks := w.ticks + 1 } rfl]; exact ⟨rfl, rfl⟩

end LeanTLS.Model
