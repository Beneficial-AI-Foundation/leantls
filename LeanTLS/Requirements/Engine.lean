import LeanTLS.Requirements
import LeanTLS.Requirements.Srv
import LeanTLS.Spec.IODispatch
/-!
# RFC 9846 requirements T69–T75: what the engine does with the decisions

`LeanTLS/Requirements.lean` and `Requirements/Srv.lean` prove the pure decisions (which alert a
message, record or state calls for). The theorems here prove, over the engine model
(`Model.run`, the interpreter both binaries call through `Prog.interp`, T28), that the
handshake readers, the server's `serverAccept` and the post-handshake `readLoop` act on those
decisions: a record or message the decision refuses ends the handshake with the decision's alert
(`AbortsWith a`: the run fails and the world is the one `markFailed (some a)` leaves, which sends
alert `a`, T33/T7b; on the server `sFail`), a compatibility change_cipher_spec is dropped, and a
successful handshake has exactly the proved shape.

Same conventions as `Requirements.lean`: each `T<n>` quotes the RFC sentences and says what is
proved and about which function. All proofs are kernel-checked; no `native_decide`, no `sorry`,
no new axioms.
-/

namespace LeanTLS.Requirements
open LeanTLS TLS13 Record Eng Model Server

/-! ## Helpers -/

/-- `checkHsCCS` with the "handshake message pending" flag `buf.size != 0`: `none` (drop) exactly
for a single byte 0x01 with nothing buffered, otherwise `unexpected_message`. -/
theorem checkHsCCS_buf (buf b : ByteArray) :
    (buf.size = 0 → b.size = 1 → byteAt b 0 = 1 → checkHsCCS (buf.size != 0) b = none) ∧
    (¬ (buf.size = 0 ∧ b.size = 1 ∧ byteAt b 0 = 1) → checkHsCCS (buf.size != 0) b = some 10) := by
  have h := T8_hs_ccs (buf.size != 0) b
  refine ⟨fun h0 h1 h2 => h.1.2 ⟨by simp [h0], h1, h2⟩, fun hn => ?_⟩
  rcases h.2 with h' | h'
  · exfalso
    obtain ⟨hp, h1, h2⟩ := h.1.1 h'
    exact hn ⟨by simpa using hp, h1, h2⟩
  · exact h'

/-- A message that is not the next one the client state machine expects (and is not a
CertificateRequest where one may come) is refused by `authStep` with `unexpected_message`. -/
theorem authStep_unexpected (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (a : AuthFlight) (ty : Nat) (b : ByteArray) (h : clientStep a.f.st ty = none) (h13 : ty ≠ 13) :
    ∃ m, authStep s v a ty b = .error (10, m) := by
  obtain ⟨m, hm⟩ := T15_unexpected s v a.f ty b h
  refine ⟨m, ?_⟩
  simp only [authStep, h13, false_and, ↓reduceIte, hm]

/-- The plaintext records `plainRecords ty ver body` (non-empty `body`) are records of type `ty`
and version `ver` whose fragments, in order, are exactly `body`. -/
def wireRecs (ty ver : Nat) : List ByteArray → ByteArray
  | [] => .empty
  | c :: cs => Model.wireRec ty ver c ++ wireRecs ty ver cs

/-- The concatenation of a list of byte strings. -/
def joinAll : List ByteArray → ByteArray
  | [] => .empty
  | c :: cs => c ++ joinAll cs

theorem plainRecords_go_frags (ty ver : Nat) (body : ByteArray) : ∀ (fuel off : Nat) (acc : ByteArray),
    body.size - off ≤ fuel * 16384 → off < body.size →
    ∃ cs : List ByteArray, plainRecords.go ty ver body fuel off acc = acc ++ wireRecs ty ver cs ∧
      joinAll cs = body.extract off body.size ∧ ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14
  | 0, off, acc, hf, ho => by omega
  | fuel + 1, off, acc, hf, ho => by
    have hm : maxPlaintextLen = 16384 := rfl
    have hs : (body.extract off (off + min maxPlaintextLen (body.size - off))).size =
        min maxPlaintextLen (body.size - off) := by
      simp only [ByteArray.size_extract]; rw [hm]; omega
    have hc : 0 < (body.extract off (off + min maxPlaintextLen (body.size - off))).size ∧
        (body.extract off (off + min maxPlaintextLen (body.size - off))).size ≤ 2 ^ 14 := by
      rw [hs, hm]; omega
    simp only [plainRecords.go]
    split
    · rename_i hge
      refine ⟨[body.extract off (off + min maxPlaintextLen (body.size - off))], ?_, ?_, ?_⟩
      · simp [wireRecs, Model.wireRec, hs, ByteArray.append_assoc]
      · simp only [joinAll, ByteArray.append_empty]
        congr 1; rw [hm] at hge ⊢; omega
      · intro c hc'; simp only [List.mem_singleton] at hc'; subst hc'; exact hc
    · rename_i hlt
      have hn : min maxPlaintextLen (body.size - off) = 16384 := by rw [hm] at hlt ⊢; omega
      obtain ⟨cs, h1, h2, h3⟩ := plainRecords_go_frags ty ver body fuel
        (off + min maxPlaintextLen (body.size - off))
        (acc ++ (u8 ty ++ be16 ver ++ be16 (min maxPlaintextLen (body.size - off)) ++
          body.extract off (off + min maxPlaintextLen (body.size - off))))
        (by rw [hn]; rw [Nat.add_mul] at hf; omega) (by omega)
      refine ⟨body.extract off (off + min maxPlaintextLen (body.size - off)) :: cs, ?_, ?_, ?_⟩
      · rw [h1]; simp [wireRecs, Model.wireRec, hs, ByteArray.append_assoc]
      · simp only [joinAll]; rw [h2]
        exact (ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega)).symm
      · intro c hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact hc
        · exact h3 c hc'

theorem plainRecords_frags (ty ver : Nat) (body : ByteArray) (hb : 0 < body.size) :
    ∃ cs : List ByteArray, plainRecords ty ver body = wireRecs ty ver cs ∧ joinAll cs = body ∧
      ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14 := by
  have hm : maxPlaintextLen = 16384 := rfl
  obtain ⟨cs, h1, h2, h3⟩ := plainRecords_go_frags ty ver body (body.size / maxPlaintextLen + 1) 0 .empty
    (by rw [hm]; omega) hb
  refine ⟨cs, ?_, ?_, h3⟩
  · simp only [plainRecords]; rw [h1]; simp
  · rw [h2]; exact ByteArray.extract_zero_size

theorem sealAll_go_frags (ty : UInt8) (data : ByteArray) : ∀ (fuel off : Nat) (d : Dir) (acc out : ByteArray)
    (d' : Dir), Dir.sealAll.go ty data fuel off d acc = some (out, d') →
    data.size - off ≤ fuel * 16384 → off < data.size →
    ∃ cs rs : List ByteArray, sealRun d (cs.map (ty, ·)) = some (rs, d') ∧ out = acc ++ joinAll rs ∧
      joinAll cs = data.extract off data.size
  | 0, off, d, acc, out, d', _, hf, ho => by omega
  | fuel + 1, off, d, acc, out, d', h, hf, ho => by
    simp only [Dir.sealAll.go] at h
    split at h
    · cases h
    · rename_i r d1 hs
      split at h
      · rename_i hge
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[data.extract off (off + min 16384 (data.size - off))], [r], ?_, ?_, ?_⟩
        · simp [sealRun, hs]
        · simp [joinAll]
        · simp only [joinAll, ByteArray.append_empty]; congr 1; omega
      · rename_i hlt
        obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_go_frags ty data fuel _ d1 _ out d' h (by omega) (by omega)
        refine ⟨data.extract off (off + min 16384 (data.size - off)) :: cs, r :: rs, ?_, ?_, ?_⟩
        · simp [sealRun, hs, h1]
        · rw [h2]; simp [joinAll, ByteArray.append_assoc]
        · simp only [joinAll]; rw [h3]
          exact (ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega)).symm

theorem sealAll_frags (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir)
    (h : d.sealAll ty data = some (out, d')) (hb : 0 < data.size) :
    ∃ cs rs : List ByteArray, sealRun d (cs.map (ty, ·)) = some (rs, d') ∧ out = joinAll rs ∧
      joinAll cs = data := by
  obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_go_frags ty data _ 0 d .empty out d' h (by omega) hb
  exact ⟨cs, rs, h1, by rw [h2]; simp, by rw [h3]; exact ByteArray.extract_zero_size⟩

/-- `readStep`'s new receiving direction (data or handshake content) keeps the keys and the
traffic secret: only the sequence number moves. -/
theorem readStep_keys (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)) (c : ByteArray)
    (d' : Dir) (h : readStep d p r = .data c d' ∨ readStep d p r = .handshake c d') :
    d'.keys = d.keys ∧ d'.secret = d.secret := by
  rcases r with _ | ⟨ty, hdr, body⟩
  · rcases h with h | h <;> cases h
  by_cases hty : ty ≠ 23
  · rcases h with h | h <;> simp [readStep, hty] at h
  have hty : ty = 23 := Decidable.of_not_not hty
  subst hty
  cases ho : d.open hdr body with
  | error a => rcases h with h | h <;> simp [readStep, ho] at h
  | ok x =>
    obtain ⟨⟨c', ity⟩, d1⟩ := x
    have k := T2_open d hdr body _ d1 ho
    revert k
    rcases h with h | h <;>
    · simp only [readStep, ne_eq, not_true_eq_false, ↓reduceIte, ho] at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; intro k; exact ⟨k.2.2.2.1, k.2.2.2.2⟩)

/-- A user_canceled (`readStep` → `.userCanceled d'`) keeps the receiving keys and secret. -/
theorem readStep_keys_uc (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)) (d' : Dir)
    (h : readStep d p r = .userCanceled d') :
    d'.keys = d.keys ∧ d'.secret = d.secret := by
  rcases r with _ | ⟨ty, hdr, body⟩
  · cases h
  by_cases hty : ty ≠ 23
  · simp [readStep, hty] at h
  have hty : ty = 23 := Decidable.of_not_not hty
  subst hty
  cases ho : d.open hdr body with
  | error a => simp [readStep, ho] at h
  | ok x =>
    obtain ⟨⟨c', ity⟩, d1⟩ := x
    have k := T2_open d hdr body _ d1 ho
    revert k
    simp only [readStep, ne_eq, not_true_eq_false, ↓reduceIte, ho] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; intro k; exact ⟨k.2.2.2.1, k.2.2.2.2⟩)

/-- `clientKeys` with a ServerHello key share the client cannot use (`sharedOf` refuses it, e.g. a
P-256 point not on the curve) aborts with `illegal_parameter`. -/
theorem clientKeys_bad_share (host : String) (roots : List X509.Cert) (ins : Bool) (ms : Nat) (dl : Int)
    (g : Nat) (so : ByteArray → Option ByteArray) (tr : ByteArray) (sc : Bool) (sh : ServerHello)
    (shb : ByteArray) (w : World) (hs : so sh.keyShare = none) :
    AbortsWith 47 w (run (clientKeys host roots ins ms dl g so tr sc sh shb) w) := by
  simp only [clientKeys, hs]
  exact clientAbort_aborts 47 _ w

/-- After the first ClientHello: a ServerHello `helloStep` refuses ends the handshake with its
alert. -/
theorem clientHello1_abort (host : String) (roots : List X509.Cert) (ins : Bool) (ms : Nat) (dl : Int)
    (random sid : ByteArray) (share : ByteArray × (ByteArray → Option ByteArray)) (su : List Nat)
    (w w1 : World) (sh1 : ServerHello) (body1 : ByteArray)
    (hr : run (readServerHello ms dl) { w with out := w.out ++
      [chRecord true (clientHello random sid (GROUP_X25519, share.1) host none su)] } = (.ok (sh1, body1), w1))
    (a : Nat) (ha : helloStep sid GROUP_X25519 none sh1 su = .abort a) :
    AbortsWith a w1 (run (clientHello1 host roots ins ms dl random sid share su) w) := by
  simp only [clientHello1, run_emit_bind]
  rw [run_bind, hr]
  simp only [ha]
  exact clientAbort_aborts a _ w1

/-- `serverKeys` with a client key share the server cannot use aborts with `illegal_parameter`. -/
theorem serverKeys_bad_share (ident : Identity) (ms : Nat) (ch : ClientHello) (pre : ByteArray) (c : Bool)
    (g : Nat) (peer : ByteArray) (alpn : Bool) (su : Nat) (w : World)
    (hs : (keyShare g (seg w.tape w.pos 32)).2 peer = none) :
    ∃ m, run (serverKeys ident ms ch pre c g peer alpn su) w =
      run (sFail (some 47) m) { w with pos := w.pos + 32, draws := w.draws ++ [(w.pos, 32)] } := by
  simp only [serverKeys, run_draw_bind, hs]
  exact ⟨_, rfl⟩

/-- The world after `serverFinish` drew the ServerHello random and the signature salt, stored the
sending direction `d'` and the receiving direction `rd`, and sent the ServerHello and flight. -/
def afterServerHello (w : World) (c : Bool) (sh sealed : ByteArray) (d' rd : Dir) : World :=
  { w with pos := w.pos + 32 + 32, draws := w.draws ++ [(w.pos, 32)] ++ [(w.pos + 32, 32)], out := w.out ++ [shSend c sh sealed], st := { w.st with wr := some d', rd := rd } }

/-- `serverFinish` after sending the ServerHello and its flight: when `finishedLoop` (waiting for
the client Finished) returns an alert decision, the handshake fails with that alert (`sFail`). -/
theorem serverFinish_fail (ident : Identity) (ms : Nat) (ch : ClientHello) (pre : ByteArray) (c : Bool) (g : Nat)
    (pub shared : ByteArray) (alpn : Bool) (su : Nat) (w : World) (flight tr sealed : ByteArray) (d' : Dir)
    (hfl : serverFlight (handshakeSecrets shared (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su))
      (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su) ident.chain ident.key alpn
      (seg w.tape (w.pos + 32) 32) = some (flight, tr))
    (hss : Dir.sendStep 22 flight (Dir.ofSecret (handshakeSecrets shared
      (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su)).serverHs (suiteKeyLen su)) = (some sealed, d')) :
    ∃ w4 : World, w4.out = w.out ++ [shSend c (serverHello (seg w.tape w.pos 32) ch.sessionId g pub su) sealed] ∧
      w4.st.rd = Dir.ofSecret (handshakeSecrets shared
        (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su)).clientHs (suiteKeyLen su) ∧
      ∀ a m w5, run (finishedLoop (handshakeSecrets shared
          (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su)).clientHs tr
          (ch.extTypes.contains 42) ms 256 .empty 0) w4 = (.ok (some (a, m)), w5) →
        run (serverFinish ident ms ch pre c g pub shared alpn su) w = run (sFail a m) w5 := by
  refine ⟨afterServerHello w c (serverHello (seg w.tape w.pos 32) ch.sessionId g pub su) sealed d'
    (Dir.ofSecret (handshakeSecrets shared (pre ++ serverHello (seg w.tape w.pos 32) ch.sessionId g pub su)).clientHs
      (suiteKeyLen su)),
    rfl, rfl, fun a m w5 h5 => ?_⟩
  simp only [serverFinish, run_draw_bind, hfl, hss, run_modifySt_bind, run_emit_bind]
  rw [run_bind]
  erw [h5]

/-- `handlePost` on a KeyUpdate goes to `onKeyUpdate` and then handles the rest of the buffer. -/
theorem handlePost_keyUpdate (t : Bool) (k : Nat) (w : World) (ty : Nat) (body rest : ByteArray) (req : Bool)
    (hp : parseHs w.st.hsbuf = some (ty, body, rest)) (hk : postHandshake t ty body rest = .keyUpdate req) :
    run (handlePost t (k + 1)) w =
      run (onKeyUpdate req >>= fun _ => handlePost t k) { w with st := { w.st with hsbuf := rest } } := by
  simp only [handlePost, run_getSt_bind, hp, run_setSt_bind, hk]

/-- `onKeyUpdate` switches the receiving direction to the next generation (`Dir.next`, keys from
the next traffic secret), clears our outstanding KeyUpdate request, and then, if asked and below
the KeyUpdate limit (RFC 9846 §4.7.3, T97), answers with a KeyUpdate. -/
theorem onKeyUpdate_eq (req : Bool) :
    onKeyUpdate req = (modifySt (fun s => { s with rd := s.rd.next, kuRequested := false }) >>= fun _ =>
      getSt >>= fun s => if req && decide (s.kuSent < maxKeyUpdates) then keyUpdateOp false
        else Pure.pure ()) := rfl

/-! ## T69: the client's handshake readers -/

/-- **T69a — change_cipher_spec during the client handshake (§5).** "An implementation may
receive an unencrypted record of type change_cipher_spec consisting of the single byte value 0x01
at any time after the first ClientHello message has been sent or received and before the peer's
Finished message has been received and MUST simply drop it without further processing." "An
implementation which receives any other change_cipher_spec value or which receives a protected
change_cipher_spec record MUST abort the handshake with an "unexpected_message" alert." "If a
handshake message is split over two or more records, there MUST NOT be any other records between
them."

Proved for both client readers of the handshake, `readPlainHs` (ServerHello, HelloRetryRequest)
and `flightLoop` (the protected server flight), on a plaintext change_cipher_spec record read by
`readRecord`: with no handshake message partly buffered and the body exactly the byte 0x01, the
reader goes on with the next record and nothing else changed (the record is dropped); any other
change_cipher_spec record, including one arriving between the fragments of a handshake message,
aborts with `unexpected_message` (10). -/
theorem T69_ccs (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (h b : ByteArray) (w w1 : World)
    (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 20 h b), w1)) :
    (buf.size = 0 → b.size = 1 → byteAt b 0 = 1 →
      run (readPlainHs ms dl (n + 1) buf) w = run (readPlainHs ms dl n buf) w1 ∧
      run (flightLoop ms dl s v (n + 1) buf f) w = run (flightLoop ms dl s v n buf f) w1) ∧
    (¬ (buf.size = 0 ∧ b.size = 1 ∧ byteAt b 0 = 1) →
      AbortsWith 10 w1 (run (readPlainHs ms dl (n + 1) buf) w) ∧
      AbortsWith 10 w1 (run (flightLoop ms dl s v (n + 1) buf f) w)) := by
  have c := checkHsCCS_buf buf b
  have F := flightLoop_ccs ms dl s v n buf f h b w w1 hc hb hr
  have P := readPlainHs_ccs ms dl n buf h b w w1 hb hr
  exact ⟨fun h0 h1 h2 => ⟨P.1 (c.1 h0 h1 h2), F.1 (c.1 h0 h1 h2)⟩,
    fun hn => ⟨P.2 10 (c.2 hn), F.2 10 (c.2 hn)⟩⟩

/-- **T69b — other records during the client handshake (§5, §5.1, §6).** "Handshake messages MUST
NOT be interleaved with other record types. That is, if a handshake message is split over two or
more records, there MUST NOT be any other records between them." "An implementation which
receives ... a protected change_cipher_spec record MUST abort the handshake with an
"unexpected_message" alert." "Upon transmission or receipt of a fatal alert message, both parties
MUST immediately close the connection."

Proved for `flightLoop` (before the server Finished): a protected record that decrypts is
appended to the handshake buffer only if its inner type is handshake (22); an inner type other
than handshake or alert (a protected change_cipher_spec, application data) aborts with
`unexpected_message`; a record that does not decrypt aborts with `Dir.open`'s alert
(`bad_record_mac`, T9); an alert (protected or plaintext) fails the connection without sending
anything (`markFailed none`); any other outer record type aborts with `unexpected_message`. For
`readPlainHs` (before the ServerHello) any outer type other than change_cipher_spec, alert and
handshake aborts with `unexpected_message`. -/
theorem T69_records (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (w w1 : World) (hc : f.f.st ≠ .connected)
    (hb : parseHs buf = none) :
    (∀ hdr body c ity rd', run (readRecord ms (some dl) recvFuel) w = (.ok (.record 23 hdr body), w1) →
      w1.st.rd.open hdr body = .ok ((c, ity), rd') →
      (ity = 22 → run (flightLoop ms dl s v (n + 1) buf f) w =
        run (flightLoop ms dl s v n (buf ++ c) f) { w1 with st := { w1.st with rd := rd' } }) ∧
      (ity = 21 → ∃ m, run (flightLoop ms dl s v (n + 1) buf f) w =
        (.error m, (run (markFailed none) { w1 with st := { w1.st with rd := rd' } }).2)) ∧
      (ity ≠ 22 → ity ≠ 21 → AbortsWith 10 { w1 with st := { w1.st with rd := rd' } }
        (run (flightLoop ms dl s v (n + 1) buf f) w))) ∧
    (∀ hdr body a, run (readRecord ms (some dl) recvFuel) w = (.ok (.record 23 hdr body), w1) →
      w1.st.rd.open hdr body = .error a → AbortsWith a w1 (run (flightLoop ms dl s v (n + 1) buf f) w)) ∧
    (∀ h b, run (readRecord ms (some dl) recvFuel) w = (.ok (.record 21 h b), w1) →
      (∃ m, run (flightLoop ms dl s v (n + 1) buf f) w = (.error m, (run (markFailed none) w1).2)) ∧
      (∃ m, run (readPlainHs ms dl (n + 1) buf) w = (.error m, (run (markFailed none) w1).2))) ∧
    (∀ t h b, t ≠ 20 → t ≠ 21 → t ≠ 23 → run (readRecord ms (some dl) recvFuel) w = (.ok (.record t h b), w1) →
      AbortsWith 10 w1 (run (flightLoop ms dl s v (n + 1) buf f) w)) ∧
    (∀ t h b, t ≠ 20 → t ≠ 21 → t ≠ 22 → run (readRecord ms (some dl) recvFuel) w = (.ok (.record t h b), w1) →
      AbortsWith 10 w1 (run (readPlainHs ms dl (n + 1) buf) w)) :=
  ⟨fun hdr body c ity rd' hr ho => flightLoop_protected ms dl s v n buf f hdr body c ity rd' w w1 hc hb hr ho,
   fun hdr body a hr ho => flightLoop_bad_record ms dl s v n buf f hdr body a w w1 hc hb hr ho,
   fun h b hr => ⟨flightLoop_alert ms dl s v n buf f h b w w1 hc hb hr, readPlainHs_alert ms dl n buf h b w w1 hb hr⟩,
   fun t h b h20 h21 h23 hr => flightLoop_other ms dl s v n buf f t h b w w1 hc hb h20 h21 h23 hr,
   fun t h b h20 h21 h22 hr => readPlainHs_other ms dl n buf t h b w w1 hb h20 h21 h22 hr⟩

/-- **T69c — the client acts on its handshake decisions (§4, §4.5.2.2, §4.7.3, §5.1, §6).**
"Implementations MUST verify that all messages immediately preceding a key change align with a
record boundary; if not, then they MUST terminate the connection with an "unexpected_message"
alert." "Handshake messages MUST NOT span key changes." "Implementations that receive a KeyUpdate
message prior to receiving a Finished message MUST terminate the connection with an
"unexpected_message" alert." "If the client cannot construct an acceptable chain ... then it MUST
abort the handshake with an appropriate certificate-related alert." "Peers which receive a message
which cannot be parsed according to the syntax ... MUST terminate the connection with a
"decode_error" alert." "Peers which receive a message which is syntactically correct but
semantically invalid (e.g., a DHE share of p - 1, or an invalid enum) MUST terminate the connection
with an "illegal_parameter" alert."

Proved: `readServerHello` aborts with `unexpected_message` when the first handshake message is
not a ServerHello or does not end its record (the handshake keys follow it), and with
`decode_error` when the ServerHello does not parse; `clientHello1` aborts with the alert of a
ServerHello `helloStep` refuses (T5, T6, T14: `illegal_parameter`, `protocol_version`, ...);
`clientKeys` aborts with `illegal_parameter` on a server key share the group refuses;
`flightLoop` aborts with the alert of every message `authStep` refuses (T15, T42: a failed
certificate validation is `bad_certificate`, a bad CertificateVerify `decrypt_error`, a malformed
message `decode_error`, ...), in particular with `unexpected_message` on any message the state
machine does not expect, which includes a KeyUpdate (24) before the server Finished; after the
server Finished it aborts with `unexpected_message` if more handshake bytes are buffered (the
Finished did not end its record) and otherwise returns. -/
theorem T69_decisions (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (w w1 : World) :
    (∀ ty body rest, run (readPlainHs ms dl hsFuel .empty) w = (.ok (ty, body, rest), w1) →
      (ty ≠ 2 → AbortsWith 10 w1 (run (readServerHello ms dl) w)) ∧
      (ty = 2 → rest.size ≠ 0 → AbortsWith 10 w1 (run (readServerHello ms dl) w)) ∧
      (ty = 2 → rest.size = 0 → ∀ e, Parser.run parseServerHello body = .error e →
        AbortsWith 50 w1 (run (readServerHello ms dl) w))) ∧
    (∀ host roots ins random sid share su sh1 body1 a,
      run (readServerHello ms dl) { w with out := w.out ++
        [chRecord true (clientHello random sid (GROUP_X25519, (share : ByteArray × (ByteArray → Option ByteArray)).1)
          host none su)] } = (.ok (sh1, body1), w1) →
      helloStep sid GROUP_X25519 none sh1 su = .abort a →
      AbortsWith a w1 (run (clientHello1 host roots ins ms dl random sid share su) w)) ∧
    (∀ host roots ins g so tr sc (sh : ServerHello) shb, so sh.keyShare = none →
      AbortsWith 47 w (run (clientKeys host roots ins ms dl g so tr sc sh shb) w)) ∧
    (f.f.st ≠ .connected → ∀ ty body rest, parseHs buf = some (ty, body, rest) →
      (∀ a m, authStep s v f ty body = .error (a, m) →
        AbortsWith a w (run (flightLoop ms dl s v (n + 1) buf f) w)) ∧
      (clientStep f.f.st ty = none → ty ≠ 13 →
        AbortsWith 10 w (run (flightLoop ms dl s v (n + 1) buf f) w))) ∧
    (f.f.st = .connected →
      (buf.size ≠ 0 → AbortsWith 10 w (run (flightLoop ms dl s v (n + 1) buf f) w)) ∧
      (buf.size = 0 → run (flightLoop ms dl s v (n + 1) buf f) w = (.ok f, w))) := by
  refine ⟨fun ty body rest hr => ?_, fun host roots ins random sid share su sh1 body1 a hr ha =>
    clientHello1_abort host roots ins ms dl random sid share su w w1 sh1 body1 hr a ha,
    fun host roots ins g so tr sc sh shb hs => clientKeys_bad_share host roots ins ms dl g so tr sc sh shb w hs,
    fun hc ty body rest hp => ?_, fun hc => flightLoop_finished ms dl s v n buf f w hc⟩
  · have := readServerHello_checks ms dl ty body rest w w1 hr
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · have M := flightLoop_msg ms dl s v n buf f ty body rest w hc hp
    refine ⟨M.2, fun hst h13 => ?_⟩
    obtain ⟨m, hm⟩ := authStep_unexpected s v f ty body hst h13
    exact M.2 10 m hm

/-! ## T70: the server's handshake readers -/

/-- **T70a — the server's ClientHello reader (§4, §5, §5.1, §6).** "If an implementation detects a
change_cipher_spec record received before the first ClientHello message ... it MUST be treated as
an unexpected record type." "An implementation may receive an unencrypted record of type
change_cipher_spec consisting of the single byte value 0x01 at any time after the first ClientHello
message has been sent or received ... and MUST simply drop it." "Handshake messages MUST NOT be
interleaved with other record types." "Implementations MUST verify that all messages immediately
preceding a key change align with a record boundary." "Peers which receive a message which cannot
be parsed ... MUST terminate the connection with a "decode_error" alert."

Proved for `readClientHello` (the record loop of the first and the second ClientHello; `c` says
whether a HelloRetryRequest was sent): before the first ClientHello (`c = false`) a
change_cipher_spec record gives `unexpected_message` (10); after the HelloRetryRequest a single
byte 0x01 with nothing buffered is dropped (the loop goes on with the next record) and any other
change_cipher_spec record gives `unexpected_message`; an alert gives a failure without an alert of
its own; any other non-handshake record gives `unexpected_message`. `readFirstHello` gives
`unexpected_message` unless the first message is a ClientHello that ends its record (T26), and
`decode_error` for a ClientHello that does not parse. `serverAccept` and `serverRetry` turn each of
these results into `sFail` with that alert (`serverAccept_first`, `serverRetry_second`), as they do
for a second ClientHello that changed server_name or the signature lists (`checkSecondHello`,
`illegal_parameter`, T48), the alerts of the negotiation (`serverDecide`, `serverChoice2`, T23c),
a second ClientHello with another cipher suite (`checkRetrySuite`), no identity for the name
(`unrecognized_name`), and a key share the group refuses (`illegal_parameter`). -/
theorem T70_client_hello (ms : Nat) (c : Bool) (r : Nat) (hs h b : ByteArray) (w w1 : World)
    (hb : parseHs hs = none) :
    (run (readRecord ms none recvFuel) w = (.ok (.record 20 h b), w1) →
      (c = false → ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some 10, m)), w1)) ∧
      (c = true → hs.size = 0 → b.size = 1 → byteAt b 0 = 1 →
        run (readClientHello ms c (r + 1) hs) w = run (readClientHello ms c r hs) w1) ∧
      (c = true → ¬ (hs.size = 0 ∧ b.size = 1 ∧ byteAt b 0 = 1) →
        ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some 10, m)), w1))) ∧
    (run (readRecord ms none recvFuel) w = (.ok (.record 21 h b), w1) →
      ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (none, m)), w1)) ∧
    (∀ t, t ≠ 20 → t ≠ 21 → t ≠ 22 → run (readRecord ms none recvFuel) w = (.ok (.record t h b), w1) →
      ∃ m, run (readClientHello ms c (r + 1) hs) w = (.ok (.error (some 10, m)), w1)) ∧
    (∀ ty chBody rest, run (readClientHello ms c 64 .empty) w = (.ok (.ok (ty, chBody, rest)), w1) →
      (¬ (ty = 1 ∧ rest.size = 0) → ∃ m, run (readFirstHello ms c) w = (.ok (.error (some 10, m)), w1)) ∧
      (ty = 1 → rest.size = 0 → ∀ e, Parser.run parseClientHello chBody = .error e →
        ∃ m, run (readFirstHello ms c) w = (.ok (.error (some 50, m)), w1))) := by
  have cc := checkHsCCS_buf hs b
  refine ⟨fun hr => ?_, fun hr => readClientHello_alert ms c r hs h b w w1 hb hr,
    fun t h20 h21 h22 hr => readClientHello_other ms c r hs t h b w w1 hb h20 h21 h22 hr,
    fun ty chBody rest hr => ?_⟩
  · have C := readClientHello_ccs ms c r hs h b w w1 hb hr
    exact ⟨C.1, fun hc h0 h1 h2 => C.2.1 hc (cc.1 h0 h1 h2), fun hc hn => C.2.2 hc 10 (cc.2 hn)⟩
  · have R := readFirstHello_checks ms c ty chBody rest w w1 hr
    have O := (T26_server_order ByteArray.empty ByteArray.empty ty ByteArray.empty rest).1
    refine ⟨fun hn => ?_, fun h1 h0 e he => R.2.1 (O.2 ⟨h1, h0⟩) e he⟩
    have : checkFirstMessage ty rest = some 10 := by
      unfold checkFirstMessage; by_cases h1 : ty = 1 <;> by_cases h0 : rest.size = 0 <;> simp_all
    exact R.1 10 this

/-- **T70b — the server waiting for the client Finished (§4.5.4, §4.7.3, §5, §5.1).**
"Implementations that receive a KeyUpdate message prior to receiving a Finished message MUST
terminate the connection with an "unexpected_message" alert." "An implementation which receives
any other change_cipher_spec value or which receives a protected change_cipher_spec record MUST
abort the handshake with an "unexpected_message" alert." "Handshake messages MUST NOT be
interleaved with other record types." "Implementations MUST verify that all messages immediately
preceding a key change align with a record boundary."

Proved for `finishedLoop`: a single byte 0x01 change_cipher_spec with nothing buffered is
dropped, any other change_cipher_spec is `unexpected_message`; a protected record of inner type
handshake is buffered, a protected alert ends the handshake without an alert of its own, any other
inner type (a protected change_cipher_spec, application data) is `unexpected_message`; any other
outer type is `unexpected_message`; a complete handshake message is judged by
`checkClientFinished` (T26: anything but a Finished, e.g. a KeyUpdate, is `unexpected_message`, a
wrong verify_data `decrypt_error`, a Finished that does not end its record `unexpected_message`).
`serverFinish` turns every alert decision of `finishedLoop` into `sFail` with that alert
(`serverFinish_fail`). -/
theorem T70_finished (ms : Nat) (chs tr : ByteArray) (eo : Bool) (n : Nat) (cbuf : ByteArray) (sk : Nat)
    (w w1 : World) :
    (parseHs cbuf = none → ∀ h b, run (readRecord ms none recvFuel) w = (.ok (.record 20 h b), w1) →
      (cbuf.size = 0 → b.size = 1 → byteAt b 0 = 1 →
        run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = run (finishedLoop chs tr eo ms n cbuf sk) w1) ∧
      (¬ (cbuf.size = 0 ∧ b.size = 1 ∧ byteAt b 0 = 1) →
        ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some 10, m)), w1))) ∧
    (parseHs cbuf = none → ∀ hdr body c ity rd', run (readRecord ms none recvFuel) w = (.ok (.record 23 hdr body), w1) →
      w1.st.rd.open hdr body = .ok ((c, ity), rd') → ity ≠ 22 → ity ≠ 21 →
      ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w =
        (.ok (some (some 10, m)), { w1 with st := { w1.st with rd := rd' } })) ∧
    (parseHs cbuf = none → ∀ t h b, t ≠ 20 → t ≠ 21 → t ≠ 23 →
      run (readRecord ms none recvFuel) w = (.ok (.record t h b), w1) →
      ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some 10, m)), w1)) ∧
    (∀ ty body rest, parseHs cbuf = some (ty, body, rest) →
      (ty ≠ 20 → ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some 10, m)), w)) ∧
      (ty = 20 → body ≠ finishedVerify chs tr →
        ∃ m, run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok (some (some 51, m)), w)) ∧
      (checkClientFinished chs tr ty body rest = none →
        run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok none, w))) := by
  refine ⟨fun hb h b hr => ?_, fun hb hdr body c ity rd' hr ho h22 h21 =>
    (finishedLoop_protected ms chs tr eo n cbuf sk hdr body c ity rd' w w1 hb hr ho).2.2 h22 h21,
    fun hb t h b h20 h21 h23 hr => finishedLoop_other ms chs tr eo n cbuf sk t h b w w1 hb h20 h21 h23 hr,
    fun ty body rest hp => ?_⟩
  · have cc := checkHsCCS_buf cbuf b
    have C := finishedLoop_ccs ms chs tr eo n cbuf sk h b w w1 hb hr
    exact ⟨fun h0 h1 h2 => C.1 (cc.1 h0 h1 h2), fun hn => C.2 10 (cc.2 hn)⟩
  · have M := finishedLoop_msg ms chs tr eo n cbuf sk ty body rest w hp
    have O := T26_server_order chs tr ty body rest
    exact ⟨fun h20 => M.1 10 (O.2.2.1 h20), fun h20 hne => M.1 51 (O.2.2.2 h20 hne), M.2⟩

/-! ## T71: sending in alignment with record boundaries; record versions -/

/-- **T71 — what is sent ends at a record boundary; record versions (§5.1).** "Because the
ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate messages can immediately precede
a key change, implementations MUST send these messages in alignment with a record boundary." "In
order to maximize backward compatibility, a record containing an initial ClientHello SHOULD have
version 0x0301 (reflecting TLS 1.0) and a record containing a second ClientHello or a ServerHello
MUST have version 0x0303 (reflecting TLS 1.2)."

Proved: `plainRecords ty ver body` (every plaintext handshake send: ClientHello `chRecord`,
ServerHello and HelloRetryRequest `shSend`/`hrrSend`, T48) is a sequence of records of type `ty`
and version `ver`, each of 1 to 2^14 bytes, whose fragments are, in order, exactly `body`: the
last message of `body` ends a record. `Dir.sealAll` (every protected send: the server flight
ending with its Finished, the client's last flight ending with its Finished, a KeyUpdate, T31) is a
sequence of `Dir.seal` records whose contents are, in order, exactly the data: the data ends a
record. The initial ClientHello records carry version 0x0301 and the second ClientHello's 0x0303
(`chRecord`; `connect` sends `chRecord true` first and `chRecord false` after a
HelloRetryRequest, T29); ServerHello and HelloRetryRequest records carry 0x0303 (T48);
protected records 0x0303 (T46). -/
theorem T71_alignment (ty ver : Nat) (body : ByteArray) (d : Dir) (sty : UInt8) (data out : ByteArray) (d' : Dir)
    (ch : ByteArray) :
    (0 < body.size → ∃ cs : List ByteArray, plainRecords ty ver body = wireRecs ty ver cs ∧ joinAll cs = body ∧
      ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14) ∧
    (d.sealAll sty data = some (out, d') → 0 < data.size →
      ∃ cs rs : List ByteArray, sealRun d (cs.map (sty, ·)) = some (rs, d') ∧ out = joinAll rs ∧ joinAll cs = data) ∧
    (∀ frag, Model.wireRec ty ver frag = u8 ty ++ be16 ver ++ be16 frag.size ++ frag) ∧
    chRecord true ch = plainRecords 22 0x0301 ch ∧ chRecord false ch = plainRecords 22 0x0303 ch ∧
    (∀ sh sealed c, shSend c sh sealed = plainRecords 22 0x0303 sh ++
      (if c then ByteArray.empty else compatCCS) ++ sealed) ∧
    (∀ hrr, hrrSend hrr = plainRecords 22 0x0303 hrr ++ compatCCS) :=
  ⟨plainRecords_frags ty ver body, fun h hb => sealAll_frags d sty data out d' h hb, fun _ => rfl, rfl, rfl,
    fun _ _ _ => rfl, fun _ => rfl⟩

/-! ## T72: the server's successful handshake -/

/-- **T72 — the shape of a successful server handshake (§2, §4, §4.2.3, §4.5.4, Appendix F.5).**
"Application Data MUST NOT be sent prior to sending the Finished message, except as specified in
Section 2.3." "Protocol messages MUST be sent in the order defined in Section 4.5.1 and shown in
the diagrams in Section 2." "The last 8 bytes MUST be overwritten as described below if
negotiating TLS 1.2 or TLS 1.1, but the remaining bytes MUST be random." "This structure is
generated by the server and MUST be generated independently of the ClientHello.random." "Any
records following a Finished message MUST be encrypted under the appropriate application traffic
key as described in Section 7.2." "TLS implementations MUST provide a way for the application to
determine if the handshake has completed."

Proved: when `serverAccept` (what `Server.accept` runs) returns `.tls` (the handshake completed),
everything it sent is at most one HelloRetryRequest with the compatibility change_cipher_spec,
then the ServerHello, the change_cipher_spec unless already sent, and one sealed handshake send
(`Dir.sendStep 22`) of exactly EncryptedExtensions, Certificate, CertificateVerify, Finished in this
order, under the server handshake traffic key: no application data. The ServerHello random is the
32-byte segment of the random tape at a draw position recorded in the world's draws (T30: each
draw is a fresh, disjoint tape segment), not computed from the ClientHello (only TLS 1.3 is
negotiated, so no downgrade bytes are written). It returns only after accepting a client Finished
(handshake type 20 whose verify_data is `finishedVerify` over the transcript through the server
Finished, ending its record, T26), and then the sending and receiving directions are the server
and client application traffic keys (all later records, T31). -/
theorem T72_server_shape (pick : Option String → List Identity) (ms : Nat) (w w' : World) (n : Option String)
    (al : Bool) (su : Nat) (h : run (serverAccept pick ms) w = (.ok (.tls n al su), w')) :
    ∃ (pre sid : ByteArray) (c : Bool) (hrr : List ByteArray) (g p : Nat) (pub shared sh : ByteArray)
      (secrets : HsSecrets) (ident : Identity) (alpn : Bool) (sc : Nat) (sig tr sealed : ByteArray) (d' : Dir),
      ((c = false ∧ hrr = []) ∨ (c = true ∧ ∃ sid' g', hrr = [hrrSend (helloRetryRequest sid' g' su)])) ∧
      sh = serverHello (seg w.tape p 32) sid g pub su ∧ (p, 32) ∈ w'.draws ∧
      secrets = handshakeSecrets shared (pre ++ sh) ∧
      w'.out = w.out ++ hrr ++ [shSend c sh sealed] ∧
      Dir.sendStep 22 (encryptedExtensions alpn ++ certificateMsg ident.chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs (pre ++ sh ++ encryptedExtensions alpn ++ certificateMsg ident.chain ++
          certVerifyMsg sc sig)) (Dir.ofSecret secrets.serverHs (suiteKeyLen su)) = (some sealed, d') ∧
      sc = ident.key.scheme ∧
      tr = pre ++ sh ++ encryptedExtensions alpn ++ certificateMsg ident.chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs (pre ++ sh ++ encryptedExtensions alpn ++ certificateMsg ident.chain ++
          certVerifyMsg sc sig) ∧
      (∃ rest, rest.size = 0 ∧ checkClientFinished secrets.clientHs tr 20 (finishedVerify secrets.clientHs tr) rest = none) ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets secrets.master tr).2 (suiteKeyLen su)) ∧
      w'.st.rd = Dir.ofSecret (appSecrets secrets.master tr).1 (suiteKeyLen su) := by
  obtain ⟨pre, sid, c, hrr, g, p, pub, shared, sh, secrets, ident, alpn, flight, tr, sealed, d', hh, hsh, hsec,
    hfl, hss, hout, hwr, hrd, ⟨ty, body, rest, hfin⟩, hdr⟩ := serverAccept_shape ms pick w w' n al su h
  obtain ⟨sc, sig, -, hsc, -, hflight, htr⟩ := T24_server_flight _ _ _ _ _ _ _ _ hfl
  obtain ⟨h20, hbody, hrest⟩ := (T26_server_order secrets.clientHs tr ty body rest).2.1.1 hfin
  subst h20 hbody
  refine ⟨pre, sid, c, hrr, g, p, pub, shared, sh, secrets, ident, alpn, sc, sig, tr, sealed, d', hh, hsh, hdr,
    hsec, hout, ?_, hsc, htr, ⟨rest, hrest, hfin⟩, hwr, hrd⟩
  rw [← hflight]; exact hss

/-! ## T73: the client's successful handshake -/

/-- **T73 — the client completes only after authenticating the server (§4.5, Appendix C.5,
Appendix F.5).** "If no such mechanism is used, then the connection has no protection against
active man-in-the-middle attack; applications MUST NOT use TLS in such a way absent explicit
configuration or a specific application profile." "TLS implementations MUST provide a way for the
application to determine if the handshake has completed." "If the client cannot construct an
acceptable chain using the provided certificates and decides to abort the handshake, then it MUST
abort the handshake with an appropriate certificate-related alert."

Proved: when `clientConnect` (what `connect` runs) returns, the server flight was a run of
`authStep` that reached `connected` (T15b/T42: EncryptedExtensions, optionally CertificateRequest,
Certificate, CertificateVerify verified under the leaf key, Finished verified), and unless the
caller passed `insecure` the certificate list of that run was accepted by `X509.validate` for the
host at the clock's time, the returned leaf is the validated one and the returned list the
received one. A validation failure is refused by `authStep` (T15: `bad_certificate`) and sent
(T69c). -/
theorem T73_client_connected (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat)
    (su : List Nat) (w w' : World) (info : ClientInfo)
    (h : run (clientConnect host roots ins ms total su) w = (.ok info, w')) :
    ∃ shs tr t msgs a,
      authRun shs (if ins then none else some (fun certs => X509.validate roots certs host (t / 1000)))
        { f := { transcript := tr } } msgs = .ok a ∧ a.f.st = .connected ∧
      info.certs = a.f.certs ∧ info.leaf = a.f.leaf ∧
      (ins = false → ∃ leaf, X509.validate roots info.certs host (t / 1000) = .ok leaf ∧ info.leaf = some leaf) := by
  obtain ⟨shs, tr, t, msgs, a, ha, hc, hcerts, hleaf⟩ := clientConnect_auth host roots ins ms total su w w' info h
  refine ⟨shs, tr, t, msgs, a, ha, hc, hcerts, hleaf, fun hi => ?_⟩
  subst hi
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  rcases T42_flight _ _ _ _ a ha hc with ⟨-, hr⟩ | ⟨ee, cr, ctx, cert, cv, fin, -, -, -, -, ⟨certs, -, -, hfc, hval⟩, -⟩
  · obtain ⟨ee, cert, cv, fin, -, -, ⟨certs, -, -, hfc, hval⟩, -⟩ := T15_flight _ _ _ _ _ hr hc
    obtain ⟨leaf, hl, hl2⟩ := hval _ rfl
    exact ⟨leaf, by rw [hcerts, hfc]; exact hl, by rw [hleaf]; exact hl2.1⟩
  · obtain ⟨leaf, hl, hl2⟩ := hval _ rfl
    exact ⟨leaf, by rw [hcerts, hfc]; exact hl, by rw [hleaf]; exact hl2.1⟩


/-- After the HelloRetryRequest: a second ServerHello `helloStep` refuses ends the handshake with
its alert, and a second HelloRetryRequest with `unexpected_message`. `W` is the world in which
`clientRetry` reads the second ServerHello (after the change_cipher_spec and the second
ClientHello). -/
theorem clientRetry_abort (host : String) (roots : List X509.Cert) (ins : Bool) (ms : Nat) (dl : Int)
    (random sid ch : ByteArray) (share : ByteArray × (ByteArray → Option ByteArray)) (sh1 : ServerHello)
    (body1 : ByteArray) (g : Nat) (cookie : Option ByteArray) (su : List Nat) (w : World) :
    ∃ W : World, W.out.take w.out.length = w.out ∧ ∀ sh2 body2 w1, run (readServerHello ms dl) W = (.ok (sh2, body2), w1) →
      (∀ a, helloStep sid g (some sh1) sh2 su = .abort a →
        AbortsWith a w1 (run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) w)) ∧
      (∀ g' c', helloStep sid g (some sh1) sh2 su = .retry g' c' →
        AbortsWith 10 w1 (run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) w)) := by
  by_cases hg : g = GROUP_X25519
  · subst hg
    refine ⟨{ w with out := w.out ++ [ccsRecord] ++ [chRecord false (clientHello random sid (GROUP_X25519, share.1) host cookie su)] }, by simp, fun sh2 body2 w1 hr => ⟨fun a ha => ?_, fun g' c' ht => ?_⟩⟩
    all_goals
      simp only [clientRetry, ↓reduceIte, run_pure_bind, run_emit_bind]
      rw [run_bind]
      erw [hr]
    · simp only [ha]; exact clientAbort_aborts a _ w1
    · simp only [ht]; exact clientAbort_aborts 10 _ w1
  · refine ⟨{ w with pos := w.pos + 32, draws := w.draws ++ [(w.pos, 32)], out := w.out ++ [ccsRecord] ++ [chRecord false (clientHello random sid (g, (keyShare g (seg w.tape w.pos 32)).1) host cookie su)] }, by simp, fun sh2 body2 w1 hr => ⟨fun a ha => ?_, fun g' c' ht => ?_⟩⟩
    all_goals
      simp only [clientRetry, hg, ↓reduceIte, run_draw_bind, run_pure_bind, run_emit_bind]
      rw [run_bind]
      erw [hr]
    · simp only [ha]; exact clientAbort_aborts a _ w1
    · simp only [ht]; exact clientAbort_aborts 10 _ w1

/-- **T73b — EncryptedExtensions (§4.3.7).** "Clients MUST NOT act upon any information found in
"supported_groups" prior to successful completion of the handshake but MAY use the information
learned from a successfully completed handshake to change what groups they use in their
"key_share" extension in subsequent connections."

Proved: on EncryptedExtensions `flightStep` (through `authStep`, which `flightLoop` runs) only
checks the message and moves on: the new state is the old one with `waitCertCR` and the message
appended to the transcript; the check sees only what `parseEncryptedExtensions` returns, the list
of extension types (the parser skips every extension body, so the supported_groups list is never
read); and the next connection's first ClientHello always offers the X25519 share whatever earlier
connections saw (T29; nothing is kept between connections, T28). -/
theorem T73_encrypted_extensions (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (b : ByteArray) (h : flightStep s v f 8 b = .ok f') (hst : f.st = .waitEE) :
    f' = { f with st := .waitCertCR, transcript := f.transcript ++ hsMsg 8 b } ∧
    checkEncryptedExtensions b = none ∧
    (∀ b', Parser.run parseEncryptedExtensions b' = Parser.run parseEncryptedExtensions b →
      checkEncryptedExtensions b' = checkEncryptedExtensions b) := by
  obtain ⟨-, hee, s1, t1, c1, l1⟩ := flightStep_waitEE s v f f' 8 b h hst
  refine ⟨?_, hee, fun b' hb' => by unfold checkEncryptedExtensions; rw [hb']⟩
  cases f'; cases f
  simp only at s1 t1 c1 l1 ⊢
  rw [s1, t1, c1, l1]

/-! ## T74: failure -/

/-- **T74 — after a fatal alert nothing more is sent or received (§6, §6.2).** "Upon transmission
or receipt of a fatal alert message, both parties MUST immediately close the connection."
"Whenever an implementation encounters a fatal error condition, it SHOULD send an appropriate
fatal alert and MUST close the connection without sending or receiving any additional data."
"Servers and clients MUST forget the secret values and keys established in failed connections,
with the exception of the PSKs associated with session tickets, which SHOULD be discarded if
possible."

Proved: `markFailed` (every abort: `clientAbort`, `sFail`, `failConn`, and the reaction to a
received alert, T69/T70) marks the connection failed and sends at most the one alert it was given
(T33, `markFailed_alert`); on a failed connection `write`, `keyUpdate`, `close` and `read` send
nothing and keep it failed (`failed_silent`), and `read` receives nothing: the input stream and the
receive log stay as they were (`failed_no_recv`). A failed connection's keys are never used again:
every operation refuses before touching them, and a new connection starts from a fresh state
whatever the old one held (T28: `clientConnect` and `serverAccept` do not read the initial
state). Not proved (trusted): that the memory holding the old keys is erased; the runtime frees it
when unreferenced. -/
theorem T74_failure (a : Option Nat) (w : World) (data : ByteArray) (req t : Bool) (ms : Nat) (total : Option Nat) :
    (run (markFailed a) w).2.st.failed = true ∧ (run (markFailed a) w).2.input = w.input ∧
    (∀ x : World, x.st.failed = true →
      (run (writeOp data) x).2.out = x.out ∧ (run (keyUpdateOp req) x).2.out = x.out ∧
      (run closeOp x).2.out = x.out ∧ (run (readOp t ms total) x).2.out = x.out ∧
      (run (readOp t ms total) x).2.input = x.input ∧ (run (readOp t ms total) x).2.recvs = x.recvs ∧
      (run (writeOp data) x).2.st.failed = true ∧ (run (keyUpdateOp req) x).2.st.failed = true ∧
      (run closeOp x).2.st.failed = true ∧ (run (readOp t ms total) x).2.st.failed = true) := by
  have mf := markFailed_fields a w
  refine ⟨mf.2.2.2, mf.2.2.1, fun x hx => ?_⟩
  have s := failed_silent x hx data req t ms total
  have r := failed_no_recv x hx t ms total
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, r.1, r.2, s.2.2.2.2⟩

/-! ## T75: after the handshake -/

/-- **T75 — records after the handshake; KeyUpdate (§4.7.3, §5, §5.1, §6).** "If an
implementation detects a change_cipher_spec record received ... after the peer's Finished
message, it MUST be treated as an unexpected record type." "Handshake messages MUST NOT be
interleaved with other record types." "Handshake messages MUST NOT span key changes."
"Additionally, both sides MUST enforce that a KeyUpdate with the old key is received before
accepting any messages encrypted with the new key."

Proved for `readLoop` (`Conn.read` on both sides) on a live connection: the record is judged by
`readStep` with the current receiving direction and "handshake message pending" = `hsbuf`
non-empty, and a `fatal` decision fails the connection with that alert: so any plaintext record,
a change_cipher_spec included, is `unexpected_message` (T8), and a protected non-handshake record
while a handshake message is partly buffered is `unexpected_message` (T9); handshake content is
appended to `hsbuf` and `handlePost` handles the complete messages. The receiving direction moves
to the next generation only in `onKeyUpdate`, which `handlePost` calls only on a message
`postHandshake` classifies as a KeyUpdate (T20: type 24, one byte 0 or 1, ending its record), a
message that was itself decrypted under the old key by `readStep`; every other step of `readLoop`
stores a direction with the same keys and secret (`readStep_keys`), and a refused message fails
the connection (`markFailed` keeps the direction, `markFailed_fields`). A record protected under
the new keys and received before the KeyUpdate is therefore opened under the old keys. -/
theorem T75_after_handshake (t : Bool) (ms : Nat) (dl : Option Int) (n : Nat) (w w1 : World)
    (hf : w.st.failed = false) (hc : w.st.closed = false) :
    (∀ ty hdr body, ty ≠ 23 → run (readRecord ms dl recvFuel) w = (.ok (.record ty hdr body), w1) →
      run (readLoop t ms dl (n + 1)) w = (.error "TLS: unexpected_message", (run (markFailed (some 10)) w1).2)) ∧
    (∀ hdr body c ity d', run (readRecord ms dl recvFuel) w = (.ok (.record 23 hdr body), w1) →
      w1.st.hsbuf.size ≠ 0 → w1.st.rd.open hdr body = .ok ((c, ity), d') → ity ≠ 22 →
      run (readLoop t ms dl (n + 1)) w = (.error "TLS: unexpected_message", (run (markFailed (some 10)) w1).2)) ∧
    (∀ ty hdr body c d', run (readRecord ms dl recvFuel) w = (.ok (.record ty hdr body), w1) →
      readOutcome (readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (ty, hdr, body))) = .handshake c d' →
      d'.keys = w1.st.rd.keys ∧ d'.secret = w1.st.rd.secret ∧
      run (readLoop t ms dl (n + 1)) w =
        run (handlePost t (w1.st.hsbuf.size + c.size + 1) >>= fun _ => readLoop t ms dl n)
          { w1 with st := { w1.st with rd := d', hsbuf := w1.st.hsbuf ++ c } }) ∧
    (∀ (k : Nat) (x : World) ty body rest,
      parseHs x.st.hsbuf = some (ty, body, rest) →
      (∀ req, postHandshake t ty body rest = .keyUpdate req →
        ty = 24 ∧ rest.size = 0 ∧ run (handlePost t (k + 1)) x =
          run (onKeyUpdate req >>= fun _ => handlePost t k) { x with st := { x.st with hsbuf := rest } }) ∧
      (postHandshake t ty body rest = .ignore →
        run (handlePost t (k + 1)) x = run (handlePost t k) { x with st := { x.st with hsbuf := rest } }) ∧
      (∀ a, postHandshake t ty body rest = .fatal a →
        ∃ m, run (handlePost t (k + 1)) x =
          (.error m, (run (markFailed (some a)) { x with st := { x.st with hsbuf := rest } }).2))) ∧
    (∀ req, onKeyUpdate req = (modifySt (fun s => { s with rd := s.rd.next, kuRequested := false }) >>= fun _ =>
      getSt >>= fun s => if req && decide (s.kuSent < maxKeyUpdates) then keyUpdateOp false
        else Pure.pure ())) := by
  refine ⟨fun ty hdr body hty hr => ?_, fun hdr body c ity d' hr hp ho h22 => ?_,
    fun ty hdr body c d' hr ho => ?_, fun k x ty body rest hp => ?_, onKeyUpdate_eq⟩
  · have := readLoop_fail t ms dl n ty hdr body w w1 hf hc hr _ _ (by rw [T8_unexpected_record _ _ _ _ _ hty]; rfl)
    exact this
  · have hs : readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (23, hdr, body)) = .fatal 10 := by
      have hb : (w1.st.hsbuf.size != 0) = true := by simpa using hp
      rw [hb]; exact T9_no_interleave w1.st.rd hdr body c ity d' ho h22
    exact readLoop_fail t ms dl n 23 hdr body w w1 hf hc hr _ _ (by rw [hs]; rfl)
  · have hst : readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (ty, hdr, body)) = .handshake c d' := by
      revert ho; cases readStep w1.st.rd (w1.st.hsbuf.size != 0) (some (ty, hdr, body)) <;>
        simp [readOutcome]
    have k := readStep_keys _ _ _ c d' (.inr hst)
    exact ⟨k.1, k.2, readLoop_handshake t ms dl n ty hdr body c d' w w1 hf hc hr ho⟩
  · have P := handlePost_step t k x
    refine ⟨fun req hk => ?_, P.2.1 ty body rest hp, fun a ha => P.2.2 ty body rest a hp ha⟩
    obtain ⟨h24, hrest, -⟩ := (T20_post_handshake t ty body rest).1 req hk
    exact ⟨h24, hrest, handlePost_keyUpdate t k x ty body rest req hp hk⟩

end LeanTLS.Requirements
