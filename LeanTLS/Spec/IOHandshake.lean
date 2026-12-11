import LeanTLS.Spec.IOPaths

/-!
# The client handshake in the model: first flight, HelloRetryRequest, keys, randomness

For every input stream and random tape (`World`), about the programs `connect` runs.
-/

namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng

/-! ## Randomness: draws are fresh, disjoint tape segments -/

/-- **Fresh random values never overlap** (§4.1.2, §4.1.3, §4.2.8, §7.4): the draws of a run
are consecutive segments of the random tape, so any two are disjoint and each has exactly the
length asked for. -/
theorem Consec_disjoint : ∀ (p : Nat) (ds : List (Nat × Nat)) (q : Nat), Consec p ds q →
    (∀ x ∈ ds, p ≤ x.1 ∧ x.1 + x.2 ≤ q) ∧
    ds.Pairwise (fun x y => x.1 + x.2 ≤ y.1)
  | p, [], q, h => by simp
  | p, (a, n) :: ds, q, h => by
    simp only [Consec] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨hb, hp⟩ := Consec_disjoint (a + n) ds q h2
    have hq : a + n ≤ q := by
      cases ds with
      | nil => simp only [Consec] at h2; omega
      | cons y ys => have := hb y (by simp); omega
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.le_refl _, hq⟩
      · have := hb x hx; omega
    · exact List.Pairwise.cons (fun y hy => (hb y hy).1) hp

theorem run_draws_fresh (p : Prog α) (w : World) :
    ∃ ds, (run p w).2.draws = w.draws ++ ds ∧ (∀ x ∈ ds, w.pos ≤ x.1 ∧ x.1 + x.2 ≤ (run p w).2.pos) ∧
      ds.Pairwise (fun x y => x.1 + x.2 ≤ y.1) := by
  obtain ⟨-, -, ds, h1, h2⟩ := run_frame p w
  exact ⟨ds, h1, Consec_disjoint _ _ _ h2⟩

/-! ## The first ClientHello -/

theorem emit_frame (b : ByteArray) (P : Unit → Prog α) (w : World) (o : List ByteArray)
    (dr : List (Nat × Nat)) (ho : w.out = o) (hd : w.draws = dr) :
    ∃ rest ds, (run (emit b >>= P) w).2.out = o ++ b :: rest ∧ (run (emit b >>= P) w).2.draws = dr ++ ds := by
  rw [run_emit_bind]
  obtain ⟨⟨l, hl⟩, -, ds, hds, -⟩ := run_frame (P ()) { w with out := w.out ++ [b] }
  exact ⟨l, ds, by rw [hl, ho]; simp, by rw [hds, hd]⟩

theorem keyShare_x25519 (priv : ByteArray) : (keyShare GROUP_X25519 priv).1 = X25519.publicKey priv := by
  unfold keyShare; rw [if_pos rfl]

theorem clientStart_eq (host : String) (roots : List X509.Cert) (ins : Bool) (ms : Nat) (dl : Int) :
    clientStart host roots ins ms dl = (draw 32 >>= fun random => draw 32 >>= fun sid => draw 32 >>= fun priv =>
      clientHello1 host roots ins ms dl random sid (keyShare GROUP_X25519 priv)) := rfl

theorem clientHello1_emit (host roots ins ms dl random sid) (share : ByteArray × (ByteArray → Option ByteArray)) :
    ∃ K, clientHello1 host roots ins ms dl random sid share =
      (emit (plainRecords 22 0x0301 (clientHello random sid (GROUP_X25519, share.1) host)) >>= K) := ⟨_, rfl⟩

/-- **The client's first output is its ClientHello** (§4.1.2), in plaintext handshake records
with legacy_record_version 0x0301 (§5.1), whatever the server sends; the client random, the
session id and the X25519 private key (`keyShare_x25519`: the share is its X25519 public key) are
the first three 32-byte segments of the random tape from the current position, drawn in that
order, and nothing else is drawn before. -/
theorem clientConnect_first (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (w : World) :
    ∃ rest ds, (run (clientConnect host roots ins ms total) w).2.out =
      w.out ++ plainRecords 22 0x0301 (clientHello (seg w.tape w.pos 32) (seg w.tape (w.pos + 32) 32)
        (GROUP_X25519, (keyShare GROUP_X25519 (seg w.tape (w.pos + 32 + 32) 32)).1) host) :: rest ∧
      (run (clientConnect host roots ins ms total) w).2.draws =
        w.draws ++ [(w.pos, 32), (w.pos + 32, 32), (w.pos + 32 + 32, 32)] ++ ds := by
  rw [clientConnect_eq, run_setSt_bind, run_clock_bind, clientStart_eq, run_draw_bind, run_draw_bind, run_draw_bind]
  obtain ⟨K, hK⟩ := clientHello1_emit host roots ins ms (w.clock w.ticks + total) (seg w.tape w.pos 32)
    (seg w.tape (w.pos + 32) 32) (keyShare GROUP_X25519 (seg w.tape (w.pos + 32 + 32) 32))
  rw [hK]
  exact emit_frame _ _ _ _ _ rfl (by simp)

/-! ## After a HelloRetryRequest -/

/-- `clientHello1` hands the same client random and session id to `clientRetry` when the server
answers with a HelloRetryRequest (`helloStep` = `retry g cookie`, T12/T13). -/
theorem clientHello1_retry (host roots ins ms dl random sid share) (w w2 : World) (sh1 : ServerHello)
    (body1 : ByteArray) (g : Nat) (cookie : Option ByteArray)
    (hr : run (readServerHello ms dl) { w with out := w.out ++
      [plainRecords 22 0x0301 (clientHello random sid (GROUP_X25519, share.1) host)] } = (.ok (sh1, body1), w2))
    (hs : helloStep sid GROUP_X25519 none sh1 = .retry g cookie) :
    run (clientHello1 host roots ins ms dl random sid share) w =
      run (clientRetry host roots ins ms dl random sid (clientHello random sid (GROUP_X25519, share.1) host)
        share sh1 body1 g cookie) w2 := by
  simp only [clientHello1, run_emit_bind]
  rw [run_bind_ok hr]
  simp only [hs]

/-- **The second ClientHello** (§4.1.2, §4.2.2, §4.2.8): after a HelloRetryRequest for group
`g` with `cookie`, the client sends the compatibility change_cipher_spec and then a ClientHello
with the **same random and session id**, the cookie, and **one** key share, for `g`: the old
X25519 share if `g` is X25519, otherwise one made from the next 32-byte tape segment. It is sent
as plaintext handshake records of at most 2^14 bytes each (`plainRecords`, `Wire`), however long
the cookie. -/
theorem clientRetry_sends (host roots ins ms dl random sid ch share sh1 body1 g cookie) (w : World) :
    ∃ rest, (run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie) w).2.out =
      w.out ++ ccsRecord :: plainRecords 22 0x0303 (clientHello random sid
        (if g = GROUP_X25519 then (GROUP_X25519, share.1) else (g, (keyShare g (seg w.tape w.pos 32)).1))
        host cookie) :: rest := by
  unfold clientRetry
  split
  · rename_i hg
    simp only [run_pure_bind, run_emit_bind, hg, ite_true]
    obtain ⟨⟨l, hl⟩, -⟩ := run_frame (α := ClientInfo) (readServerHello ms dl >>= _) _
    exact ⟨l, by rw [hl]; simp⟩
  · rename_i hg
    simp only [run_draw_bind, run_pure_bind, run_emit_bind, hg, ite_false]
    obtain ⟨⟨l, hl⟩, -⟩ := run_frame (α := ClientInfo) (readServerHello ms dl >>= _) _
    exact ⟨l, by rw [hl]; simp⟩

/-! ## Keys: handshake keys for the Finished, application keys only after it -/

/-- `flightLoop` sends nothing and leaves the sending direction and the failure flag alone when
it returns normally (its failures stop the program). -/
theorem flightLoop_quiet (ms : Nat) (dl : Int) (shs : ByteArray) (v) :
    ∀ n buf f w f' w', run (flightLoop ms dl shs v n buf f) w = (.ok f', w') →
      w'.out = w.out ∧ w'.st.wr = w.st.wr ∧ w'.st.failed = w.st.failed
  | 0, buf, f, w, f', w', h => by simp [flightLoop, clientAbort, failConn_run] at h
  | n + 1, buf, f, w, f', w', h => by
    simp only [flightLoop] at h
    split at h
    · split at h
      · simp [clientAbort, failConn_run] at h
      · simp at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · split at h
        · exact flightLoop_quiet ms dl shs v n _ _ _ _ _ h
        · simp [clientAbort, failConn_run] at h
      · obtain ⟨r, w1, hr, ho, rb, hs⟩ := readRecord_frame ms (some dl) recvFuel w
        rw [run_bind_ok hr] at h
        have k : w1.out = w.out ∧ w1.st.wr = w.st.wr ∧ w1.st.failed = w.st.failed := by
          rw [hs]; exact ⟨ho, rfl, rfl⟩
        split at h
        all_goals first
          | (simp [clientAbort, failConn_run] at h; done)
          | skip
        · split at h
          · simp [clientAbort, failConn_run] at h
          · have := flightLoop_quiet ms dl shs v n _ _ _ _ _ h; exact ⟨this.1.trans k.1, this.2.1.trans k.2.1, this.2.2.trans k.2.2⟩
        · simp only [run_getSt_bind] at h
          split at h
          · simp [clientAbort, failConn_run] at h
          · simp only [run_setSt_bind] at h
            split at h
            · have := flightLoop_quiet ms dl shs v n _ _ _ _ _ h
              exact ⟨this.1.trans k.1, this.2.1.trans k.2.1, this.2.2.trans k.2.2⟩
            · split at h
              · simp [failConn_run] at h
              · simp [clientAbort, failConn_run] at h

theorem clientKeys_shape (host roots ins ms dl g so tr sc sh shb) (w w' : World) (info : ClientInfo)
    (h : run (clientKeys host roots ins ms dl g so tr sc sh shb) w = (.ok info, w')) :
    ∃ shared, so sh.keyShare = some shared ∧ ∃ (F : Flight) (V : Int → Option (List ByteArray → Except String X509.Cert))
      (R : Flight → ClientInfo), clientKeys host roots ins ms dl g so tr sc sh shb =
      ((if !sc then emit ccsRecord else Pure.pure ()) >>= fun _ =>
        modifySt (fun s => { s with rd := Dir.ofSecret (handshakeSecrets shared (tr ++ hsMsg 2 shb)).serverHs,
                                    wr := some (Dir.ofSecret (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs) }) >>= fun _ =>
        clock >>= fun now =>
        flightLoop ms dl (handshakeSecrets shared (tr ++ hsMsg 2 shb)).serverHs (V now) hsFuel .empty F >>= fun f =>
        sendSealed 22 (hsMsg 20 (finishedVerify (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs f.transcript)) >>= fun _ =>
        modifySt (fun s => { s with
          rd := Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master f.transcript).2,
          wr := some (Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master f.transcript).1) }) >>= fun _ =>
        Pure.pure (R f)) := by
  unfold clientKeys at h ⊢
  split at h
  · rename_i hn
    exact absurd h (by rw [clientAbort, failConn_run]; simp)
  · rename_i shared hsh
    refine ⟨shared, hsh, { transcript := tr ++ hsMsg 2 shb },
      fun now => if ins then none else some (fun certs => X509.validate roots certs host (now / 1000)),
      fun f => { certs := f.certs, leaf := f.leaf, group := g }, ?_⟩
    first
      | (cases sc <;> rfl)
      | (split
         · rename_i hn; rw [hsh] at hn; cases hn
         · rename_i s2 hs2
           rw [hsh] at hs2; cases hs2
           cases sc <;> rfl)

theorem clientKeys_ok (host roots ins ms dl g so tr sc sh shb) (w w' : World) (info : ClientInfo)
    (hf : w.st.failed = false)
    (h : run (clientKeys host roots ins ms dl g so tr sc sh shb) w = (.ok info, w')) :
    ∃ shared ftr, so sh.keyShare = some shared ∧
      w'.out = w.out ++ (if sc then [] else [ccsRecord]) ++
        [sealedRun (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs 0
          [(22, hsMsg 20 (finishedVerify (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs ftr))]] ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master ftr).1) ∧
      w'.st.rd = Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master ftr).2 := by
  obtain ⟨shared, hsh, F, V, Rk, heq⟩ := clientKeys_shape host roots ins ms dl g so tr sc sh shb w w' info h
  refine ⟨shared, ?_⟩
  rw [heq] at h
  have hc : ∃ wc : World, run (if !sc then emit ccsRecord else Pure.pure ()) w = (.ok (), wc) ∧
      wc.out = w.out ++ (if sc then [] else [ccsRecord]) ∧ wc.st = w.st := by
    cases sc
    · exact ⟨_, rfl, by simp, rfl⟩
    · exact ⟨_, rfl, by simp, rfl⟩
  obtain ⟨wc, hc1, hc2, hc3⟩ := hc
  rw [run_bind_ok hc1, run_modifySt_bind, run_clock_bind, run_bind] at h
  split at h
  · rename_i f w2 hfl
    obtain ⟨q1, q2, q3⟩ := flightLoop_quiet ms dl _ _ _ _ _ _ _ _ hfl
    rw [run_bind_ok (sendSealed_small 22 _ _ 0 w2 (by rw [q3]; simp [hc3, hf]) (by rw [q2]; rfl) (by decide)
      (by simp [hsMsg, ByteArray.size_append, maxPlaintextLen])), run_modifySt_bind, run_pure] at h
    injection h with h1 h2
    subst h2
    refine ⟨f.transcript, hsh, ?_, rfl, rfl⟩
    simp [q1, hc2]
  · rename_i e w2 _
    exact absurd h (by simp)

end LeanTLS.Model
