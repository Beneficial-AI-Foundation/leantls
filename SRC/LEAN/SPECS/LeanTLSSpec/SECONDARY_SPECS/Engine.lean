import LeanTLS
import LeanTLS.Spec.Defs.Model
import LeanTLS.Spec.Defs.X509
import LeanTLS.Spec.Defs.Curve
import LeanTLS.Spec.Defs.Prims
import LeanTLS.Spec.SHA2Spec
import LeanTLS.Spec.ChaChaSpec
import LeanTLS.Spec.HmacSpec
import LeanTLS.Spec.X25519Spec
import LeanTLS.Spec.PemSpec
import LeanTLS.Spec.RSASpec
import LeanTLS.Curve.Spec
/-!
# Secondary specs: RFC 9846 requirements T69-T75 (`LeanTLS/Requirements/Engine.lean`)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLS.Requirements.Spec
open LeanTLS TLS13 Record Eng Model Server

/--SECONDARY SPEC
T69a — change_cipher_spec during the client handshake (§5).
Proved by `LeanTLS.Requirements.T69_ccs`.
-/
def T69_ccs : Prop :=
  ∀ (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (h b : ByteArray) (w w1 : World)
    (hc : f.f.st ≠ .connected) (hb : parseHs buf = none)
    (hr : run (readRecord ms (some dl) recvFuel) w = (.ok (.record 20 h b), w1)),
    (buf.size = 0 → b.size = 1 → byteAt b 0 = 1 →
      run (readPlainHs ms dl (n + 1) buf) w = run (readPlainHs ms dl n buf) w1 ∧
      run (flightLoop ms dl s v (n + 1) buf f) w = run (flightLoop ms dl s v n buf f) w1) ∧
    (¬ (buf.size = 0 ∧ b.size = 1 ∧ byteAt b 0 = 1) →
      AbortsWith 10 w1 (run (readPlainHs ms dl (n + 1) buf) w) ∧
      AbortsWith 10 w1 (run (flightLoop ms dl s v (n + 1) buf f) w))

/--SECONDARY SPEC
T69b — other records during the client handshake (§5, §5.1, §6).
Proved by `LeanTLS.Requirements.T69_records`.
-/
def T69_records : Prop :=
  ∀ (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (w w1 : World) (hc : f.f.st ≠ .connected)
    (hb : parseHs buf = none),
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
      AbortsWith 10 w1 (run (readPlainHs ms dl (n + 1) buf) w))

/--SECONDARY SPEC
T69c — the client acts on its handshake decisions (§4, §4.5.2.2, §4.7.3, §5.1, §6).
Proved by `LeanTLS.Requirements.T69_decisions`.
-/
def T69_decisions : Prop :=
  ∀ (ms : Nat) (dl : Int) (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (n : Nat) (buf : ByteArray) (f : AuthFlight) (w w1 : World),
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
      (buf.size = 0 → run (flightLoop ms dl s v (n + 1) buf f) w = (.ok f, w)))

/--SECONDARY SPEC
T70a — the server's ClientHello reader (§4, §5, §5.1, §6).
Proved by `LeanTLS.Requirements.T70_client_hello`.
-/
def T70_client_hello : Prop :=
  ∀ (ms : Nat) (c : Bool) (r : Nat) (hs h b : ByteArray) (w w1 : World)
    (hb : parseHs hs = none),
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
        ∃ m, run (readFirstHello ms c) w = (.ok (.error (some 50, m)), w1)))

/--SECONDARY SPEC
T70b — the server waiting for the client Finished (§4.5.4, §4.7.3, §5, §5.1).
Proved by `LeanTLS.Requirements.T70_finished`.
-/
def T70_finished : Prop :=
  ∀ (ms : Nat) (chs tr : ByteArray) (eo : Bool) (n : Nat) (cbuf : ByteArray) (sk : Nat)
    (w w1 : World),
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
        run (finishedLoop chs tr eo ms (n + 1) cbuf sk) w = (.ok none, w)))

/--SECONDARY SPEC
T71 — what is sent ends at a record boundary; record versions (§5.1).
Proved by `LeanTLS.Requirements.T71_alignment`.
-/
def T71_alignment : Prop :=
  ∀ (ty ver : Nat) (body : ByteArray) (d : Dir) (sty : UInt8) (data out : ByteArray) (d' : Dir)
    (ch : ByteArray),
    (0 < body.size → ∃ cs : List ByteArray, plainRecords ty ver body = wireRecs ty ver cs ∧ joinAll cs = body ∧
      ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14) ∧
    (d.sealAll sty data = some (out, d') → 0 < data.size →
      ∃ cs rs : List ByteArray, sealRun d (cs.map (sty, ·)) = some (rs, d') ∧ out = joinAll rs ∧ joinAll cs = data) ∧
    (∀ frag, Model.wireRec ty ver frag = u8 ty ++ be16 ver ++ be16 frag.size ++ frag) ∧
    chRecord true ch = plainRecords 22 0x0301 ch ∧ chRecord false ch = plainRecords 22 0x0303 ch ∧
    (∀ sh sealed c, shSend c sh sealed = plainRecords 22 0x0303 sh ++
      (if c then ByteArray.empty else compatCCS) ++ sealed) ∧
    (∀ hrr, hrrSend hrr = plainRecords 22 0x0303 hrr ++ compatCCS)

/--SECONDARY SPEC
T72 — the shape of a successful server handshake (§2, §4, §4.2.3, §4.5.4, Appendix F.5).
Proved by `LeanTLS.Requirements.T72_server_shape`.
-/
def T72_server_shape : Prop :=
  ∀ (pick : Option String → List Identity) (ms : Nat) (w w' : World) (n : Option String)
    (al : Bool) (su : Nat) (h : run (serverAccept pick ms) w = (.ok (.tls n al su), w')),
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
      w'.st.rd = Dir.ofSecret (appSecrets secrets.master tr).1 (suiteKeyLen su)

/--SECONDARY SPEC
T73 — the client completes only after authenticating the server (§4.5, Appendix C.5, Appendix F.5).
Proved by `LeanTLS.Requirements.T73_client_connected`.
-/
def T73_client_connected : Prop :=
  ∀ (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat)
    (su : List Nat) (w w' : World) (info : ClientInfo)
    (h : run (clientConnect host roots ins ms total su) w = (.ok info, w')),
    ∃ shs tr t msgs a,
      authRun shs (if ins then none else some (fun certs => X509.validate roots certs host (t / 1000)))
        { f := { transcript := tr } } msgs = .ok a ∧ a.f.st = .connected ∧
      info.certs = a.f.certs ∧ info.leaf = a.f.leaf ∧
      (ins = false → ∃ leaf, X509.validate roots info.certs host (t / 1000) = .ok leaf ∧ info.leaf = some leaf)

/--SECONDARY SPEC
T73b — EncryptedExtensions (§4.3.7).
Proved by `LeanTLS.Requirements.T73_encrypted_extensions`.
-/
def T73_encrypted_extensions : Prop :=
  ∀ (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (b : ByteArray) (h : flightStep s v f 8 b = .ok f') (hst : f.st = .waitEE),
    f' = { f with st := .waitCertCR, transcript := f.transcript ++ hsMsg 8 b } ∧
    checkEncryptedExtensions b = none ∧
    (∀ b', Parser.run parseEncryptedExtensions b' = Parser.run parseEncryptedExtensions b →
      checkEncryptedExtensions b' = checkEncryptedExtensions b)

/--SECONDARY SPEC
T74 — after a fatal alert nothing more is sent or received (§6, §6.2).
Proved by `LeanTLS.Requirements.T74_failure`.
-/
def T74_failure : Prop :=
  ∀ (a : Option Nat) (w : World) (data : ByteArray) (req t : Bool) (ms : Nat) (total : Option Nat),
    (run (markFailed a) w).2.st.failed = true ∧ (run (markFailed a) w).2.input = w.input ∧
    (∀ x : World, x.st.failed = true →
      (run (writeOp data) x).2.out = x.out ∧ (run (keyUpdateOp req) x).2.out = x.out ∧
      (run closeOp x).2.out = x.out ∧ (run (readOp t ms total) x).2.out = x.out ∧
      (run (readOp t ms total) x).2.input = x.input ∧ (run (readOp t ms total) x).2.recvs = x.recvs ∧
      (run (writeOp data) x).2.st.failed = true ∧ (run (keyUpdateOp req) x).2.st.failed = true ∧
      (run closeOp x).2.st.failed = true ∧ (run (readOp t ms total) x).2.st.failed = true)

/--SECONDARY SPEC
T75 — records after the handshake; KeyUpdate (§4.7.3, §5, §5.1, §6).
Proved by `LeanTLS.Requirements.T75_after_handshake`.
-/
def T75_after_handshake : Prop :=
  ∀ (t : Bool) (ms : Nat) (dl : Option Int) (n : Nat) (w w1 : World)
    (hf : w.st.failed = false) (hc : w.st.closed = false),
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
        else Pure.pure ()))

end LeanTLS.Requirements.Spec
