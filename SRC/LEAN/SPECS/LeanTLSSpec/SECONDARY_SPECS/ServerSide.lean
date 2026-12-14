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
# Secondary specs: RFC 9846 requirements T42-T48 (`LeanTLS/Requirements/Srv.lean`)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLS.Requirements.Spec
open LeanTLS TLS13 Record

/--SECONDARY SPEC
T42a — the client's view of a flight with or without a CertificateRequest (§4.4.2, §4.3, Appendix A.1).
Proved by `LeanTLS.Requirements.T42_flight`.
-/
def T42_flight : Prop :=
  ∀ (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (t0 : ByteArray) (ms : List (Nat × ByteArray)) (a : AuthFlight)
    (h : authRun s v { f := { transcript := t0 } } ms = .ok a) (hc : a.f.st = .connected),
    (a.certReq = none ∧ flightRun s v { transcript := t0 } ms = .ok a.f) ∨
    (∃ ee cr ctx cert cv fin, ms = [(8, ee), (13, cr), (11, cert), (15, cv), (20, fin)] ∧
      checkEncryptedExtensions ee = none ∧ checkCertificateRequest cr = .ok ctx ∧
      a.certReq = some ctx ∧
      (∃ certs, certificateChain cert = .ok certs ∧ certs ≠ [] ∧ a.f.certs = certs ∧
        ∀ val, v = some val → ∃ leaf, val certs = .ok leaf ∧ a.f.leaf = some leaf ∧
          checkCertVerify leaf.key (t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert) cv = none) ∧
      fin = finishedVerify s (t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert ++ hsMsg 15 cv) ∧
      a.f.transcript =
        t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert ++ hsMsg 15 cv ++ hsMsg 20 fin)

/--SECONDARY SPEC
T42b — the client's answer to a CertificateRequest (§4.5.2, §4.5.4).
Proved by `LeanTLS.Requirements.T42_final`.
-/
def T42_final : Prop :=
  ∀ (clientHs : ByteArray) (a : AuthFlight),
    (a.certReq = none →
      clientFinalFlight clientHs a = hsMsg 20 (finishedVerify clientHs a.f.transcript)) ∧
    (∀ ctx, a.certReq = some ctx →
      clientFinalFlight clientHs a = hsMsg 11 (vec8 ctx ++ be24 0) ++
        hsMsg 20 (finishedVerify clientHs (a.f.transcript ++ hsMsg 11 (vec8 ctx ++ be24 0))))

/--SECONDARY SPEC
T42c — the CertificateRequest check (§4.3, §4.4.2, §9.3).
Proved by `LeanTLS.Requirements.T42_cert_request`.
-/
def T42_cert_request : Prop :=
  ∀ (body : ByteArray) (es es' : List (Nat × ByteArray)) (rest b : ByteArray),
    ((∀ e, Parser.run parseCertificateRequest body = .error e →
        checkCertificateRequest body = .error 50) ∧
     (∀ ctx es, Parser.run parseCertificateRequest body = .ok (ctx, es) →
        checkCertificateRequest body = (match crExtCheck es with
          | some a => .error a | none => .ok ctx))) ∧
    (¬ (es.map (·.1)).Nodup → crExtCheck es = some 47) ∧
    ((es.map (·.1)).Nodup → (∃ t ∈ es.map (·.1), t ∈ rfc8446Exts ∧ t ∉ crAllowed) →
      crExtCheck es = some 47) ∧
    ((es.map (·.1)).Nodup → (∀ t ∈ es.map (·.1), t ∈ rfc8446Exts → t ∈ crAllowed) →
      13 ∉ es.map (·.1) → crExtCheck es = some 109) ∧
    (SameExcept (fun t => t = 13 ∨ t = 50) es es' → crExtCheck es = crExtCheck es') ∧
    postHandshake true 4 b rest = .ignore

/--SECONDARY SPEC
T43 — the certificate the server uses (§4.3.3, §4.5.2.2).
Proved by `LeanTLS.Requirements.T43_server_identity`.
-/
def T43_server_identity : Prop :=
  ∀ {α : Type} (ch : ClientHello) (cands : List (α × IdInfo)) (c : Choice)
    (h : (serverDecide ch cands).2 = c) (hna : ∀ a, c ≠ .alert a),
    ∃ x, (serverDecide ch cands).1 = some x ∧ serverChoice ch x.2.scheme = c ∧
      x ∈ cands ∧ ch.sigAlgs.contains x.2.scheme = true ∧ kuSigns x.2.keyUsage = true ∧
      ((∃ y ∈ cands, y.2.keyOk ch.sigAlgs = true ∧
          y.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = true) →
        x.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = true) ∧
      (x.2.sha1Free = false →
        (∀ y ∈ cands, y.2.keyOk ch.sigAlgs = true →
          ¬ (y.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = true ∧ y.2.sha1Free = true)) ∧
        (x.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = false →
          (∀ y ∈ cands, y.2.keyOk ch.sigAlgs = true → y.2.sha1Free = false) ∧
          sha1Permitted (advertisedCert ch.sigAlgs ch.sigAlgsCert) = true))

/--SECONDARY SPEC
T43b — when the server refuses (§4.5.2.2, §4.2.1).
Proved by `LeanTLS.Requirements.T43_refuse`.
-/
def T43_refuse : Prop :=
  ∀ {α : Type} (ch : ClientHello) (cands : List (α × IdInfo)),
    (selectIdentity ch.sigAlgs ch.sigAlgsCert cands = none ↔
      ∀ y ∈ cands, y.2.keyOk ch.sigAlgs = true →
        y.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = false ∧ y.2.sha1Free = false ∧
        sha1Permitted (advertisedCert ch.sigAlgs ch.sigAlgsCert) = false) ∧
    (selectIdentity ch.sigAlgs ch.sigAlgsCert cands = none → checkClientHello ch = none →
      0x0304 ∈ ch.versions → serverDecide ch cands = (none, .alert 40)) ∧
    (∀ a, (serverDecide ch cands).2 = .alert a → a ∈ [70, 47, 109, 40, 120])

/--SECONDARY SPEC
T43c — what the choice reads from a chain.
Proved by `LeanTLS.Requirements.T43_chain_info`.
-/
def T43_chain_info : Prop :=
  ∀ (scheme : Nat) (chain : List ByteArray) (i : IdInfo) (pss : Option (RSA.Hash × Nat))
    (sl : Nat) (alg : String),
    (idInfoOf scheme chain = some i →
      ∃ leafDer leaf, chain.head? = some leafDer ∧ X509.parse leafDer = .ok leaf ∧
        i.scheme = scheme ∧ i.keyUsage = leaf.keyUsage ∧ i.certs = chain.map certInfoOf) ∧
    (∀ der, (∀ c, X509.parse der ≠ .ok c) → (certInfoOf der).sha1Free = false) ∧
    sigSchemesOf OID_RSA_SHA1 pss = [0x0201] ∧ sigSchemesOf OID_RSA_SHA256 pss = [0x0401] ∧
    sigSchemesOf OID_RSA_SHA384 pss = [0x0501] ∧ sigSchemesOf OID_RSA_SHA512 pss = [0x0601] ∧
    sigSchemesOf OID_ECDSA_SHA1 pss = [0x0203] ∧ sigSchemesOf OID_ECDSA_SHA256 pss = [0x0403] ∧
    sigSchemesOf OID_ECDSA_SHA384 pss = [0x0503] ∧ sigSchemesOf OID_ECDSA_SHA512 pss = [0x0603] ∧
    sigSchemesOf OID_ED25519 pss = [0x0807] ∧ sigSchemesOf OID_ED448 pss = [0x0808] ∧
    sigSchemesOf X509.OID_RSA_PSS (some (.sha256, sl)) = [0x0804, 0x0809] ∧
    sigSchemesOf X509.OID_RSA_PSS (some (.sha384, sl)) = [0x0805, 0x080a] ∧
    sigSchemesOf X509.OID_RSA_PSS (some (.sha512, sl)) = [0x0806, 0x080b] ∧
    sigSchemesOf X509.OID_RSA_PSS none = [] ∧
    (alg ∉ [OID_RSA_SHA1, OID_RSA_SHA256, OID_RSA_SHA384, OID_RSA_SHA512, OID_ECDSA_SHA1,
      OID_ECDSA_SHA256, OID_ECDSA_SHA384, OID_ECDSA_SHA512, OID_ED25519, OID_ED448,
      X509.OID_RSA_PSS] → sigSchemesOf alg pss = [])

/--SECONDARY SPEC
T44 — signature_algorithms_cert is sent, read and used (§4.3.3, §9.2).
Proved by `LeanTLS.Requirements.T44_sig_algs_cert`.
-/
def T44_sig_algs_cert : Prop :=
  ∀ (acc : ClientHello) (d : ByteArray) (sa l : List Nat),
    sigAlgsCert = [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601] ∧
    (∀ s ∈ sigAlgsCert, 4 ≤ s / 256 ∧ s % 256 ≠ 2) ∧ 50 ∈ offeredExts ∧
    chExt acc 50 d = (Parser.run (vecOf16 Parser.n16) d).map (fun ss => { acc with sigAlgsCert := some ss }) ∧
    advertisedCert sa (some l) = l ∧ advertisedCert sa none = sa

/--SECONDARY SPEC
T44b — the client supports every certificate signature scheme it advertises (§9.3, §4.3.3).
Proved by `LeanTLS.Requirements.T44_client_verifies`.
-/
def T44_client_verifies : Prop :=
  ∀ (pk : RSA.PublicKey) (pt m sg : ByteArray) (h : RSA.Hash) (sl : Nat),
    X509.verifyWith (.rsa pk) OID_RSA_SHA256 none m sg = RSA.verifyPkcs1 pk .sha256 m sg ∧
    X509.verifyWith (.rsa pk) OID_RSA_SHA384 none m sg = RSA.verifyPkcs1 pk .sha384 m sg ∧
    X509.verifyWith (.rsa pk) OID_RSA_SHA512 none m sg = RSA.verifyPkcs1 pk .sha512 m sg ∧
    X509.verifyWith (.ec X509.OID_P256 pt) OID_ECDSA_SHA256 none m sg =
      EC.verifyDer EC.P256 pt .sha256 m sg ∧
    X509.verifyWith (.ec X509.OID_P384 pt) OID_ECDSA_SHA384 none m sg =
      EC.verifyDer EC.P384 pt .sha384 m sg ∧
    X509.verifyWith (.rsa pk) X509.OID_RSA_PSS (some (h, sl)) m sg = RSA.verifyPssSalt pk h sl m sg ∧
    (∀ s ∈ sigAlgsCert, ∃ alg pss, s ∈ sigSchemesOf alg pss ∧
      alg ∈ [OID_RSA_SHA256, OID_RSA_SHA384, OID_RSA_SHA512, OID_ECDSA_SHA256, OID_ECDSA_SHA384,
        X509.OID_RSA_PSS])

/--SECONDARY SPEC
T45a — unrecognized cipher suites are ignored (§4.2.2).
Proved by `LeanTLS.Requirements.T45_suites`.
-/
def T45_suites : Prop :=
  ∀ {α : Type} (ch : ClientHello) (s : List Nat) (sc g su : Nat) (cands : List (α × IdInfo))
    (h : ∀ x ∈ supportedSuites, x ∈ s ↔ x ∈ ch.suites),
    serverChoice { ch with suites := s } sc = serverChoice ch sc ∧
    serverChoice2 { ch with suites := s } g sc = serverChoice2 ch g sc ∧
    serverDecide { ch with suites := s } cands = serverDecide ch cands ∧
    pickSuite { ch with suites := s } = pickSuite ch ∧
    checkRetrySuite su { ch with suites := s } = checkRetrySuite su ch

/--SECONDARY SPEC
T45b — legacy_version is used only to refuse (RFC 9846 §4.2.2, §4.2.3, §4.3.1, E.5).
Proved by `LeanTLS.Requirements.T45_legacy_version`.
-/
def T45_legacy_version : Prop :=
  ∀ {α : Type} (ch : ClientHello) (sh : ServerHello) (v sc g grp : Nat)
    (cands : List (α × IdInfo)) (sid : ByteArray) (hrr : Option ServerHello)
    (h : v = 0x0303 ↔ ch.legacyVersion = 0x0303)
    (h' : (v ≤ 0x0300 ↔ sh.legacyVersion ≤ 0x0300) ∧ (v = 0x0303 ↔ sh.legacyVersion = 0x0303)),
    serverChoice { ch with legacyVersion := v } sc = serverChoice ch sc ∧
    serverChoice2 { ch with legacyVersion := v } g sc = serverChoice2 ch g sc ∧
    serverDecide { ch with legacyVersion := v } cands = serverDecide ch cands ∧
    helloStep sid grp hrr { sh with legacyVersion := v } = helloStep sid grp hrr sh

/--SECONDARY SPEC
T45c — unrecognized ClientHello extensions are ignored (§4.2.2, §4.3, §4.5.2.1, §9.3).
Proved by `LeanTLS.Requirements.T45_unknown_exts`.
-/
def T45_unknown_exts : Prop :=
  ∀ {α : Type} (acc : ClientHello) (es es' : List (Nat × ByteArray))
    (cands : List (α × IdInfo)) (chain : List ByteArray)
    (h : SameExcept (· ∈ chParsedExts) es es'),
    applyCHExts acc es = applyCHExts acc es' ∧
    (applyCHExts acc es).map (serverDecide · cands) = (applyCHExts acc es').map (serverDecide · cands) ∧
    17 ∉ chParsedExts ∧
    certificateMsg chain =
      Record.hsMsg 11 (u8 0 ++ vec24 (concatAll (chain.map fun c => vec24 c ++ be16 0)))

/--SECONDARY SPEC
T46a — handshake and alert fragments as sent (§5.1).
Proved by `LeanTLS.Requirements.T46_fragments`.
-/
def T46_fragments : Prop :=
  ∀ (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir) (a : Nat)
    (c : ByteArray),
    (d.sealAll ty data = some (out, d') → 0 < data.size →
      ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧
        out = concatAll rs ∧ ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14) ∧
    (0 < data.size → data.size ≤ 2 ^ 14 → d.sealAll ty data = d.seal ty data) ∧
    d.sealAll 21 (alertBody a) = d.seal 21 (alertBody a) ∧ (alertBody a).size = 2 ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    ((∃ x, parseAlert c = some x) ↔ c.size = 2)

/--SECONDARY SPEC
T46b — application data is never sent unprotected (§5.1, §2).
Proved by `LeanTLS.Requirements.T46_app_data`.
-/
def T46_app_data : Prop :=
  ∀ (d d' : Dir) (data out : ByteArray) (h : Dir.sendStep 23 data d = (some out, d')),
    ∃ (cs rs : List ByteArray), out = concatAll rs ∧ rs.length = cs.length ∧
      ∀ i (hi : i < cs.length),
        rs[i]? = some (sealRecord d.keys.key d.keys.iv (d.seq + i) 23 cs[i])

/--SECONDARY SPEC
T46c — record types and versions sent (§5, §5.1, Appendix E.5).
Proved by `LeanTLS.Requirements.T46_record_headers`.
-/
def T46_record_headers : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c body ch : ByteArray)
    (a : Nat),
    sealRecord key iv seq ty c = u8 23 ++ be16 0x0303 ++ be16 (c.size + 17) ++
      AEAD.sealMsg key (nonce iv seq) (header (c.size + 17)) (inner c ty 0) ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    Server.record 22 body = u8 22 ++ be16 0x0303 ++ be16 body.size ++ body ∧
    (body.size ≤ 2 ^ 14 → plainRecords 22 0x0303 body = Server.record 22 body) ∧
    chRecord true ch = plainRecords 22 0x0301 ch ∧ chRecord false ch = plainRecords 22 0x0303 ch ∧
    (ch.size ≤ 2 ^ 14 → chRecord true ch = u8 22 ++ be16 0x0301 ++ be16 ch.size ++ ch) ∧
    (ch.size ≤ 2 ^ 14 → chRecord false ch = u8 22 ++ be16 0x0303 ++ be16 ch.size ++ ch) ∧
    compatCCS = u8 20 ++ be16 0x0303 ++ be16 1 ++ u8 1

/--SECONDARY SPEC
T47a — missing_extension (§9.2).
Proved by `LeanTLS.Requirements.T47_missing_extension`.
-/
def T47_missing_extension : Prop :=
  ∀ {α : Type} (ch : ClientHello) (cands : List (α × IdInfo))
    (h1 : ch.legacyVersion = 0x0303) (hv : 0x0304 ∈ ch.versions) (hc : ch.compression.toList = [0])
    (hn : ch.extTypes.Nodup)
    (hviol : 13 ∉ ch.extTypes ∨ (13 ∈ ch.extTypes ∧ 41 ∉ ch.extTypes ∧ 10 ∉ ch.extTypes) ∨
      (13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
        ¬ (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes))),
    (serverDecide ch cands).2 = .alert 109 ∧ ∀ sc, serverChoice ch sc = .alert 109

/--SECONDARY SPEC
T47b — the end-entity certificate first, no certificate extensions, server_name (§4.5.2, §9.2).
Proved by `LeanTLS.Requirements.T47_certificates_sni`.
-/
def T47_certificates_sni : Prop :=
  ∀ (roots : List X509.Cert) (chain : List ByteArray) (host : String)
    (now : Int) (leaf : X509.Cert) (acc : ClientHello) (d : ByteArray),
    (X509.validate roots chain host now = .ok leaf →
      ∃ der, chain.head? = some der ∧ X509.parse der = .ok leaf) ∧
    certificateMsg chain =
      Record.hsMsg 11 (u8 0 ++ vec24 (concatAll (chain.map fun c => vec24 c ++ be16 0))) ∧
    chExt acc 0 d =
      (Parser.run (vecOf16 serverNameEntry) d).map fun names => { acc with serverName := sniHost names }

/--SECONDARY SPEC
T48 — compatibility mode, SSL 2.0 hellos, and the second ClientHello (Appendix E.4, E.5, §4.2.2).
Proved by `LeanTLS.Requirements.T48_compat`.
-/
def T48_compat : Prop :=
  ∀ (hrr sh sealed b : ByteArray) (ch1 ch2 : ClientHello),
    Server.hrrSend hrr = plainRecords 22 0x0303 hrr ++ compatCCS ∧
    Server.shSend false sh sealed = plainRecords 22 0x0303 sh ++ compatCCS ++ sealed ∧
    Server.shSend true sh sealed = plainRecords 22 0x0303 sh ++ sealed ∧
    (hrr.size ≤ 2 ^ 14 → Server.hrrSend hrr = Server.record 22 hrr ++ compatCCS) ∧
    (sh.size ≤ 2 ^ 14 → Server.shSend false sh sealed = Server.record 22 sh ++ compatCCS ++ sealed) ∧
    (sh.size ≤ 2 ^ 14 → Server.shSend true sh sealed = Server.record 22 sh ++ sealed) ∧
    (Server.isHandshakeStart b = true ↔ byteAt b 0 = 22) ∧
    (0x80 ≤ (byteAt b 0).toNat → Server.isHandshakeStart b = false) ∧
    (checkSecondHello ch1 ch2 = none ↔
      ch2.serverName = ch1.serverName ∧ ch2.sigAlgs = ch1.sigAlgs ∧
        ch2.sigAlgsCert = ch1.sigAlgsCert) ∧
    (checkSecondHello ch1 ch2 ≠ none → checkSecondHello ch1 ch2 = some 47)

end LeanTLS.Requirements.Spec
