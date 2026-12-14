import LeanTLS.Requirements
import LeanTLS.ServerIdentity
/-!
# RFC 9846 requirements T42–T48: certificate requests, the server's own chain,
# signature_algorithms_cert, ignored fields, record-layer sending rules

Continues `LeanTLS/Requirements.lean` (same conventions: each `T<n>` quotes the RFC sentences,
says what is proved, and about which function the connection code calls). Kept in its own file
so the parallel work on `Requirements.lean` merges cleanly.

All proofs are kernel-checked; no `native_decide`, no `sorry`, no new axioms.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record

/-! ## T42: CertificateRequest and the client's answer (§4.4.2, §4.5.2, Appendix A.1) -/

theorem authStep_cases (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (a a' : AuthFlight) (ty : Nat) (b : ByteArray) (h : authStep s v a ty b = .ok a') :
    (ty = 13 ∧ a.f.st = .waitCertCR ∧ a.certReq.isNone = true ∧
      ∃ ctx, checkCertificateRequest b = .ok ctx ∧
        a'.f = { a.f with transcript := a.f.transcript ++ hsMsg 13 b } ∧ a'.certReq = some ctx) ∨
    (¬ (ty = 13 ∧ a.f.st = .waitCertCR ∧ a.certReq.isNone = true) ∧
      flightStep s v a.f ty b = .ok a'.f ∧ a'.certReq = a.certReq) := by
  unfold authStep at h
  split at h
  · rename_i hc
    left
    obtain ⟨h1, h2, h3⟩ := hc
    split at h
    · cases h
    · rename_i ctx hctx
      cases h
      exact ⟨h1, h2, h3, ctx, hctx, rfl, rfl⟩
  · rename_i hc
    right
    split at h
    · rename_i f' hf
      cases h
      exact ⟨hc, hf, rfl⟩
    · cases h

/-- Position of a state in Appendix A.1's order. -/
def _root_.LeanTLS.CState.rank : CState → Nat
  | .waitEE => 0 | .waitCertCR => 1 | .waitCV => 2 | .waitFinished => 3 | .connected => 4

theorem clientStep_rank (st : CState) (ty : Nat) (st' : CState) (h : clientStep st ty = some st') :
    st'.rank = st.rank + 1 := by
  cases st <;> simp only [clientStep] at h <;> (try split at h) <;> (try cases h) <;> rfl

theorem flightRun_rank (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert)) :
    ∀ (f f' : Flight) (ms : List (Nat × ByteArray)), flightRun s v f ms = .ok f' →
      f'.st.rank = f.st.rank + ms.length
  | f, f', [], h => by
    simp only [flightRun, Except.ok.injEq] at h
    subst h; rfl
  | f, f', (ty, b) :: ms, h => by
    simp only [flightRun] at h
    split at h
    · cases h
    · rename_i f1 h1
      have r1 := clientStep_rank _ _ _ (flightStep_clientStep s v f f1 ty b h1)
      have r2 := flightRun_rank s v f1 f' ms h
      simp only [List.length_cons]
      omega

theorem authRun_some (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert)) :
    ∀ (a a' : AuthFlight) (ms : List (Nat × ByteArray)), a.certReq.isSome = true →
      authRun s v a ms = .ok a' → flightRun s v a.f ms = .ok a'.f ∧ a'.certReq = a.certReq
  | a, a', [], _, h => by
    simp only [authRun, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | a, a', (ty, b) :: ms, hs, h => by
    simp only [authRun] at h
    split at h
    · cases h
    · rename_i a1 h1
      rcases authStep_cases s v a a1 ty b h1 with ⟨_, _, hn, _⟩ | ⟨_, hf, hc⟩
      · cases hq : a.certReq <;> simp_all
      · have ih := authRun_some s v a1 a' ms (by rw [hc]; exact hs) h
        refine ⟨?_, ih.2.trans hc⟩
        simp only [flightRun, hf]
        exact ih.1

theorem authRun_split (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert)) :
    ∀ (a a' : AuthFlight) (ms : List (Nat × ByteArray)), a.certReq = none →
      authRun s v a ms = .ok a' →
      (a'.certReq = none ∧ flightRun s v a.f ms = .ok a'.f) ∨
      (∃ m1 cr m2 f1 ctx, ms = m1 ++ (13, cr) :: m2 ∧ flightRun s v a.f m1 = .ok f1 ∧
        f1.st = .waitCertCR ∧ checkCertificateRequest cr = .ok ctx ∧ a'.certReq = some ctx ∧
        flightRun s v { f1 with transcript := f1.transcript ++ hsMsg 13 cr } m2 = .ok a'.f)
  | a, a', [], hn, h => by
    simp only [authRun, Except.ok.injEq] at h
    subst h
    exact .inl ⟨hn, rfl⟩
  | a, a', (ty, b) :: ms, hn, h => by
    simp only [authRun] at h
    split at h
    · cases h
    · rename_i a1 h1
      rcases authStep_cases s v a a1 ty b h1 with
        ⟨hty, hst, _, ctx, hctx, hf, hc⟩ | ⟨_, hf, hc⟩
      · right
        have hr := authRun_some s v a1 a' ms (by simp [hc]) h
        refine ⟨[], b, ms, a.f, ctx, by simp [hty], rfl, hst, hctx, hr.2.trans hc, ?_⟩
        rw [← hf]; exact hr.1
      · rcases authRun_split s v a1 a' ms (hc.trans hn) h with
          ⟨h2, h3⟩ | ⟨m1, cr, m2, f1, ctx, e, h4, h5, h6, h7, h8⟩
        · left
          refine ⟨h2, ?_⟩
          simp only [flightRun, hf]
          exact h3
        · right
          refine ⟨(ty, b) :: m1, cr, m2, f1, ctx, by simp [e], ?_, h5, h6, h7, h8⟩
          simp only [flightRun, hf]
          exact h4

/-- **T42a — the client's view of a flight with or without a CertificateRequest (§4.4.2, §4.3,
Appendix A.1).** "A server which is authenticating with a certificate MAY optionally request a
certificate from the client. This message, if sent, MUST follow EncryptedExtensions." "The
"signature_algorithms" extension MUST be specified, and other extensions may optionally be
included if defined for this message. Clients MUST ignore unrecognized extensions."

Proved: if `authRun` (the flight loop of `connect`: `authStep` on each message until
`connected`) reaches `connected` from the transcript `t0`, then either no CertificateRequest was
received (`certReq = none`) and the run is exactly `flightRun`, so T15b (`T15_flight`) gives the
messages EncryptedExtensions, Certificate, CertificateVerify, Finished with all its checks; or the
messages were EncryptedExtensions, CertificateRequest, Certificate, CertificateVerify, Finished:
the CertificateRequest directly after EncryptedExtensions, accepted by `checkCertificateRequest`
(signature_algorithms present, no duplicate, no RFC 9846 extension the §4.3 table does not allow
in it, unrecognized ones ignored: T42c), its context recorded in `certReq`, and the rest checked
exactly as in T15b over a transcript that includes the CertificateRequest. -/
theorem T42_flight (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (t0 : ByteArray) (ms : List (Nat × ByteArray)) (a : AuthFlight)
    (h : authRun s v { f := { transcript := t0 } } ms = .ok a) (hc : a.f.st = .connected) :
    (a.certReq = none ∧ flightRun s v { transcript := t0 } ms = .ok a.f) ∨
    (∃ ee cr ctx cert cv fin, ms = [(8, ee), (13, cr), (11, cert), (15, cv), (20, fin)] ∧
      checkEncryptedExtensions ee = none ∧ checkCertificateRequest cr = .ok ctx ∧
      a.certReq = some ctx ∧
      (∃ certs, certificateChain cert = .ok certs ∧ certs ≠ [] ∧ a.f.certs = certs ∧
        ∀ val, v = some val → ∃ leaf, val certs = .ok leaf ∧ a.f.leaf = some leaf ∧
          checkCertVerify leaf.key (t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert) cv = none) ∧
      fin = finishedVerify s (t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert ++ hsMsg 15 cv) ∧
      a.f.transcript =
        t0 ++ hsMsg 8 ee ++ hsMsg 13 cr ++ hsMsg 11 cert ++ hsMsg 15 cv ++ hsMsg 20 fin) := by
  rcases authRun_split s v _ a ms rfl h with ⟨hn, hr⟩ |
    ⟨m1, cr, m2, f1, ctx, rfl, h1, hs1, hcr, hcq, h2⟩
  · exact .inl ⟨hn, hr⟩
  · right
    have r1 := flightRun_rank s v _ _ _ h1
    rw [hs1] at r1
    have r2 := flightRun_rank s v _ _ _ h2
    rw [hc] at r2
    simp only [CState.rank, hs1] at r1 r2
    rcases m1 with _ | ⟨⟨ty1, ee⟩, _ | ⟨_, _⟩⟩ <;>
      (simp only [List.length_cons, List.length_nil] at r1; try omega)
    rcases m2 with _ | ⟨⟨ty2, cert⟩, _ | ⟨⟨ty3, cv⟩, _ | ⟨⟨ty4, fin⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      (simp only [List.length_cons, List.length_nil] at r2; try omega)
    -- EncryptedExtensions
    simp only [flightRun] at h1
    split at h1
    · cases h1
    rename_i g1 hg1
    simp only [flightRun, Except.ok.injEq] at h1
    subst h1
    obtain ⟨rfl, hee, -, t1, c1, l1⟩ := flightStep_waitEE s v _ _ _ _ hg1 rfl
    -- Certificate
    simp only [flightRun] at h2
    split at h2
    · cases h2
    rename_i g2 hg2
    obtain ⟨rfl, ⟨certs, hcc, c2, hval⟩, s2, t2⟩ := flightStep_waitCert s v _ g2 _ _ hg2 hs1
    -- CertificateVerify
    split at h2
    · cases h2
    rename_i g3 hg3
    obtain ⟨rfl, hcv, s3, t3, c3, l3⟩ := flightStep_waitCV s v g2 g3 _ _ hg3 s2
    -- Finished
    split at h2
    · cases h2
    rename_i g4 hg4
    obtain ⟨rfl, hfin, -, t4, c4, l4⟩ := flightStep_waitFinished s v g3 g4 _ _ hg4 s3
    simp only [flightRun, Except.ok.injEq] at h2
    subst h2
    have hcne : certs ≠ [] := (certificateChain_ok _ _ hcc).1
    have hf := (ctEq_iff _ _).mp (by
      unfold checkFinished at hfin; split at hfin; · assumption
      · cases hfin)
    simp only at t1 t2
    refine ⟨ee, cr, ctx, cert, cv, fin, rfl, hee, hcr, hcq, ⟨certs, hcc, hcne, by rw [c4, c3, c2],
      ?_⟩, ?_, ?_⟩
    · intro val hv
      obtain ⟨l, hl, hl2⟩ := hval val hv
      obtain ⟨l', hl', hcv'⟩ := hcv val hv
      rw [hl2] at hl'
      cases hl'
      exact ⟨l, hl, by rw [l4, l3, hl2], by rw [t2, t1] at hcv'; simpa using hcv'⟩
    · rw [hf, t3, t2, t1]
    · rw [t4, t3, t2, t1]

/-- **T42b — the client's answer to a CertificateRequest (§4.5.2, §4.5.4).** "The client MUST
send a Certificate message if and only if the server has requested client authentication via a
CertificateRequest message (Section 4.4.2). If the server requests client authentication but no
suitable certificate is available, the client MUST send a Certificate message containing no
certificates (i.e., with the "certificate_list" field having length 0). A Finished message MUST
be sent regardless of whether the Certificate message is empty." "[certificate_request_context:]
If this message is in response to a CertificateRequest, the value of
certificate_request_context in that message."

Proved: `clientFinalFlight` (what `connect` seals under the client handshake key and sends
after the server Finished) is, without a CertificateRequest (`certReq = none`, T42a), only the
Finished over the transcript; after one (`certReq = some ctx`), the Certificate
`vec8 ctx ‖ 00 00 00` (the request's context, an empty certificate_list: LeanTLS has no client
certificate, so none is suitable) followed by the Finished over the transcript including that
Certificate. No CertificateVerify is sent (the Certificate is empty). -/
theorem T42_final (clientHs : ByteArray) (a : AuthFlight) :
    (a.certReq = none →
      clientFinalFlight clientHs a = hsMsg 20 (finishedVerify clientHs a.f.transcript)) ∧
    (∀ ctx, a.certReq = some ctx →
      clientFinalFlight clientHs a = hsMsg 11 (vec8 ctx ++ be24 0) ++
        hsMsg 20 (finishedVerify clientHs (a.f.transcript ++ hsMsg 11 (vec8 ctx ++ be24 0)))) := by
  refine ⟨fun h => ?_, fun ctx h => ?_⟩
  · simp [clientFinalFlight, h]
  · simp [clientFinalFlight, h, emptyCertificate]

/-- **T42c — the CertificateRequest check (§4.3, §4.4.2, §9.3).** "The "signature_algorithms"
extension MUST be specified"; "Clients MUST ignore unrecognized extensions"; "There MUST NOT be
more than one extension of the same type in a given extension block"; "If an implementation
receives an extension which it recognizes and which is not specified for the message in which
it appears, it MUST abort the handshake with an "illegal_parameter" alert"; "In TLS 1.3, a client
receiving a CertificateRequest or NewSessionTicket MUST also ignore all unrecognized extensions."

Proved: `checkCertificateRequest` (called by `authStep`) refuses a body that does not parse as
`context<0..255> ‖ extensions<..2^16-1>` with `decode_error`; on the parsed entries, a repeated
type is `illegal_parameter`, a type RFC 9846 defines but does not allow in a CertificateRequest is
`illegal_parameter`, a missing signature_algorithms is `missing_extension`, and otherwise it
accepts (or refuses a malformed signature algorithm list with `decode_error`); the verdict
(`crExtCheck`) is the same for any two entry lists that agree on the types and on the data of
types 13 and 50 (`crExtCheck_congr`), so the contents of unrecognized extensions are never
read. A NewSessionTicket is ignored whatever its body (`postHandshake true 4`). -/
theorem T42_cert_request (body : ByteArray) (es es' : List (Nat × ByteArray)) (rest b : ByteArray) :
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
    postHandshake true 4 b rest = .ignore := by
  refine ⟨⟨fun e he => by simp [checkCertificateRequest, he],
    fun ctx es he => by unfold checkCertificateRequest; rw [he]; rfl⟩, fun hn => ?_, fun hn hx => ?_,
    fun hn hall h13 => ?_, crExtCheck_congr es es', by simp [postHandshake]⟩
  · simp [crExtCheck, hn]
  · have : (es.map (·.1)).any (fun t => rfc8446Exts.contains t && !crAllowed.contains t) = true := by
      obtain ⟨t, ht, h1, h2⟩ := hx
      exact List.any_eq_true.mpr ⟨t, ht, by simp [h1, h2]⟩
    simp only [crExtCheck, decide_eq_true hn, this, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
  · have : (es.map (·.1)).any (fun t => rfc8446Exts.contains t && !crAllowed.contains t) = false := by
      rw [List.any_eq_false]
      intro t ht
      have := hall t ht
      by_cases h1 : t ∈ rfc8446Exts <;> simp_all
    have h13' : (es.map (·.1)).contains 13 = false := by simpa using h13
    simp only [crExtCheck, decide_eq_true hn, this, h13', Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]

/-! ## T43: the server's own certificate chain (§4.3.3, §4.5.2.2) -/

/-- **T43 — the certificate the server uses (§4.3.3, §4.5.2.2).**
"The certificate MUST allow the key to be used for signing (i.e., the digitalSignature bit MUST
be set if the Key Usage extension is present) with a signature scheme indicated in the client's
"signature_algorithms"/"signature_algorithms_cert" extensions (see Section 4.3.3)." "All
certificates provided by the server MUST be signed by a signature algorithm advertised by the
client if it is able to provide such a chain (see Section 4.3.3). Certificates that are
self-signed or certificates that are expected to be trust anchors are not validated as part of
the chain and therefore MAY be signed with any algorithm." "If the server cannot produce a
certificate chain that is signed only via the indicated supported algorithms, then it SHOULD
continue the handshake by sending the client a certificate chain of its choice that may include
algorithms that are not known to be supported by the client. This fallback chain SHOULD NOT use
the deprecated SHA-1 hash algorithm in general, but MAY do so if the client's advertisement
permits it, and MUST NOT do so otherwise." "TLS 1.3 servers MUST NOT offer a SHA-1 signed
certificate unless no valid certificate chain can be produced without it (see Section 4.5.2.2)."

Proved for `serverDecide` (what `Server.acceptWith` decides with, on the first ClientHello, over
the identities the application lists for the SNI name, each described by `idInfoOf`): whenever
it does not answer with an alert, it has chosen an identity `x` with `selectIdentity`, and its
answer is `serverChoice` for `x`'s key scheme (T23, T23d apply; the chain sent is `x`'s chain,
`serverFlight`, T24). `x` is one of the candidates; its key signs with a scheme in the client's
signature_algorithms and its leaf allows digitalSignature; if any usable candidate's chain is
signed only with algorithms in `advertisedCert` (signature_algorithms_cert, else
signature_algorithms; self-issued certificates exempt), `x`'s is; if `x`'s chain uses SHA-1 (or
an algorithm not known to avoid it), then no usable candidate has an advertised chain free of
SHA-1, and if moreover `x`'s chain is a fallback (not advertised), no usable candidate is free
of SHA-1 at all and the client advertised a SHA-1 scheme. -/
theorem T43_server_identity (ch : ClientHello) (cands : List (α × IdInfo)) (c : Choice)
    (h : (serverDecide ch cands).2 = c) (hna : ∀ a, c ≠ .alert a) :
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
          sha1Permitted (advertisedCert ch.sigAlgs ch.sigAlgsCert) = true)) := by
  obtain ⟨x, hx, h1, h2⟩ := (serverDecide_spec ch cands).1 c h hna
  obtain ⟨m, k, a1, a2, a3⟩ := selectIdentity_some _ _ _ x hx
  simp only [IdInfo.keyOk, Bool.and_eq_true] at k
  exact ⟨x, h1, h2, m, k.1, k.2, a1, fun hs => ⟨(a2 hs).1, fun hc => ⟨(a2 hs).2 hc, a3 hc hs⟩⟩⟩

/-- **T43b — when the server refuses (§4.5.2.2, §4.2.1).** "If the server is unable to negotiate
a supported set of parameters ..., it MUST abort the handshake with either a "handshake_failure"
or "insufficient_security" fatal alert."
Proved: `selectIdentity` finds nothing exactly when every usable candidate's chain is neither
advertised nor SHA-1-free and the client did not advertise SHA-1 (so the server never refuses
while a chain the RFC lets it send exists; `selectIdentity_none`); then `serverDecide` answers
the alert `checkClientHello` gives, or `handshake_failure` (40) for a TLS 1.3 ClientHello that
passes it. Every alert `serverDecide` gives is one of 70, 47, 109, 40, 120. -/
theorem T43_refuse (ch : ClientHello) (cands : List (α × IdInfo)) :
    (selectIdentity ch.sigAlgs ch.sigAlgsCert cands = none ↔
      ∀ y ∈ cands, y.2.keyOk ch.sigAlgs = true →
        y.2.chainIn (advertisedCert ch.sigAlgs ch.sigAlgsCert) = false ∧ y.2.sha1Free = false ∧
        sha1Permitted (advertisedCert ch.sigAlgs ch.sigAlgsCert) = false) ∧
    (selectIdentity ch.sigAlgs ch.sigAlgsCert cands = none → checkClientHello ch = none →
      0x0304 ∈ ch.versions → serverDecide ch cands = (none, .alert 40)) ∧
    (∀ a, (serverDecide ch cands).2 = .alert a → a ∈ [70, 47, 109, 40, 120]) := by
  refine ⟨selectIdentity_none _ _ _, fun hn hc hv => ?_, (serverDecide_spec ch cands).2⟩
  simp [serverDecide, hn, hc, hv]

/-- **T43c — what the choice reads from a chain.** `idInfoOf` (applied by `Server.acceptWith`
to every identity's key scheme and DER chain) takes the leaf's keyUsage from `X509.parse` of the
first certificate (an identity whose leaf does not parse is never used), and for every
certificate `certInfoOf`: the SignatureSchemes of its signature algorithm (`sigSchemesOf`, the
table below) and whether it is self-issued; a certificate that does not parse matches no scheme
and counts as using SHA-1 (`CertInfo.sha1Free` is false for it). The table: sha1WithRSA →
rsa_pkcs1_sha1; sha256/384/512WithRSA → rsa_pkcs1_sha256/384/512; ecdsa-with-SHA1 → ecdsa_sha1;
ecdsa-with-SHA256/384/512 → ecdsa_secp256r1_sha256 / secp384r1_sha384 / secp521r1_sha512 (by the
hash, as OpenSSL matches chains); Ed25519, Ed448 → ed25519, ed448; RSASSA-PSS with hash
SHA-256/384/512 → rsa_pss_rsae_* and rsa_pss_pss_* with that hash; anything else → none. -/
theorem T43_chain_info (scheme : Nat) (chain : List ByteArray) (i : IdInfo) (pss : Option (RSA.Hash × Nat))
    (sl : Nat) (alg : String) :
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
      X509.OID_RSA_PSS] → sigSchemesOf alg pss = []) := by
  refine ⟨idInfoOf_some scheme chain i, fun der hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun ha => ?_⟩
  all_goals try (simp [sigSchemesOf, OID_RSA_SHA1, OID_RSA_SHA256, OID_RSA_SHA384,
    OID_RSA_SHA512, OID_ECDSA_SHA1, OID_ECDSA_SHA256, OID_ECDSA_SHA384, OID_ECDSA_SHA512,
    OID_ED25519, OID_ED448, X509.OID_RSA_PSS]; done)
  · unfold certInfoOf
    split
    · rename_i c hc; exact absurd hc (hd c)
    · rfl
  · simp only [List.mem_cons, not_or] at ha
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := ha
    simp [sigSchemesOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-! ## T44: signature_algorithms_cert (§4.3.3, §9.2, §9.3) -/

/-- **T44 — signature_algorithms_cert is sent, read and used (§4.3.3, §9.2).** "In the absence
of an application profile standard specifying otherwise, a TLS-compliant application MUST
implement the following TLS extensions: ... Signature Algorithms Certificate ("signature_
algorithms_cert"; Section 4.3.3) ..." "If no "signature_algorithms_cert" extension is present,
then the "signature_algorithms" extension also applies to signatures appearing in certificates."

Proved: the client's ClientHello (`clientHelloBody`, T22) carries signature_algorithms_cert =
`sigAlgsCert` (ECDSA P-256/SHA-256, P-384/SHA-384, RSASSA-PSS rsae SHA-256/384/512, PKCS#1 v1.5
SHA-256/384/512 last), with no MD5/SHA-1/SHA-224 and no DSA scheme, and lists it among the
offered extensions (so a server echoing it is answered by `extCheck`); the server's ClientHello
parser stores the list (`chExt` on type 50, its data parsed as a SignatureSchemeList, consumed
exactly); and the server's chain choice (T43) uses it when present and signature_algorithms
otherwise (`advertisedCert`). -/
theorem T44_sig_algs_cert (acc : ClientHello) (d : ByteArray) (sa l : List Nat) :
    sigAlgsCert = [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601] ∧
    (∀ s ∈ sigAlgsCert, 4 ≤ s / 256 ∧ s % 256 ≠ 2) ∧ 50 ∈ offeredExts ∧
    chExt acc 50 d = (Parser.run (vecOf16 Parser.n16) d).map (fun ss => { acc with sigAlgsCert := some ss }) ∧
    advertisedCert sa (some l) = l ∧ advertisedCert sa none = sa :=
  ⟨rfl, by decide, by decide, by simp [chExt], rfl, rfl⟩

/-- **T44b — the client supports every certificate signature scheme it advertises (§9.3,
§4.3.3).** "A client sending a ClientHello MUST support all parameters advertised in it."
Proved: every scheme in `sigAlgsCert` names (`sigSchemesOf`) a certificate signature algorithm
that `X509.verifyWith` (the certificate signature check of `X509.validate`, which `connect`
runs on the server's chain) verifies with the matching primitive: PKCS#1 v1.5 with
SHA-256/384/512, ECDSA P-256 with SHA-256 and P-384 with SHA-384, RSASSA-PSS with the
parameters' hash and salt length on an rsaEncryption key. (`verifyWith` also verifies ECDSA with
the other hash/curve pairs, which are not advertised; §4.5.2.2 lets a server send such a
fallback chain.) -/
theorem T44_client_verifies (pk : RSA.PublicKey) (pt m sg : ByteArray) (h : RSA.Hash) (sl : Nat) :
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
        X509.OID_RSA_PSS]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [X509.verifyWith, OID_RSA_SHA256, OID_RSA_SHA384, OID_RSA_SHA512,
    OID_ECDSA_SHA256, OID_ECDSA_SHA384, X509.OID_RSA_PSS, X509.OID_P256, X509.OID_P384,
    X509.curveOf, X509.rsaSigHash, X509.ecSigHash]; done)
  intro s hs
  simp only [sigAlgsCert, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨OID_ECDSA_SHA256, none, by decide, by simp⟩
  · exact ⟨OID_ECDSA_SHA384, none, by decide, by simp⟩
  · exact ⟨X509.OID_RSA_PSS, some (.sha256, 32), by decide, by simp⟩
  · exact ⟨X509.OID_RSA_PSS, some (.sha384, 48), by decide, by simp⟩
  · exact ⟨X509.OID_RSA_PSS, some (.sha512, 64), by decide, by simp⟩
  · exact ⟨OID_RSA_SHA256, none, by decide, by simp⟩
  · exact ⟨OID_RSA_SHA384, none, by decide, by simp⟩
  · exact ⟨OID_RSA_SHA512, none, by decide, by simp⟩

/-! ## T45: fields that are ignored (non-interference) -/

theorem checkClientHello_suites (ch : ClientHello) (s : List Nat) :
    checkClientHello { ch with suites := s } = checkClientHello ch := rfl

/-- The server's suite choice reads the client's list only through the suites it implements. -/
theorem pickSuite_suites (ch : ClientHello) (s : List Nat)
    (h : ∀ x ∈ supportedSuites, x ∈ s ↔ x ∈ ch.suites) :
    pickSuite { ch with suites := s } = pickSuite ch := by
  have hb : ∀ x ∈ supportedSuites, s.contains x = ch.suites.contains x := fun x hx => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h x hx
  have h1 := hb TLS_CHACHA20_POLY1305_SHA256 (by simp [supportedSuites])
  have h2 := hb TLS_AES_128_GCM_SHA256 (by simp [supportedSuites])
  unfold pickSuite supportedSuites
  simp only [List.find?, h1, h2]

theorem negotiate_suites (ch : ClientHello) (s : List Nat) (sc : Nat)
    (h : ∀ x ∈ supportedSuites, x ∈ s ↔ x ∈ ch.suites) :
    negotiate { ch with suites := s } sc = negotiate ch sc := by
  unfold negotiate pickGroup findShare
  simp only [pickSuite_suites ch s h]

/-- **T45a — unrecognized cipher suites are ignored (§4.2.2).** "If the list contains cipher
suites that the server does not recognize, support, or wish to use, the server MUST ignore those
cipher suites and process the remaining ones as usual."
Proved: the server's decisions (`serverChoice`, `serverChoice2`, `serverDecide`, the suite choice
`pickSuite` and the HelloRetryRequest suite check `checkRetrySuite`: what `serverAccept` acts on)
depend on the client's cipher suite list only through which of the suites LeanTLS implements
(`supportedSuites`: TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256) it contains: replacing
the list by any other with the same answer for those two changes nothing. (The parser reads any
list of 16-bit values.) -/
theorem T45_suites (ch : ClientHello) (s : List Nat) (sc g su : Nat) (cands : List (α × IdInfo))
    (h : ∀ x ∈ supportedSuites, x ∈ s ↔ x ∈ ch.suites) :
    serverChoice { ch with suites := s } sc = serverChoice ch sc ∧
    serverChoice2 { ch with suites := s } g sc = serverChoice2 ch g sc ∧
    serverDecide { ch with suites := s } cands = serverDecide ch cands ∧
    pickSuite { ch with suites := s } = pickSuite ch ∧
    checkRetrySuite su { ch with suites := s } = checkRetrySuite su ch := by
  have hn := fun sc => negotiate_suites ch s sc h
  have hc : ∀ sc, serverChoice { ch with suites := s } sc = serverChoice ch sc := by
    intro sc; simp only [serverChoice, checkClientHello_suites, hn]
  refine ⟨hc sc, ?_, ?_, pickSuite_suites ch s h, ?_⟩
  · unfold serverChoice2
    rw [checkClientHello_suites, hn]
  · unfold serverDecide
    dsimp only
    simp only [hc, checkClientHello_suites]
  · unfold checkRetrySuite
    rw [pickSuite_suites ch s h]

theorem checkClientHello_legacy (ch : ClientHello) (v : Nat)
    (h : v = 0x0303 ↔ ch.legacyVersion = 0x0303) :
    checkClientHello { ch with legacyVersion := v } = checkClientHello ch := by
  unfold checkClientHello
  dsimp only
  by_cases hv : v = 0x0303
  · have := h.mp hv
    simp only [hv, this, ne_eq, not_true_eq_false, ite_false]
  · have : ¬ ch.legacyVersion = 0x0303 := fun e => hv (h.mpr e)
    simp only [ne_eq, hv, this, not_false_eq_true, ite_true]

/-- **T45b — legacy_version is used only to refuse (RFC 9846 §4.2.2, §4.2.3, §4.3.1, E.5).**
"If this extension is present in the ClientHello, servers MUST NOT use the
ClientHello.legacy_version value for version negotiation and MUST use only the
"supported_versions" extension to determine client preferences." "If this extension is present,
clients MUST ignore the ServerHello.legacy_version value and MUST use only the
"supported_versions" extension to determine the selected version."
RFC 9846 adds: "A server which receives a legacy_version value not equal to 0x0303 MUST abort
the handshake with a "protocol_version" alert"; "A client which receives a TLS 1.3 ServerHello
with a legacy_version value not equal to 0x0303 MUST abort the handshake with a
"protocol_version" alert".
Proved: the server's decisions (`serverChoice`, `serverChoice2`, `serverDecide`) are unchanged
when legacy_version is replaced by any other value that is 0x0303 exactly when the old one was;
the client's (`helloStep`, on every ServerHello and HelloRetryRequest) when it is moreover on the
same side of 0x0300 (the uses: refusing anything but 0x0303, and F.5's refusal of 0x0300 and
below before supported_versions is looked at, both `protocol_version`; T94). The version itself
is decided by supported_versions (T12, T23). -/
theorem T45_legacy_version (ch : ClientHello) (sh : ServerHello) (v sc g grp : Nat)
    (cands : List (α × IdInfo)) (sid : ByteArray) (hrr : Option ServerHello)
    (h : v = 0x0303 ↔ ch.legacyVersion = 0x0303)
    (h' : (v ≤ 0x0300 ↔ sh.legacyVersion ≤ 0x0300) ∧ (v = 0x0303 ↔ sh.legacyVersion = 0x0303)) :
    serverChoice { ch with legacyVersion := v } sc = serverChoice ch sc ∧
    serverChoice2 { ch with legacyVersion := v } g sc = serverChoice2 ch g sc ∧
    serverDecide { ch with legacyVersion := v } cands = serverDecide ch cands ∧
    helloStep sid grp hrr { sh with legacyVersion := v } = helloStep sid grp hrr sh := by
  have hcc := checkClientHello_legacy ch v h
  have hn : ∀ sc, negotiate { ch with legacyVersion := v } sc = negotiate ch sc := fun _ => rfl
  have hc : ∀ sc, serverChoice { ch with legacyVersion := v } sc = serverChoice ch sc := by
    intro sc; simp only [serverChoice, hcc, hn]
  have hcommon : ∀ allowed, checkHelloCommon sid allowed { sh with legacyVersion := v } =
      checkHelloCommon sid allowed sh := by
    intro allowed
    unfold checkHelloCommon
    dsimp only
    by_cases a : v ≤ 0x0300
    · simp [a, h'.1.mp a]
    · have a' : ¬ sh.legacyVersion ≤ 0x0300 := fun e => a (h'.1.mpr e)
      by_cases b : v = 0x0303
      · simp [a, a', b, h'.2.mp b]
      · have b' : ¬ sh.legacyVersion = 0x0303 := fun e => b (h'.2.mpr e)
        simp [a, a', b, b']
  refine ⟨hc sc, ?_, ?_, ?_⟩
  · unfold serverChoice2
    rw [hcc, hn]
  · unfold serverDecide
    dsimp only
    simp only [hc, hcc]
  · unfold helloStep
    rw [hcommon, hcommon]
    rfl

/-- **T45c — unrecognized ClientHello extensions are ignored (§4.2.2, §4.3, §4.5.2.1, §9.3).**
"Servers MUST ignore unrecognized extensions." "TLS 1.3 servers MUST NOT act upon its
[status_request_v2's] presence or information in it when processing ClientHello messages; in
particular, they MUST NOT send the status_request_v2 extension in the EncryptedExtensions,
CertificateRequest, or Certificate messages. TLS 1.3 servers MUST be able to process
ClientHello messages that include it". "A server receiving a ClientHello MUST correctly ignore
all unrecognized cipher suites, extensions, and other parameters."

Proved: `parseClientHello` splits the extension block into entries (`extEntries`) and applies
them with `applyCHExts`; two entry lists that agree on every type and on the data of the types
the server parses (`chParsedExts`: server_name, supported_groups, signature_algorithms, ALPN,
supported_versions, signature_algorithms_cert, key_share) give the same ClientHello, hence the
same `serverDecide` (and everything `Server.acceptWith` does with the ClientHello apart from
hashing its bytes into the transcript, which §4.5.1 requires). status_request_v2 (17) is not
parsed; the server's EncryptedExtensions carries at most ALPN (T25), it sends no
CertificateRequest (T24: its flight is EncryptedExtensions, Certificate, CertificateVerify,
Finished), and every CertificateEntry it sends has an empty extension block. -/
theorem T45_unknown_exts (acc : ClientHello) (es es' : List (Nat × ByteArray))
    (cands : List (α × IdInfo)) (chain : List ByteArray)
    (h : SameExcept (· ∈ chParsedExts) es es') :
    applyCHExts acc es = applyCHExts acc es' ∧
    (applyCHExts acc es).map (serverDecide · cands) = (applyCHExts acc es').map (serverDecide · cands) ∧
    17 ∉ chParsedExts ∧
    certificateMsg chain =
      Record.hsMsg 11 (u8 0 ++ vec24 (concatAll (chain.map fun c => vec24 c ++ be16 0))) := by
  have he := applyCHExts_congr acc es es' h
  exact ⟨he, by rw [he], by decide, rfl⟩

/-! ## T46: what goes on the wire (§5, §5.1, Appendix E.5) -/

theorem sealAll_go_nonempty (ty : UInt8) (data : ByteArray) : ∀ (fuel off : Nat) (d : Dir)
    (acc out : ByteArray) (d' : Dir), off < data.size →
    Dir.sealAll.go ty data fuel off d acc = some (out, d') →
    ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧
      out = rs.foldl (· ++ ·) acc ∧ ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 16384
  | 0, off, d, acc, out, d', _, h => by
    simp only [Dir.sealAll.go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, by simp⟩
  | fuel + 1, off, d, acc, out, d', hoff, h => by
    have hsz : 0 < (data.extract off (off + min 16384 (data.size - off))).size ∧
        (data.extract off (off + min 16384 (data.size - off))).size ≤ 16384 := by
      simp only [ByteArray.size_extract]; omega
    simp only [Dir.sealAll.go] at h
    split at h
    · cases h
    · rename_i r d1 hs
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[data.extract off (off + min 16384 (data.size - off))], [r], ?_, rfl, ?_⟩
        · simp [sealRun, hs]
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hsz
      · rename_i hlt
        obtain ⟨cs, rs, h1, h2, h3⟩ :=
          sealAll_go_nonempty ty data fuel _ d1 _ out d' (by omega) h
        refine ⟨data.extract off (off + min 16384 (data.size - off)) :: cs, r :: rs, ?_, h2, ?_⟩
        · simp [sealRun, hs, h1]
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hsz
          · exact h3 c hc

theorem sealAll_single (d : Dir) (ty : UInt8) (data : ByteArray) (h0 : 0 < data.size)
    (h1 : data.size ≤ 16384) : d.sealAll ty data = d.seal ty data := by
  have hm : min 16384 (data.size - 0) = data.size := by omega
  have hx : data.extract 0 (0 + data.size) = data := by simp
  unfold Dir.sealAll
  simp only [Dir.sealAll.go, hm, hx]
  cases d.seal ty data with
  | none => rfl
  | some p =>
    obtain ⟨r, d'⟩ := p
    simp

/-- **T46a — handshake and alert fragments as sent (§5.1).** "Implementations MUST NOT send
zero-length fragments of Handshake types, even if those fragments contain padding." "Alert
messages (Section 6) MUST NOT be fragmented across records, and multiple alert messages MUST NOT
be coalesced into a single TLSPlaintext record. In other words, a record with an Alert type MUST
contain exactly one message."

Proved: `Dir.sealAll` (which seals the server's handshake flight, the client's last flight, every
KeyUpdate and every write) cuts non-empty data into chunks that are all non-empty and at most
2^14 bytes, one record each (`sealRun`); data of 1 to 2^14 bytes becomes exactly one record
(`Dir.seal`): so the close_notify `close` sends (`alertBody 0` through `sendStep`) is one record
holding one 2-byte alert, as is every other alert (`alertRecord`: plaintext `21 ‖ 0x0303 ‖ 2 ‖`
the 2-byte body, or `Dir.seal` of the 2-byte body, T7b; a user_canceled is a record of its own
followed by a close_notify record, RFC 9846 §6.1); and a received alert record is accepted
(`closeNotify`, `peerAlert`) only when its content is exactly 2 bytes (`parseAlert`). The
plaintext ServerHello, HelloRetryRequest and ClientHello records are whole non-empty messages. -/
theorem T46_fragments (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir) (a : Nat)
    (c : ByteArray) :
    (d.sealAll ty data = some (out, d') → 0 < data.size →
      ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧
        out = concatAll rs ∧ ∀ c ∈ cs, 0 < c.size ∧ c.size ≤ 2 ^ 14) ∧
    (0 < data.size → data.size ≤ 2 ^ 14 → d.sealAll ty data = d.seal ty data) ∧
    d.sealAll 21 (alertBody a) = d.seal 21 (alertBody a) ∧ (alertBody a).size = 2 ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    ((∃ x, parseAlert c = some x) ↔ c.size = 2) := by
  have hab : (alertBody a).size = 2 := by simp [alertBody, ByteArray.size_append]
  refine ⟨fun h hp => ?_, fun h0 h1 => sealAll_single d ty data h0 h1,
    sealAll_single d 21 _ (by omega) (by omega), hab, rfl, rfl, ?_⟩
  · obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_go_nonempty ty data _ _ d _ out d' hp h
    exact ⟨cs, rs, h1, h2, fun c hc => by have := h3 c hc; exact ⟨this.1, by omega⟩⟩
  · unfold parseAlert
    constructor
    · rintro ⟨x, hx⟩; split at hx
      · assumption
      · cases hx
    · intro h; simp [h]

/-- **T46b — application data is never sent unprotected (§5.1, §2).** "Note that Application
Data records MUST NOT be written to the wire unprotected."
Proved: what a write of application data sends (`Dir.sendStep 23`, which both `Conn.write`s
call through `sendRecord`/`sendRecords`) is the concatenation of records
`sealRecord key iv (seq + i) 23 chunkᵢ`, each the header `23 ‖ 0x0303 ‖ length` followed by
the AEAD encryption of the chunk under the direction's key (T7). -/
theorem T46_app_data (d d' : Dir) (data out : ByteArray) (h : Dir.sendStep 23 data d = (some out, d')) :
    ∃ (cs rs : List ByteArray), out = concatAll rs ∧ rs.length = cs.length ∧
      ∀ i (hi : i < cs.length),
        rs[i]? = some (sealRecord d.keys.key d.keys.iv (d.seq + i) 23 cs[i]) := by
  obtain ⟨cs, rs, h1, h2, _⟩ := sealAll_spec d 23 data out d' (sendStep_some _ _ _ _ _ h)
  obtain ⟨hl, _, _, hall⟩ := sealRun_spec _ d rs d' h1
  refine ⟨cs, rs, h2, by simpa using hl, fun i hi => ?_⟩
  have := (hall i (by simpa using hi)).2
  simpa using this

/-- **T46c — record types and versions sent (§5, §5.1, Appendix E.5).** "Implementations MUST NOT
send record types not defined in this document unless negotiated by some extension."
"Implementations MUST NOT send any records with a version less than 0x0300."
Proved: the records LeanTLS builds are: protected records (`sealRecord`: type 23, version
0x0303; T7), plaintext alerts (`alertRecord none`: type 21, 0x0303), the server's plaintext
handshake records (`plainRecords 22 0x0303`, used by `hrrSend` and `shSend`: type 22, 0x0303;
a message of at most 2^14 bytes is the single record `Server.record 22`), the client's
ClientHello records (`chRecord`: type 22, 0x0301 for the first, 0x0303 after a
HelloRetryRequest; one record for at most 2^14 bytes, more for a second ClientHello with a large
cookie) and the compatibility CCS (`compatCCS`: type 20, 0x0303, the byte 1). That these are all
the records `connect`, `Server.acceptWith` and both `Conn`s send, each well-formed, is no longer
checked by reading: it is T34 (`clientConnect_good`, `serverAccept_good`, `Good.run_out`). -/
theorem T46_record_headers (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c body ch : ByteArray)
    (a : Nat) :
    sealRecord key iv seq ty c = u8 23 ++ be16 0x0303 ++ be16 (c.size + 17) ++
      AEAD.sealMsg key (nonce iv seq) (header (c.size + 17)) (inner c ty 0) ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    Server.record 22 body = u8 22 ++ be16 0x0303 ++ be16 body.size ++ body ∧
    (body.size ≤ 2 ^ 14 → plainRecords 22 0x0303 body = Server.record 22 body) ∧
    chRecord true ch = plainRecords 22 0x0301 ch ∧ chRecord false ch = plainRecords 22 0x0303 ch ∧
    (ch.size ≤ 2 ^ 14 → chRecord true ch = u8 22 ++ be16 0x0301 ++ be16 ch.size ++ ch) ∧
    (ch.size ≤ 2 ^ 14 → chRecord false ch = u8 22 ++ be16 0x0303 ++ be16 ch.size ++ ch) ∧
    compatCCS = u8 20 ++ be16 0x0303 ++ be16 1 ++ u8 1 :=
  ⟨sealRecord_eq key iv seq ty c, rfl, rfl, rfl, fun h => Model.plainRecords_one 22 0x0303 body h, rfl, rfl,
   fun h => Model.plainRecords_one 22 0x0301 ch h, fun h => Model.plainRecords_one 22 0x0303 ch h, rfl⟩

/-! ## T47: certificates sent, server_name, missing extensions (§4.5.2, §9.2) -/

theorem checkClientHello_serverDecide (ch : ClientHello) (cands : List (α × IdInfo)) (a : Nat)
    (h : checkClientHello ch = some a) :
    (serverDecide ch cands).2 = .alert a ∧ ∀ sc, serverChoice ch sc = .alert a := by
  have hc : ∀ sc, serverChoice ch sc = .alert a := fun sc => by simp [serverChoice, h]
  refine ⟨?_, hc⟩
  unfold serverDecide
  split
  · exact hc _
  · simp [h]

/-- **T47a — missing_extension (§9.2).** "If not containing a "pre_shared_key" extension, it
MUST contain both a "signature_algorithms" extension and a "supported_groups" extension. If
containing a "supported_groups" extension, it MUST also contain a "key_share" extension, and
vice versa." "Servers receiving a ClientHello which does not conform to these requirements MUST
abort the handshake with a "missing_extension" alert."
Proved: for a TLS 1.3 ClientHello with legacy_version 0x0303, compression `[0]` and no
repeated extension, each of the three violations (no signature_algorithms; neither
pre_shared_key nor supported_groups; supported_groups without key_share or key_share without
supported_groups) makes `serverDecide` (and `serverChoice` for any scheme) answer
missing_extension (109). -/
theorem T47_missing_extension (ch : ClientHello) (cands : List (α × IdInfo))
    (h1 : ch.legacyVersion = 0x0303) (hv : 0x0304 ∈ ch.versions) (hc : ch.compression.toList = [0])
    (hn : ch.extTypes.Nodup)
    (hviol : 13 ∉ ch.extTypes ∨ (13 ∈ ch.extTypes ∧ 41 ∉ ch.extTypes ∧ 10 ∉ ch.extTypes) ∨
      (13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
        ¬ (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes))) :
    (serverDecide ch cands).2 = .alert 109 ∧ ∀ sc, serverChoice ch sc = .alert 109 := by
  apply checkClientHello_serverDecide
  have hl : ¬ ch.legacyVersion ≠ 0x0303 := by simp [h1]
  rcases hviol with h13 | ⟨h13, h41, h10⟩ | ⟨h13, h4110, hx⟩
  · simp [checkClientHello, hl, hv, hc, hn, h13]
  · simp [checkClientHello, hl, hv, hc, hn, h13, h41, h10]
  · have hne : (ch.extTypes.contains 10 != ch.extTypes.contains 51) = true := by
      by_cases a : 10 ∈ ch.extTypes <;> by_cases b : 51 ∈ ch.extTypes <;> simp_all
    have hA : (!ch.extTypes.contains 41 && !ch.extTypes.contains 10) = false := by
      rcases h4110 with x | x <;> simp [x]
    have h13' : (!ch.extTypes.contains 13) = false := by simpa using h13
    have hv' : (!ch.versions.contains 0x0304) = false := by simpa using hv
    have hc' : (ch.compression.toList != [0]) = false := by simp [hc]
    have hn' : (!decide ch.extTypes.Nodup) = false := by simp [hn]
    unfold checkClientHello
    rw [if_neg hl, hv', if_neg Bool.false_ne_true, hc', if_neg Bool.false_ne_true, hn',
      if_neg Bool.false_ne_true, h13', if_neg Bool.false_ne_true, hA, if_neg Bool.false_ne_true,
      hne, if_pos rfl]

/-- **T47b — the end-entity certificate first, no certificate extensions, server_name (§4.5.2,
§9.2).** "The sender's certificate MUST come in the first CertificateEntry in the list."
"[S]ervers ... with the exception of the end-entity certificate which MUST be first."
"Extensions in the Certificate message from the server MUST correspond to ones from the
ClientHello message." "Additionally, all implementations MUST support the use of the
"server_name" extension with applications capable of using it."
Proved: the client takes the first certificate as the end-entity certificate: what
`X509.validate` (run by `connect` on the server's chain) returns is the parse of the head of the
list; the server's Certificate message (`certificateMsg`, of the chosen identity's chain, whose
head is the leaf `Identity.ofPem` matched to the key, `Spec.identity_ofPem_matches`) has an empty
extension block in every entry, so it never carries an extension the client did not ask for; the
server reads server_name (`chExt` on type 0: the ServerNameList, its first host_name entry as
UTF-8, `sniHost`), and `Server.acceptWith` passes it to the application's identity callback and
keeps it in `Conn.serverName`; the client sends it for every DNS name (T22b). -/
theorem T47_certificates_sni (roots : List X509.Cert) (chain : List ByteArray) (host : String)
    (now : Int) (leaf : X509.Cert) (acc : ClientHello) (d : ByteArray) :
    (X509.validate roots chain host now = .ok leaf →
      ∃ der, chain.head? = some der ∧ X509.parse der = .ok leaf) ∧
    certificateMsg chain =
      Record.hsMsg 11 (u8 0 ++ vec24 (concatAll (chain.map fun c => vec24 c ++ be16 0))) ∧
    chExt acc 0 d =
      (Parser.run (vecOf16 serverNameEntry) d).map fun names => { acc with serverName := sniHost names } := by
  refine ⟨fun h => ?_, rfl, by simp [chExt]⟩
  unfold X509.validate at h
  split at h
  · cases h
  · rename_i der hd
    split at h
    · cases h
    · rename_i l hl
      split at h
      · cases h
      · split at h
        · cases h
          exact ⟨der, hd, hl⟩
        · cases h

/-! ## T48: middlebox compatibility, SSL 2.0, the second ClientHello (Appendix E.4, E.5, §4.2.2) -/

/-- **T48 — compatibility mode, SSL 2.0 hellos, and the second ClientHello (Appendix E.4, E.5,
§4.2.2).** "Either side can send change_cipher_spec at any time during the handshake, as they
must be ignored by the peer, but if the client sends a non-empty session ID, the server MUST
send the change_cipher_spec as described in this appendix." "The server sends a dummy
change_cipher_spec record immediately after its first handshake message. This may either be
after a ServerHello or a HelloRetryRequest." "Implementations MUST NOT negotiate TLS 1.3 or
later using an SSL version 2.0 compatible CLIENT-HELLO." "[In the second ClientHello] the client
MUST send the same ClientHello without modification, except as follows: ..."

Proved: the server's first handshake message is followed by exactly one compatibility CCS,
whatever the session id: `hrrSend` (what `serverAccept` sends for a HelloRetryRequest) is the
HelloRetryRequest's records then `compatCCS`; `shSend` (sent with the ServerHello) puts
`compatCCS` right after the ServerHello's records unless it already followed a HelloRetryRequest
(for a message of at most 2^14 bytes those records are the single record `Server.record 22`).
`isHandshakeStart` (the first test in `serverAccept`; otherwise the bytes are returned as
`.plain`, no handshake)
holds only for a first byte 22, so an SSL 2.0 CLIENT-HELLO (first byte ≥ 0x80) is never
negotiated. `checkSecondHello` (applied to the second ClientHello) accepts it only with the same
server_name, signature_algorithms and signature_algorithms_cert as the first, so the identity
chosen for the first ClientHello's name is the one for the name `Conn.serverName` reports
(the second ClientHello's). -/
theorem T48_compat (hrr sh sealed b : ByteArray) (ch1 ch2 : ClientHello) :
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
    (checkSecondHello ch1 ch2 ≠ none → checkSecondHello ch1 ch2 = some 47) := by
  refine ⟨rfl, rfl, by simp [Server.shSend],
    fun h => by rw [Server.hrrSend, Model.plainRecords_one 22 0x0303 hrr h]; rfl,
    fun h => by rw [Server.shSend, Model.plainRecords_one 22 0x0303 sh h]; rfl,
    fun h => by simp [Server.shSend, Model.plainRecords_one 22 0x0303 sh h, Server.record],
    by simp [Server.isHandshakeStart], fun hb => ?_, ?_, ?_⟩
  · cases h : Server.isHandshakeStart b
    · rfl
    · simp only [Server.isHandshakeStart, beq_iff_eq] at h
      rw [h] at hb
      exact absurd hb (by decide)
  · unfold checkSecondHello
    split <;> simp_all
  · unfold checkSecondHello
    split <;> simp_all

end LeanTLS.Requirements
