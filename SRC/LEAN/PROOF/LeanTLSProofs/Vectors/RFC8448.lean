import SPEC.LeanTLSSpec.Data.RFC8448
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.KeySchedule
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Messages
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.X25519
/-!
# Known-answer checks: `RFC8448`

The theorems of the former `LeanTLS/Spec/RFC8448.lean`; the data they are stated about is in
`SPEC/LeanTLSSpec/Data/RFC8448.lean`.
-/

namespace LeanTLS.Spec.RFC8448
open LeanTLS LeanTLS.TLS13

theorem x25519_rfc8448_pubkeys :
    X25519.publicKey clientSk = clientPk ∧ X25519.publicKey serverSk = serverPk := by
  decide +kernel

theorem x25519_rfc8448_shared :
    X25519.x25519 clientSk serverPk = sharedSecret := by
  decide +kernel

theorem handshake_secrets :
    let s := handshakeSecrets sharedSecret (clientHello ++ serverHello)
    s.handshake = hsSecret ∧ s.clientHs = cHsTraffic ∧ s.serverHs = sHsTraffic ∧
    s.master = masterSecret := by
  native_decide

theorem server_handshake_keys :
    trafficKeys sHsTraffic 16 = { key := serverHsKey, iv := serverHsIv } := by
  native_decide

theorem server_finished :
    finishedVerify sHsTraffic (clientHello ++ serverHello ++ encExts ++ certificate ++ certVerify) =
    body serverFinished := by
  native_decide

theorem client_finished :
    finishedVerify cHsTraffic
      (clientHello ++ serverHello ++ encExts ++ certificate ++ certVerify ++ serverFinished) =
    body clientFinished := by
  native_decide

theorem application_secrets :
    appSecrets masterSecret
      (clientHello ++ serverHello ++ encExts ++ certificate ++ certVerify ++ serverFinished) =
    (cApTraffic, sApTraffic) := by
  native_decide

theorem server_hello_parses :
    ((Parser.run parseServerHello (body serverHello)).toOption).map
      (fun sh => (sh.cipherSuite, sh.version, sh.keyShareGroup, sh.keyShare, sh.isHRR)) =
    some (0x1301, 0x0304, GROUP_X25519, serverPk, false) := by
  native_decide

/-- The coalesced server flight splits into EE, Certificate, CertificateVerify, Finished. -/
theorem server_flight_frames :
    (Record.parseHs serverFlight).map (·.1) = some 8 ∧
    serverFlight = encExts ++ certificate ++ certVerify ++ serverFinished := by
  native_decide

theorem certificate_parses :
    ((Parser.run parseCertificate (body certificate)).toOption).map List.length = some 1 := by
  native_decide

end LeanTLS.Spec.RFC8448

