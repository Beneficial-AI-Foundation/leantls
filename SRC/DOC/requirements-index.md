# Requirements index (T1–T105)

Every `T<n>` theorem of the RFC 9846 requirement files, with its file and topic. The theorems
quote the RFC sentences in their docstrings and are about the functions the binaries call;
`SRC/DOC/rfc9846-musts.csv` maps each RFC 9846 sentence to the theorems that cover it (section
numbers are RFC 9846's; `SRC/DOC/rfc8446-musts.csv` is the earlier RFC 8446 table, kept as history). Numbers T55–T58
were not used by any stream.

Files: `R` = `LeanTLS/Requirements.lean`, `S` = `LeanTLS/Requirements/Srv.lean`,
`E` = `LeanTLS/Requirements/Engine.lean`, `P` = `LeanTLS/Requirements/Prim.lean`,
`M` = `LeanTLSMath/Requirements.lean` (proof-only library with Mathlib; no executable imports it),
`C` = `LeanTLS/Requirements/CT.lean` (side channels: secrets on fixed-width digits; not RFC 9846 sentences),
`N` = `LeanTLS/Requirements/Rfc9846.lean` (requirements new or changed in RFC 9846, and the server's private keys).

| T | file | topic | theorems |
|---|---|---|---|
| T1 | R | per-record nonce (§5.3) | `T1_nonce` |
| T2 | R | sequence numbers start at zero (§5.3) | `T2_ofSecret`, `T2_seal`, `T2_seal_none`, `T2_open`, `T2_writes`, `T2_no_nonce_reuse` |
| T3 | R | record length limits (§5.1, §5.2) | `T3_record_length` |
| T4 | R | AEAD failure (§5.2) | `T4_bad_record_mac`, `T4_released_only_if_authentic` |
| T5 | R | inner plaintext (§5.2, §5.4) | `T5_inner_plaintext`, `T5_all_zero`, `T5_too_long` |
| T6 | R | no empty handshake or alert fragments (§5.1, §5.4) | `T6_no_empty_fragments`, `T6_plain_fragment` |
| T7 | R | what a protected record looks like on the wire (§5.1, §5.2, §5.4) | `T7_record_format`, `T7_alert_sealed`, `T7_sent_length` |
| T8 | R | change_cipher_spec and unexpected records (§5) | `T8_ccs`, `T8_hs_ccs`, `T8_unexpected_record`, `T8_unexpected_inner` |
| T9 | R | after the handshake: what is released, alerts, closure (§5.1, §5.2, §6, §6.1) | `T9_data`, `T9_bad_record_mac`, `T9_close_notify`, `T9_eof`, `T9_read_contract`, `T9_no_interleave`, `T9_read_outcome` |
| T10 | R | HKDF-Expand-Label encodes `HkdfLabel` exactly (§7.1) | `T10_hkdfLabel` |
| T11 | R | the key schedule computes the RFC formulas (§7.1, §7.2, §7.3, §4.5.4) | `T11_key_schedule` |
| T12 | R | the client accepts a ServerHello only if (§4.2.3, §4.2.4, §4.3, §4.3.1, §4.3.8, Appendix E.5): | `T12_serverHello_accepted` |
| T13 | R | downgrade protection (§4.2.3) | `T13_downgrade`, `T13_tls12`, `T13_ssl3` |
| T14 | R | HelloRetryRequest (§4.2.4, §4.3.8, §4.3.2) | `T14_second_hrr`, `T14_retry`, `T14_no_change` |
| T15 | R | handshake message order (§4, §4.4.1, §4.5.3, Appendix A) | `T15_order`, `T15_unexpected`, `T15_flight` |
| T16 | R | Finished verification (§4.5.4) | `T16_finished` |
| T17 | R | CertificateVerify (§4.5.3) | `T17_certificate_verify` |
| T18 | R | the server's Certificate message (§4.5.2, §4.5.2.4) | `T18_certificate`, `T18_empty`, `T18_entry_extension` |
| T19 | R | extension rules (§4.3, §4.4.1) | `T19_extensions` |
| T20 | R | KeyUpdate and other post-handshake messages (§4.7.3, §5.1, §4.7.2, §4.6, §4.2.2) | `T20_post_handshake` |
| T21 | R | X25519 shared secret checks (§7.4.2, §4.3.8.2) | `T21_x25519` |
| T22 | R | what the client offers (§4.2.2, §4.3.1, §4.3.3, §4.3.8, §9.1, Appendix E.5) | `T22_client_hello`, `T22_no_sni_for_ip` |
| T23 | R | what the server accepts (§4.2.1, §4.2.2, §4.3, §4.3.1, §4.3.3, §4.3.8, §4.5.3, §9.2, Appendix E.5) | `T23_server_accepts`, `T23b_server_refuses`, `T23c_server_alerts`, `T23c_no_group`, `T23d_hrr`, `T23d_retry_only`, `T23e_second_hello`, `T23f_skip_early`, `T23f_no_skip` |
| T24 | R | the server's flight (§4.4.1, §4.5.1–§4.5.4, §4.3.3) | `T24_server_flight` |
| T25 | R | ServerHello and EncryptedExtensions as sent (§4.2.3, §4.3, §4.3.1, App. E.4) | `T25_server_hello`, `T25b_hello_retry` |
| T26 | R | the server's message order (§4, §4.5.4, §5.1, Appendix A.2) | `T26_server_order` |
| T27 | R | the alerts LeanTLS sends (§6, §6.2, §4.7.2) | `T27_alerts` |
| T28 | R | one engine; the binaries run it; nothing persists between connections | `T28_engine` |
| T29 | R | the client's flights | `T29_flights` |
| T30 | R | fresh randomness | `T30_random` |
| T31 | R | keys and sequence numbers over whole connections | `T31_seal_inv` |
| T32 | R | KeyUpdate | `T32_key_update` |
| T33 | R | alerts, close, failure, end of data, deadlines | `T33_deadline` |
| T34 | R | every record sent is well-formed | `T34_records` |
| T35 | R | DER (X.690 §8.1, §10; RFC 5280 §4.1: certificates are DER encoded) | `T35_der` |
| T36 | R | the certificate (RFC 5280 §4.1, §4.1.1.2, §4.1.2.5) | `T36_certificate` |
| T37 | R | extensions fail closed (RFC 5280 §4.2) | `T37_extensions` |
| T38 | R | certificate keys (RFC 9846 §4.3.3; RFC 3279 §2.3.1; RFC 5480 §2.1.1) | `T38_keys` |
| T39 | R | elliptic curve points (RFC 9846 §4.3.8.2, §7.4.2; SEC1 §2.3.3–2.3.4) | `T39_ec_points` |
| T40 | R | certification path (RFC 5280 §6.1, §4.2.1.9, §4.2.1.10, §4.2.1.12) | `T40_path`, `T40b_work` |
| T41 | R | certificate signature algorithms (RFC 9846 §4.5.2.4, §4.3.3, §9.1) | `T41_sig_algs`, `T41b_bad_certificate` |
| T42 | S | the client's view of a flight with or without a CertificateRequest (§4.4.2, §4.3, Appendix A.1) | `T42_flight`, `T42_final`, `T42_cert_request` |
| T43 | S | the certificate the server uses (§4.3.3, §4.5.2.2) | `T43_server_identity`, `T43_refuse`, `T43_chain_info` |
| T44 | S | signature_algorithms_cert is sent, read and used (§4.3.3, §9.2) | `T44_sig_algs_cert`, `T44_client_verifies` |
| T45 | S | unrecognized cipher suites are ignored (§4.2.2) | `T45_suites`, `T45_legacy_version`, `T45_unknown_exts` |
| T46 | S | handshake and alert fragments as sent (§5.1) | `T46_fragments`, `T46_app_data`, `T46_record_headers` |
| T47 | S | missing_extension (§9.2) | `T47_missing_extension`, `T47_certificates_sni` |
| T48 | S | compatibility mode, SSL 2.0 hellos, and the second ClientHello (Appendix E.4, E.5, §4.2.2) | `T48_compat` |
| T49 | R | AES-128 (FIPS 197), the block cipher of TLS_AES_128_GCM_SHA256 (§9.1, Appendix B.4) | `T49_aes` |
| T50 | R | AES-128-GCM as the record layer's AEAD (§5.2, Appendix B.4; SP 800-38D) | `T50_gcm` |
| T51 | R | cipher suite negotiation with both suites (§4.2.1, §4.2.2, §4.2.3, §4.2.4, §9.1) | `T51_suites` |
| T52 | R | the record layer with either suite (§5.2, §5.3, §5.5, §7.3, Appendix B.4) | `T52_record` |
| T53 | R | the server's certificate list (RFC 9846 §4.5.2) | `T53_server_identity` |
| T54 | R | the server certificate is X.509 v3 (RFC 9846 §4.5.2.2) | `T54_x509v3` |
| T59 | R | the AEADs and the tag comparison | `T59_aead_trace` |
| T60 | R | elliptic-curve secrets | `T60_ecc_trace` |
| T61 | R | RSA private exponentiation | `T61_rsa_trace` |
| T62 | R | SHA-256, SHA-384 and SHA-512 are FIPS 180-4's (FIPS 180-4 §5, §6.2, §6.4, §6.5) | `T62_sha2` |
| T63 | R | RSA signature verification is RFC 8017's (§8.1.2, §8.2.2, §9.1, §9.2, §B.2.1) | `T63_rsa_verify` |
| T64 | R | ECDSA verification on P-256, P-384 and P-521 (SEC 1 §4.1.4, FIPS 186-5 §6.4.2, SEC 1 §2.2.1, §2.3.3–2.3.4, … | `T64_ecdsa` |
| T65 | R | PEM bundles and base64 (RFC 7468 §2–3, §5.2; RFC 4648 §4) | `T65_pem` |
| T66 | R | distinguished-name matching and name constraints along the path (RFC 5280 §7.1, §6.1.3 (b),(c), §4.2.1.10) | `T66_names` |
| T67 | R | private keys (RFC 8017 A.1.2, RFC 5915 §3, RFC 5208 §5 / RFC 5958 §2) | `T67_private_keys` |
| T68 | R | every certificate signature path building accepts is a valid signature (RFC 5280 §6.1.3 (a)(1), RFC 8017 … | `T68_cert_signatures` |
| T69 | E | change_cipher_spec during the client handshake (§5) | `T69_ccs`, `T69_records`, `T69_decisions` |
| T70 | E | the server's ClientHello reader (§4, §5, §5.1, §6) | `T70_client_hello`, `T70_finished` |
| T71 | E | what is sent ends at a record boundary; record versions (§5.1) | `T71_alignment` |
| T72 | E | the shape of a successful server handshake (§2, §4, §4.2.3, §4.5.4, Appendix F.5) | `T72_server_shape` |
| T73 | E | the client completes only after authenticating the server (§4.5, Appendix C.5, Appendix F.5) | `T73_client_connected`, `T73_encrypted_extensions` |
| T74 | E | after a fatal alert nothing more is sent or received (§6, §6.2) | `T74_failure` |
| T75 | E | records after the handshake; KeyUpdate (§4.7.3, §5, §5.1, §6) | `T75_after_handshake` |
| T76 | P | ChaCha20, Poly1305 and the ChaCha20-Poly1305 AEAD are RFC 8439's (§2.3–§2.8) | `T76_chacha_poly` |
| T77 | P | HMAC, HKDF, the key schedule, traffic keys and Finished (RFC 2104, RFC 5869, RFC 9846 §7.1–§7.3, §4.5.4) | `T77_hmac_hkdf` |
| T78 | P | X25519 is RFC 7748 §5's | `T78_x25519` |
| T79 | P | ECDHE with secp256r1 (RFC 9846 §7.4.2, §4.3.8.2; SEC 1 §3.2.2.1) | `T79_ecdh_p256`, `T79_digits` (the key share the binaries compute, on digits, is the same) |
| T80 | M | the elliptic-curve group law (SEC 1 §2.2.1), via Mathlib's Weierstrass curves | `T80_group_law` |
| T81 | M | the P-521 order is prime (kernel-checked ECPP certificate); n·G = O on P-256, P-384, P-521 | `T81_orders` |
| T82 | M | ECDSA signing is correct on P-256, P-384, P-521 (FIPS 186-5 §6.4.1, SEC 1 §4.1.3) | `T82_ecdsa_sign`, `T82_digits` (the P-256 signer the server calls, key as digits, verifies) |
| T83 | M | RSASSA-PSS signing is correct (RFC 8017 §8.1.1, §9.1.1), for keys with prime p, q | `T83_pss_sign` |
| T84 | P | extraneous certificates and any order (RFC 9846 §4.5.2; row 156) | `T84_any_order` |
| T85 | P | KeyUpdate before the new keys, over a whole read (RFC 9846 §4.7.3; row 209) | `T85_read_keys` |
| T86 | C | fixed-width prime-field arithmetic (GF(2²⁵⁵−19), P-256's GF(p), integers mod P-256's n) | `T86_field` |
| T87 | C | elliptic-curve double/add/scalar multiple with every exceptional case selected by masks, equal to `EC.Curve` and the SEC 1 law | `T87_complete` |
| T88 | C | X25519 on digits: equal to the `Nat` ladder, events the same for every key and u | `T88_x25519` |
| T89 | C | P-256 key shares, ECDH and key-pair checks on digits | `T89_p256` |
| T90 | C | ECDSA P-256 signing on digits: equal to `ecdsaSignRef`, constant events of the secret arithmetic | `T90_ecdsa` |
| T91 | C | every operation on a secret emits an event; the binaries compute the recorded run's result | `T91_ticks` |
| T92 | C | fixed scalar length: no dependence on leading zeros; no nonce blinding | `T92_fixed_length` |
| T93 | N | key shares are never reused; the receiver permits reuse (§4.3.8) | `T93_key_shares` |
| T94 | N | only TLS 1.3; legacy_version must be 0x0303, TLS 1.0/1.1 never negotiated (§4.2.2, §4.2.3, Appendix E.5) | `T94_versions` |
| T95 | N | NewSessionTicket is ignored by the client (§4.7.1) | `T95_new_session_ticket` |
| T96 | N | key usage limits: at most 2^24 records per key, KeyUpdate before the limit (§5.5) | `T96_key_usage` |
| T97 | N | KeyUpdate limits: no second update_requested, at most 2^48−4 updates (§4.7.3) | `T97_key_update_limits` |
| T98 | N | close_notify at level warning; user_canceled followed by close_notify and ignored on receipt (§6.1) | `T98_closure_alerts` |
| T99 | N | error alerts are fatal; general_error (§6, §6.2) | `T99_error_alerts` |
| T100 | N | corrected length bounds: ClientHello extensions ≥ 7 bytes, CertificateRequest extensions may be empty (§1.2, §4.2.2, §4.4.1) | `T100_length_bounds` |
| T101 | N | the transcript hash after HelloRetryRequest (§4.1) | `T101_transcript_hash` |
| T102 | N | second HelloRetryRequest → unexpected_message; ServerHello compression (§4.2.4, §4.2.3) | `T102_hello_checks` |
| T103 | N | supported_groups without duplicates; supported_versions lists only TLS 1.3 (§4.3.7, §4.3.1) | `T103_groups` |
| T104 | N | the RSA key loader's check is sound (n = pq, e·d ≡ 1 mod λ, CRT values); what T83 still assumes | `T104_rsa_key` |
| T105 | N | the long-term ECDSA key as octets and digits, range-checked by mask, signer proved (T82_digits) | `T105_ec_key_digits` |
