import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLS.Requirements
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Rfc9846.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T1_nonce : LeanTLS.Requirements.Spec.T1_nonce := @LeanTLS.Requirements.T1_nonce

theorem T2_ofSecret : LeanTLS.Requirements.Spec.T2_ofSecret := @LeanTLS.Requirements.T2_ofSecret

theorem T2_seal : LeanTLS.Requirements.Spec.T2_seal := @LeanTLS.Requirements.T2_seal

theorem T2_seal_none : LeanTLS.Requirements.Spec.T2_seal_none := @LeanTLS.Requirements.T2_seal_none

theorem T2_open : LeanTLS.Requirements.Spec.T2_open := @LeanTLS.Requirements.T2_open

theorem T2_writes : LeanTLS.Requirements.Spec.T2_writes := @LeanTLS.Requirements.T2_writes

theorem T2_no_nonce_reuse : LeanTLS.Requirements.Spec.T2_no_nonce_reuse := @LeanTLS.Requirements.T2_no_nonce_reuse

theorem T3_record_length : LeanTLS.Requirements.Spec.T3_record_length := @LeanTLS.Requirements.T3_record_length

theorem T4_bad_record_mac : LeanTLS.Requirements.Spec.T4_bad_record_mac := @LeanTLS.Requirements.T4_bad_record_mac

theorem T4_released_only_if_authentic : LeanTLS.Requirements.Spec.T4_released_only_if_authentic := @LeanTLS.Requirements.T4_released_only_if_authentic

theorem T5_inner_plaintext : LeanTLS.Requirements.Spec.T5_inner_plaintext := @LeanTLS.Requirements.T5_inner_plaintext

theorem T5_all_zero : LeanTLS.Requirements.Spec.T5_all_zero := @LeanTLS.Requirements.T5_all_zero

theorem T5_too_long : LeanTLS.Requirements.Spec.T5_too_long := @LeanTLS.Requirements.T5_too_long

theorem T6_no_empty_fragments : LeanTLS.Requirements.Spec.T6_no_empty_fragments := @LeanTLS.Requirements.T6_no_empty_fragments

theorem T6_plain_fragment : LeanTLS.Requirements.Spec.T6_plain_fragment := @LeanTLS.Requirements.T6_plain_fragment

theorem T7_record_format : LeanTLS.Requirements.Spec.T7_record_format := @LeanTLS.Requirements.T7_record_format

theorem T7_alert_sealed : LeanTLS.Requirements.Spec.T7_alert_sealed := @LeanTLS.Requirements.T7_alert_sealed

theorem T7_alert_sealed_user_canceled : LeanTLS.Requirements.Spec.T7_alert_sealed_user_canceled := @LeanTLS.Requirements.T7_alert_sealed_user_canceled

theorem T7_sent_length : LeanTLS.Requirements.Spec.T7_sent_length := @LeanTLS.Requirements.T7_sent_length

theorem T8_ccs : LeanTLS.Requirements.Spec.T8_ccs := @LeanTLS.Requirements.T8_ccs

theorem T8_hs_ccs : LeanTLS.Requirements.Spec.T8_hs_ccs := @LeanTLS.Requirements.T8_hs_ccs

theorem T8_unexpected_record : LeanTLS.Requirements.Spec.T8_unexpected_record := @LeanTLS.Requirements.T8_unexpected_record

theorem T8_unexpected_inner : LeanTLS.Requirements.Spec.T8_unexpected_inner := @LeanTLS.Requirements.T8_unexpected_inner

theorem T9_data : LeanTLS.Requirements.Spec.T9_data := @LeanTLS.Requirements.T9_data

theorem T9_bad_record_mac : LeanTLS.Requirements.Spec.T9_bad_record_mac := @LeanTLS.Requirements.T9_bad_record_mac

theorem T9_close_notify : LeanTLS.Requirements.Spec.T9_close_notify := @LeanTLS.Requirements.T9_close_notify

theorem T9_eof : LeanTLS.Requirements.Spec.T9_eof := @LeanTLS.Requirements.T9_eof

theorem T9_read_contract : LeanTLS.Requirements.Spec.T9_read_contract := @LeanTLS.Requirements.T9_read_contract

theorem T9_no_interleave : LeanTLS.Requirements.Spec.T9_no_interleave := @LeanTLS.Requirements.T9_no_interleave

theorem T9_read_outcome : LeanTLS.Requirements.Spec.T9_read_outcome := @LeanTLS.Requirements.T9_read_outcome

theorem T10_hkdfLabel : LeanTLS.Requirements.Spec.T10_hkdfLabel := @LeanTLS.Requirements.T10_hkdfLabel

theorem T11_key_schedule : LeanTLS.Requirements.Spec.T11_key_schedule := @LeanTLS.Requirements.T11_key_schedule

theorem T12_serverHello_accepted : LeanTLS.Requirements.Spec.T12_serverHello_accepted := @LeanTLS.Requirements.T12_serverHello_accepted

theorem T13_downgrade : LeanTLS.Requirements.Spec.T13_downgrade := @LeanTLS.Requirements.T13_downgrade

theorem T13_tls12 : LeanTLS.Requirements.Spec.T13_tls12 := @LeanTLS.Requirements.T13_tls12

theorem T13_ssl3 : LeanTLS.Requirements.Spec.T13_ssl3 := @LeanTLS.Requirements.T13_ssl3

theorem T14_second_hrr : LeanTLS.Requirements.Spec.T14_second_hrr := @LeanTLS.Requirements.T14_second_hrr

theorem T14_retry : LeanTLS.Requirements.Spec.T14_retry := @LeanTLS.Requirements.T14_retry

theorem T14_no_change : LeanTLS.Requirements.Spec.T14_no_change := @LeanTLS.Requirements.T14_no_change

theorem T15_order : LeanTLS.Requirements.Spec.T15_order := @LeanTLS.Requirements.T15_order

theorem T15_unexpected : LeanTLS.Requirements.Spec.T15_unexpected := @LeanTLS.Requirements.T15_unexpected

theorem T15_flight : LeanTLS.Requirements.Spec.T15_flight := @LeanTLS.Requirements.T15_flight

theorem T16_finished : LeanTLS.Requirements.Spec.T16_finished := @LeanTLS.Requirements.T16_finished

theorem T17_certificate_verify : LeanTLS.Requirements.Spec.T17_certificate_verify := @LeanTLS.Requirements.T17_certificate_verify

theorem T18_certificate : LeanTLS.Requirements.Spec.T18_certificate := @LeanTLS.Requirements.T18_certificate

theorem T18_empty : LeanTLS.Requirements.Spec.T18_empty := @LeanTLS.Requirements.T18_empty

theorem T18_entry_extension : LeanTLS.Requirements.Spec.T18_entry_extension := @LeanTLS.Requirements.T18_entry_extension

theorem T35_der : LeanTLS.Requirements.Spec.T35_der := @LeanTLS.Requirements.T35_der

theorem T36_certificate : LeanTLS.Requirements.Spec.T36_certificate := @LeanTLS.Requirements.T36_certificate

theorem T37_extensions : LeanTLS.Requirements.Spec.T37_extensions := @LeanTLS.Requirements.T37_extensions

theorem T38_keys : LeanTLS.Requirements.Spec.T38_keys := @LeanTLS.Requirements.T38_keys

theorem T39_ec_points : LeanTLS.Requirements.Spec.T39_ec_points := @LeanTLS.Requirements.T39_ec_points

theorem T40_path : LeanTLS.Requirements.Spec.T40_path := @LeanTLS.Requirements.T40_path

theorem T40b_work : LeanTLS.Requirements.Spec.T40b_work := @LeanTLS.Requirements.T40b_work

theorem T41_sig_algs : LeanTLS.Requirements.Spec.T41_sig_algs := @LeanTLS.Requirements.T41_sig_algs

theorem T41b_bad_certificate : LeanTLS.Requirements.Spec.T41b_bad_certificate := @LeanTLS.Requirements.T41b_bad_certificate

theorem T53_server_identity : LeanTLS.Requirements.Spec.T53_server_identity := @LeanTLS.Requirements.T53_server_identity

theorem T54_x509v3 : LeanTLS.Requirements.Spec.T54_x509v3 := @LeanTLS.Requirements.T54_x509v3

theorem T19_extensions : LeanTLS.Requirements.Spec.T19_extensions := @LeanTLS.Requirements.T19_extensions

theorem T20_post_handshake : LeanTLS.Requirements.Spec.T20_post_handshake := @LeanTLS.Requirements.T20_post_handshake

theorem T21_x25519 : LeanTLS.Requirements.Spec.T21_x25519 := @LeanTLS.Requirements.T21_x25519

theorem T22_client_hello : LeanTLS.Requirements.Spec.T22_client_hello := @LeanTLS.Requirements.T22_client_hello

theorem T22_no_sni_for_ip : LeanTLS.Requirements.Spec.T22_no_sni_for_ip := @LeanTLS.Requirements.T22_no_sni_for_ip

theorem T23_server_accepts : LeanTLS.Requirements.Spec.T23_server_accepts := @LeanTLS.Requirements.T23_server_accepts

theorem T24_server_flight : LeanTLS.Requirements.Spec.T24_server_flight := @LeanTLS.Requirements.T24_server_flight

theorem T25_server_hello : LeanTLS.Requirements.Spec.T25_server_hello := @LeanTLS.Requirements.T25_server_hello

theorem T26_server_order : LeanTLS.Requirements.Spec.T26_server_order := @LeanTLS.Requirements.T26_server_order

theorem T23b_server_refuses : LeanTLS.Requirements.Spec.T23b_server_refuses := @LeanTLS.Requirements.T23b_server_refuses

theorem T23c_server_alerts : LeanTLS.Requirements.Spec.T23c_server_alerts := @LeanTLS.Requirements.T23c_server_alerts

theorem T23c_no_group : LeanTLS.Requirements.Spec.T23c_no_group := @LeanTLS.Requirements.T23c_no_group

theorem T23d_hrr : LeanTLS.Requirements.Spec.T23d_hrr := @LeanTLS.Requirements.T23d_hrr

theorem T23d_retry_only : LeanTLS.Requirements.Spec.T23d_retry_only := @LeanTLS.Requirements.T23d_retry_only

theorem T23e_second_hello : LeanTLS.Requirements.Spec.T23e_second_hello := @LeanTLS.Requirements.T23e_second_hello

theorem T23f_skip_early : LeanTLS.Requirements.Spec.T23f_skip_early := @LeanTLS.Requirements.T23f_skip_early

theorem T23f_no_skip : LeanTLS.Requirements.Spec.T23f_no_skip := @LeanTLS.Requirements.T23f_no_skip

theorem T25b_hello_retry : LeanTLS.Requirements.Spec.T25b_hello_retry := @LeanTLS.Requirements.T25b_hello_retry

theorem T27_alerts : LeanTLS.Requirements.Spec.T27_alerts := @LeanTLS.Requirements.T27_alerts

theorem T28_engine : LeanTLS.Requirements.Spec.T28_engine := @LeanTLS.Requirements.T28_engine

theorem T29_flights : LeanTLS.Requirements.Spec.T29_flights := @LeanTLS.Requirements.T29_flights

theorem T30_random : LeanTLS.Requirements.Spec.T30_random := @LeanTLS.Requirements.T30_random

theorem T31_seal_inv : LeanTLS.Requirements.Spec.T31_seal_inv := @LeanTLS.Requirements.T31_seal_inv

theorem T32_key_update : LeanTLS.Requirements.Spec.T32_key_update := @LeanTLS.Requirements.T32_key_update

theorem T33_deadline : LeanTLS.Requirements.Spec.T33_deadline := @LeanTLS.Requirements.T33_deadline

theorem T34_records : LeanTLS.Requirements.Spec.T34_records := @LeanTLS.Requirements.T34_records

theorem T49_aes : LeanTLS.Requirements.Spec.T49_aes := @LeanTLS.Requirements.T49_aes

theorem T50_gcm : LeanTLS.Requirements.Spec.T50_gcm := @LeanTLS.Requirements.T50_gcm

theorem T51_suites : LeanTLS.Requirements.Spec.T51_suites := @LeanTLS.Requirements.T51_suites

theorem T52_record : LeanTLS.Requirements.Spec.T52_record := @LeanTLS.Requirements.T52_record

theorem T59_aead_trace : LeanTLS.Requirements.Spec.T59_aead_trace := @LeanTLS.Requirements.T59_aead_trace

theorem T60_ecc_trace : LeanTLS.Requirements.Spec.T60_ecc_trace := @LeanTLS.Requirements.T60_ecc_trace

theorem T61_rsa_trace : LeanTLS.Requirements.Spec.T61_rsa_trace := @LeanTLS.Requirements.T61_rsa_trace

theorem T62_sha2 : LeanTLS.Requirements.Spec.T62_sha2 := @LeanTLS.Requirements.T62_sha2

theorem T63_rsa_verify : LeanTLS.Requirements.Spec.T63_rsa_verify := @LeanTLS.Requirements.T63_rsa_verify

theorem T64_ecdsa : LeanTLS.Requirements.Spec.T64_ecdsa := @LeanTLS.Requirements.T64_ecdsa

theorem T65_pem : LeanTLS.Requirements.Spec.T65_pem := @LeanTLS.Requirements.T65_pem

theorem T67_private_keys : LeanTLS.Requirements.Spec.T67_private_keys := @LeanTLS.Requirements.T67_private_keys

theorem T66_names : LeanTLS.Requirements.Spec.T66_names := @LeanTLS.Requirements.T66_names

theorem T68_cert_signatures : LeanTLS.Requirements.Spec.T68_cert_signatures := @LeanTLS.Requirements.T68_cert_signatures

end LeanTLS.Requirements.Proofs
