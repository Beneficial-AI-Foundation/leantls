import LeanTLS.Spec.IOModel

/-!
# Properties of every path of a connection program

`Good dl l p`: along **every** path of the program `p` (whatever is received, drawn or read from
the clock):

* every byte string sent is a sequence of well-formed TLS records (`Wire`, RFC 8446 §5.1): type
  20–23, version 0x0303 (0x0301 allowed for the first ClientHello, §5.1/Appendix D), plaintext
  records non-empty and at most 2^14 bytes, protected records at most 2^14 + 256 bytes;
* with a deadline `dl = some d`, every receive comes right after a clock reading `t < d` (no
  receive in between) and waits at most `d - t` milliseconds; so once the clock has reached
  `d`, nothing more is received (`Good.run_no_recv`).

`l` is the clock reading since the last receive. Proved for the programs the binaries run:
`clientConnect` (`clientStart_good`), `serverAccept`, and every `Conn` operation.
-/

namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng Server

/-! ## Records on the wire (from RFC 8446 §5.1, independent of the implementation) -/

/-- One record as §5.1 lays it out: type, legacy_record_version, length, fragment. -/
def wireRec (ty ver : Nat) (frag : ByteArray) : ByteArray := u8 ty ++ be16 ver ++ be16 frag.size ++ frag

/-- §5.1/§5.2 limits: plaintext records (change_cipher_spec, alert, handshake) carry 1..2^14
bytes; protected records (outer type application_data) at most 2^14 + 256. -/
def RecOK (ty : Nat) (frag : ByteArray) : Prop :=
  ((ty = 20 ∨ ty = 21 ∨ ty = 22) ∧ 0 < frag.size ∧ frag.size ≤ 2 ^ 14) ∨
  (ty = 23 ∧ frag.size ≤ 2 ^ 14 + 256)

/-- A byte string that is a sequence of well-formed records. -/
inductive Wire : ByteArray → Prop
  | nil : Wire .empty
  | cons (ty ver : Nat) (frag rest : ByteArray) : RecOK ty frag → (ver = 0x0303 ∨ ver = 0x0301) →
      Wire rest → Wire (wireRec ty ver frag ++ rest)

theorem Wire.append {a b : ByteArray} (ha : Wire a) (hb : Wire b) : Wire (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons ty ver frag rest h1 h2 _ ih => rw [ByteArray.append_assoc]; exact .cons ty ver frag _ h1 h2 ih

theorem Wire.one (ty ver : Nat) (frag : ByteArray) (h1 : RecOK ty frag) (h2 : ver = 0x0303 ∨ ver = 0x0301) :
    Wire (wireRec ty ver frag) := by
  simpa using Wire.cons ty ver frag .empty h1 h2 .nil

theorem plainRecords_go_wire (ty ver : Nat) (body : ByteArray) (hty : ty = 20 ∨ ty = 21 ∨ ty = 22)
    (hv : ver = 0x0303 ∨ ver = 0x0301) :
    ∀ fuel off acc, Wire acc → off < body.size → Wire (plainRecords.go ty ver body fuel off acc)
  | 0, _, acc, h, _ => h
  | fuel + 1, off, acc, h, ho => by
    have hr : Wire (u8 ty ++ be16 ver ++ be16 (min maxPlaintextLen (body.size - off)) ++
        body.extract off (off + min maxPlaintextLen (body.size - off))) := by
      have hs : (body.extract off (off + min maxPlaintextLen (body.size - off))).size =
          min maxPlaintextLen (body.size - off) := by
        simp only [ByteArray.size_extract]; rw [show maxPlaintextLen = 16384 from rfl]; omega
      have := Wire.one ty ver (body.extract off (off + min maxPlaintextLen (body.size - off)))
        (Or.inl ⟨hty, by rw [hs, show maxPlaintextLen = 16384 from rfl]; omega,
          by rw [hs, show maxPlaintextLen = 16384 from rfl]; omega⟩) hv
      simpa [wireRec, hs] using this
    simp only [plainRecords.go]
    split
    · exact h.append hr
    · exact plainRecords_go_wire ty ver body hty hv fuel _ _ (h.append hr) (by omega)

theorem plainRecords_wire (ty ver : Nat) (body : ByteArray) (hty : ty = 20 ∨ ty = 21 ∨ ty = 22)
    (hv : ver = 0x0303 ∨ ver = 0x0301) (hb : 0 < body.size) : Wire (plainRecords ty ver body) :=
  plainRecords_go_wire ty ver body hty hv _ _ _ .nil hb

/-- A body of at most 2^14 bytes is one plaintext record (§5.1 layout, `wireRec`). -/
theorem plainRecords_one (ty ver : Nat) (body : ByteArray) (h : body.size ≤ 2 ^ 14) :
    plainRecords ty ver body = u8 ty ++ be16 ver ++ be16 body.size ++ body := by
  have hm : min maxPlaintextLen body.size = body.size := by
    rw [show maxPlaintextLen = 16384 from rfl]; omega
  unfold plainRecords
  simp only [plainRecords.go, Nat.sub_zero, hm, Nat.zero_add, ByteArray.extract_zero_size, ge_iff_le,
    Nat.le_refl, ite_true, ByteArray.empty_append]

theorem hsMsg_pos (ty : Nat) (b : ByteArray) : 0 < (hsMsg ty b).size := by
  simp [hsMsg, ByteArray.size_append]; omega

theorem plainRecords_hs (ver ty : Nat) (b : ByteArray) (hv : ver = 0x0303 ∨ ver = 0x0301) :
    Wire (plainRecords 22 ver (hsMsg ty b)) :=
  plainRecords_wire 22 ver _ (by simp) hv (hsMsg_pos ty b)

theorem ccsRecord_wire : Wire ccsRecord := by
  have := Wire.one 20 0x0303 (u8 1) (Or.inl ⟨by simp, by simp, by simp⟩) (by simp)
  simpa [wireRec, ccsRecord, compatCCS] using this

theorem seal_wire (d : Dir) (ty : UInt8) (c r : ByteArray) (d' : Dir) (hc : c.size ≤ 2 ^ 14)
    (h : d.seal ty c = some (r, d')) : Wire r := by
  unfold Dir.seal at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have hsz : (AEAD.sealMsg d.keys.key (nonce d.keys.iv d.seq) (header ((inner c ty).size + 16))
        (inner c ty)).size = (inner c ty).size + 16 := AEAD.sealMsg_size _ _ _ _
    have hi : (inner c ty).size = c.size + 1 := by
      simp [inner, ByteArray.size_append, single, zeros]; rfl
    have := Wire.one 23 0x0303 (AEAD.sealMsg d.keys.key (nonce d.keys.iv d.seq)
      (header ((inner c ty).size + 16)) (inner c ty)) (Or.inr ⟨rfl, by omega⟩) (by simp)
    unfold wireRec at this; rw [hsz] at this
    simpa [sealRecord, header] using this
  · simp at h

theorem sealAll_go_wire (d0 : Dir) (ty : UInt8) (data : ByteArray) :
    ∀ fuel off d acc r d', Wire acc → Dir.sealAll.go ty data fuel off d acc = some (r, d') → Wire r
  | 0, _, d, acc, r, d', h, he => by
    simp only [Dir.sealAll.go, Option.some.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact h
  | fuel + 1, off, d, acc, r, d', h, he => by
    simp only [Dir.sealAll.go] at he
    split at he
    · simp at he
    · rename_i r1 d1 hs
      have hr1 := seal_wire d ty _ r1 d1 (by simp only [ByteArray.size_extract]; omega) hs
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact h.append hr1
      · exact sealAll_go_wire d0 ty data fuel _ d1 _ r d' (h.append hr1) he

theorem sendStep_wire (ty : UInt8) (data : ByteArray) (d d' : Dir) (out : ByteArray)
    (h : Dir.sendStep ty data d = (some out, d')) : Wire out := by
  unfold Dir.sendStep Dir.sealAll at h
  split at h
  · rename_i o d1 he
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]; exact sealAll_go_wire d ty data _ _ _ _ _ _ .nil he
  · simp at h

theorem alertBody_pos (a : Nat) : (alertBody a).size = 2 := by simp [alertBody, ByteArray.size_append]

theorem alertRecord_wire (wr : Option Dir) (a : Nat) (r : ByteArray) (wr' : Option Dir)
    (h : alertRecord wr a = some (r, wr')) : Wire r := by
  have hp : ∀ b, Wire (plainAlert b) := fun b => by
    have := Wire.one 21 0x0303 (alertBody b) (Or.inl ⟨by simp, by simp [alertBody_pos], by simp [alertBody_pos]⟩)
      (by simp)
    simpa [wireRec, alertBody_pos, plainAlert] using this
  unfold alertRecord at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    split
    · exact (hp a).append (hp 0)
    · exact hp a
  · rename_i d
    cases hs : d.seal 21 (alertBody a) with
    | none => simp [hs] at h
    | some p =>
      obtain ⟨r1, d1⟩ := p
      have w1 := seal_wire d 21 _ r1 d1 (by simp [alertBody_pos]) hs
      simp only [hs] at h
      split at h
      · cases hs2 : d1.seal 21 (alertBody 0) with
        | none => simp [hs2] at h
        | some p2 =>
          simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact h.1 ▸ w1.append (seal_wire d1 21 _ p2.1 p2.2 (by simp [alertBody_pos]) hs2)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ w1

theorem plainRecords_ch (v : Nat) (hv : v = 0x0303 ∨ v = 0x0301) (r sid : ByteArray) (sh : Nat × ByteArray)
    (host : String) (c : Option ByteArray) (su : List Nat) : Wire (plainRecords 22 v (clientHello r sid sh host c su)) :=
  plainRecords_hs v 1 _ hv

theorem plainRecords_sh (r sid : ByteArray) (g : Nat) (pub : ByteArray) (su : Nat) :
    Wire (plainRecords 22 0x0303 (serverHello r sid g pub su)) := plainRecords_hs _ 2 _ (by decide)

theorem plainRecords_hrr (sid : ByteArray) (g su : Nat) :
    Wire (plainRecords 22 0x0303 (helloRetryRequest sid g su)) := plainRecords_hs _ 2 _ (by decide)

/-- The ClientHello records (`chRecord`, both versions) are well-formed. -/
theorem chRecord_ch (i : Bool) (r sid : ByteArray) (sh : Nat × ByteArray) (host : String)
    (c : Option ByteArray) (su : List Nat) : Wire (chRecord i (clientHello r sid sh host c su)) := by
  cases i
  · exact plainRecords_hs 0x0303 1 _ (by decide)
  · exact plainRecords_hs 0x0301 1 _ (by decide)

/-- What the server sends with a HelloRetryRequest (`hrrSend`) is well-formed. -/
theorem hrrSend_wire (sid : ByteArray) (g su : Nat) : Wire (Server.hrrSend (helloRetryRequest sid g su)) :=
  (plainRecords_hrr sid g su).append ccsRecord_wire

/-- What the server sends with its ServerHello (`shSend`) is well-formed when the sealed flight is. -/
theorem shSend_wire (c : Bool) (r sid : ByteArray) (g : Nat) (pub sealed : ByteArray) (su : Nat) (h : Wire sealed) :
    Wire (Server.shSend c (serverHello r sid g pub su) sealed) := by
  unfold Server.shSend
  refine ((plainRecords_sh r sid g pub su).append ?_).append h
  cases c
  · exact ccsRecord_wire
  · exact Wire.nil

/-! ## The path predicate -/

/-- A receive of at most `ms` milliseconds is allowed: with no deadline always; with deadline `d`
only right after a clock reading `t < d`, and for at most `d - t` milliseconds. -/
def RecvOK (dl : Option Int) (l : Option Int) (ms : Nat) : Prop :=
  match dl with
  | none => True
  | some d => ∃ t, l = some t ∧ t < d ∧ ms ≤ (d - t).toNat

/-- Along every path of the program: every send is `Wire`, every receive `RecvOK`. `l`: the clock
reading since the last receive. -/
inductive Good (dl : Option Int) : Option Int → Prog α → Prop
  | pure (a : α) (l) : Good dl l (.pure a)
  | fail (m : String) (l) : Good dl l (.fail m)
  | send (b k l) : Wire b → Good dl l k → Good dl l (.send b k)
  | trySend (b k l) : Wire b → Good dl l k → Good dl l (.trySend b k)
  | recv (ms k l) : RecvOK dl l ms → (∀ r, Good dl none (k r)) → Good dl l (.recv ms k)
  | random (n k l) : (∀ r, Good dl l (k r)) → Good dl l (.random n k)
  | now (k l) : (∀ t, Good dl (some t) (k t)) → Good dl l (.now k)
  | get (k l) : (∀ s, Good dl l (k s)) → Good dl l (.get k)
  | set (s k l) : Good dl l k → Good dl l (.set s k)

theorem Good.mono {dl : Option Int} {p : Prog α} {l : Option Int} (h : Good dl none p) : Good dl l p := by
  generalize hn : (none : Option Int) = n at h
  induction h with
  | pure => exact .pure _ _
  | fail => exact .fail _ _
  | send b k _ hb _ ih => exact .send _ _ _ hb (ih hn)
  | trySend b k _ hb _ ih => exact .trySend _ _ _ hb (ih hn)
  | recv ms k l0 hr hk _ =>
    refine .recv _ _ _ ?_ hk
    subst hn; unfold RecvOK at hr ⊢; split at hr
    · trivial
    · obtain ⟨t, ht, _⟩ := hr; simp at ht
  | random n k _ _ ih => exact .random _ _ _ fun r => ih r hn
  | now k _ hk _ => exact .now _ _ hk
  | get k _ _ ih => exact .get _ _ fun s => ih s hn
  | set s k _ _ ih => exact .set _ _ _ (ih hn)

theorem Good.bind {dl : Option Int} {l : Option Int} {p : Prog α} {f : α → Prog β} (hp : Good dl l p)
    (hf : ∀ a, Good dl none (f a)) : Good dl l (p >>= f) := by
  show Good dl l (p.bind f)
  induction hp with
  | pure a l => exact (hf a).mono
  | fail => exact .fail _ _
  | send b k l hb _ ih => exact .send _ _ _ hb ih
  | trySend b k l hb _ ih => exact .trySend _ _ _ hb ih
  | recv ms k l hr _ ih => exact .recv _ _ _ hr ih
  | random n k l _ ih => exact .random _ _ _ ih
  | now k l _ ih => exact .now _ _ ih
  | get k l _ ih => exact .get _ _ ih
  | set s k l _ ih => exact .set _ _ _ ih

theorem good_getSt_bind {dl l} {f : St → Prog β} (h : ∀ s, Good dl l (f s)) : Good dl l (getSt >>= f) :=
  .get _ _ h
theorem good_setSt_bind {dl l s} {f : Unit → Prog β} (h : Good dl l (f ())) : Good dl l (setSt s >>= f) :=
  .set _ _ _ h
theorem good_modifySt_bind {dl l g} {f : Unit → Prog β} (h : Good dl l (f ())) :
    Good dl l (modifySt g >>= f) := .get _ _ fun _ => .set _ _ _ h
theorem good_emit_bind {dl l b} {f : Unit → Prog β} (hb : Wire b) (h : Good dl l (f ())) :
    Good dl l (emit b >>= f) := .send _ _ _ hb h
theorem good_emitTry_bind {dl l b} {f : Unit → Prog β} (hb : Wire b) (h : Good dl l (f ())) :
    Good dl l (emitTry b >>= f) := .trySend _ _ _ hb h
theorem good_draw_bind {dl l n} {f : ByteArray → Prog β} (h : ∀ r, Good dl l (f r)) :
    Good dl l (draw n >>= f) := .random _ _ _ h
theorem good_clock_bind {dl l} {f : Int → Prog β} (h : ∀ t, Good dl (some t) (f t)) :
    Good dl l (clock >>= f) := .now _ _ h
theorem good_pure_bind {dl l} {a : α} {f : α → Prog β} (h : Good dl l (f a)) :
    Good dl l (Pure.pure a >>= f) := h
theorem good_emit {dl l b} (hb : Wire b) : Good dl l (emit b) := .send _ _ _ hb (.pure _ _)
theorem good_emitTry {dl l b} (hb : Wire b) : Good dl l (emitTry b) := .trySend _ _ _ hb (.pure _ _)
theorem good_setSt {dl l s} : Good dl l (setSt s) := .set _ _ _ (.pure _ _)
theorem good_modifySt {dl l g} : Good dl l (modifySt g) := .get _ _ fun _ => .set _ _ _ (.pure _ _)
theorem good_pure {dl l} {a : α} : Good dl l (Pure.pure a : Prog α) := .pure _ _
theorem good_abort {dl l m} : Good dl l (abort m : Prog α) := .fail _ _

theorem recvBefore_good (ms : Nat) (dl : Option Int) (l : Option Int) {f : Option (Option ByteArray) → Prog β}
    (hf : ∀ r, Good dl none (f r)) : Good dl l (recvBefore ms dl >>= f) := by
  cases dl with
  | none => exact .recv _ _ _ trivial hf
  | some d =>
    refine Good.now _ _ fun t => ?_
    show Good (some d) (some t) (Prog.bind (if d ≤ t then Prog.pure none else recvBytes (min ms (d - t).toNat)) f)
    split
    · exact (hf none).mono
    · exact .recv _ _ _ ⟨t, rfl, by omega, by omega⟩ hf

theorem Good.forget {d : Int} {l : Option Int} {p : Prog α} (h : Good (some d) l p) : Good none l p := by
  induction h with
  | pure => exact .pure _ _
  | fail => exact .fail _ _
  | send b k _ hb _ ih => exact .send _ _ _ hb ih
  | trySend b k _ hb _ ih => exact .trySend _ _ _ hb ih
  | recv ms k l0 _ _ ih => exact .recv _ _ _ trivial ih
  | random n k _ _ ih => exact .random _ _ _ ih
  | now k _ _ ih => exact .now _ _ ih
  | get k _ _ ih => exact .get _ _ ih
  | set s k _ _ ih => exact .set _ _ _ ih

/-! ## The tactic that walks a program -/

/-- Lemmas for named sub-programs (extended below with `macro_rules`). -/
syntax "good_lemma" : tactic
macro_rules | `(tactic| good_lemma) => `(tactic| fail "no lemma")

syntax "wire_step" : tactic
macro_rules | `(tactic| wire_step) => `(tactic| first
  | with_reducible exact ccsRecord_wire
  | with_reducible exact Wire.nil
  | with_reducible exact plainRecords_hs _ _ _ (by decide)
  | with_reducible exact plainRecords_ch _ (by decide) _ _ _ _ _ _
  | with_reducible exact plainRecords_sh _ _ _ _ _
  | with_reducible exact plainRecords_hrr _ _ _
  | with_reducible exact chRecord_ch _ _ _ _ _ _ _
  | with_reducible exact hrrSend_wire _ _ _
  | with_reducible apply shSend_wire
  | (with_reducible apply sendStep_wire; assumption)
  | (with_reducible apply alertRecord_wire; assumption)
  | with_reducible apply Wire.append
  | split)

syntax "good_step" : tactic
macro_rules | `(tactic| good_step) => `(tactic| first
  | with_reducible exact good_pure | with_reducible exact good_abort
  | with_reducible exact good_setSt | with_reducible exact good_modifySt
  | with_reducible exact Good.pure _ _ | with_reducible exact Good.fail _ _
  | with_reducible good_lemma
  | with_reducible apply good_getSt_bind | with_reducible apply good_setSt_bind
  | with_reducible apply good_modifySt_bind
  | with_reducible apply good_draw_bind | with_reducible apply good_clock_bind
  | with_reducible apply good_pure_bind
  | with_reducible apply good_emit_bind | with_reducible apply good_emitTry_bind
  | with_reducible apply good_emit | with_reducible apply good_emitTry
  | with_reducible apply recvBefore_good
  | with_reducible apply Good.bind
  | intro _
  | split
  | dsimp only
  | wire_step)

macro "good_tac" : tactic => `(tactic| repeat' good_step)

/-! ## The shared operations -/

variable {dl : Option Int}

theorem readRecord_good (ms : Nat) : ∀ n l, Good dl l (readRecord ms dl n)
  | 0, _ => .pure _ _
  | n + 1, l => by
    have ih := readRecord_good ms n
    unfold readRecord; good_tac
    all_goals exact ih _
macro_rules | `(tactic| good_lemma) => `(tactic| apply readRecord_good)

theorem markFailed_good (a : Option Nat) (l) : Good dl l (markFailed a) := by unfold markFailed; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply markFailed_good)

theorem failConn_good (a : Option Nat) (m : String) (l) : Good dl l (failConn a m : Prog α) := by
  unfold failConn; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply failConn_good)

theorem sendSealed_good (ty : UInt8) (d : ByteArray) (l) : Good dl l (sendSealed ty d) := by
  unfold sendSealed; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply sendSealed_good)

theorem keyUpdateOp_good (r : Bool) (l) : Good dl l (keyUpdateOp r) := by unfold keyUpdateOp; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply keyUpdateOp_good)
theorem writeOp_good (d : ByteArray) (l) : Good dl l (writeOp d) := by unfold writeOp; good_tac
theorem onKeyUpdate_good (r : Bool) (l) : Good dl l (onKeyUpdate r) := by unfold onKeyUpdate; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply onKeyUpdate_good)
theorem closeOp_good (l) : Good dl l closeOp := by unfold closeOp; good_tac

theorem handlePost_good (t : Bool) : ∀ n l, Good dl l (handlePost t n)
  | 0, _ => .pure _ _
  | n + 1, l => by
    have ih := handlePost_good t n
    unfold handlePost; good_tac
    all_goals exact ih _
macro_rules | `(tactic| good_lemma) => `(tactic| apply handlePost_good)

/-- `readLoop` with deadline `dl` (what `Conn.read` runs on the client, `dl` = the clock at the
call plus the read timeout). -/
theorem readLoop_good (t : Bool) (ms : Nat) : ∀ n l, Good dl l (readLoop t ms dl n)
  | 0, _ => by unfold readLoop; good_tac
  | n + 1, l => by
    have ih := readLoop_good t ms n
    unfold readLoop; good_tac
    all_goals exact ih _

theorem readOp_good (t : Bool) (ms : Nat) (total : Option Nat) (l) : Good none l (readOp t ms total) := by
  unfold readOp; split
  · exact readLoop_good t ms _ _
  · exact good_clock_bind fun _ => (readLoop_good t ms _ _).forget

/-! ## The client handshake -/

section client
variable {dl : Int}

theorem clientAbort_good (a : Nat) (m : String) (l) : Good (some dl) l (clientAbort a m : Prog α) := by
  unfold clientAbort; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply clientAbort_good)

theorem readPlainHs_good (ms : Nat) : ∀ n hs l, Good (some dl) l (readPlainHs ms dl n hs)
  | 0, _, _ => by unfold readPlainHs; good_tac
  | n + 1, hs, l => by
    have ih := readPlainHs_good ms n
    unfold readPlainHs; good_tac
    all_goals exact ih _ _
macro_rules | `(tactic| good_lemma) => `(tactic| apply readPlainHs_good)

theorem readServerHello_good (ms : Nat) (l) : Good (some dl) l (readServerHello ms dl) := by
  unfold readServerHello; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply readServerHello_good)

theorem flightLoop_good (ms : Nat) (hs : ByteArray) (v) : ∀ n buf f l, Good (some dl) l (flightLoop ms dl hs v n buf f)
  | 0, _, _, _ => by unfold flightLoop; good_tac
  | n + 1, buf, f, l => by
    have ih := flightLoop_good ms hs v n
    unfold flightLoop; good_tac
    all_goals exact ih _ _ _
macro_rules | `(tactic| good_lemma) => `(tactic| apply flightLoop_good)

theorem clientKeys_good (host roots ins ms g so tr sc sh shb) (l) :
    Good (some dl) l (clientKeys host roots ins ms dl g so tr sc sh shb) := by
  unfold clientKeys; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply clientKeys_good)

theorem clientRetry_good (host roots ins ms random sid ch share sh1 body1 g cookie su) (l) :
    Good (some dl) l (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) := by
  unfold clientRetry; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply clientRetry_good)

theorem clientHello1_good (host roots ins ms random sid share su) (l) :
    Good (some dl) l (clientHello1 host roots ins ms dl random sid share su) := by
  unfold clientHello1; good_tac

/-- **The whole client handshake** (`clientConnect` = fresh state, clock reading `t0`, then
`clientStart … (t0 + total)`): every byte string it sends is well-formed records (§5.1), and
every receive happens right after a clock reading `t` before the deadline and waits at most until
the deadline. -/
theorem clientStart_good (host roots ins ms su) (l) : Good (some dl) l (clientStart host roots ins ms dl su) := by
  unfold clientStart; good_tac
  all_goals exact clientHello1_good _ _ _ _ _ _ _ _ _

end client

theorem clientConnect_eq (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat) :
    clientConnect host roots ins ms total su =
      (do setSt {}; let t0 ← clock; clientStart host roots ins ms (t0 + total) su) := rfl

theorem clientConnect_good (host roots ins ms total su) (l) : Good none l (clientConnect host roots ins ms total su) :=
  good_setSt_bind (good_clock_bind fun _ => (clientStart_good _ _ _ _ _ _).forget)

/-! ## The server handshake (no deadline: `Server.accept` gets a per-receive timeout) -/

theorem sFail_good (a : Option Nat) (m : String) (l) : Good none l (sFail a m) := by unfold sFail; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply sFail_good)

theorem readClientHello_good (ms : Nat) (c : Bool) : ∀ n hs l, Good none l (readClientHello ms c n hs)
  | 0, hs, l => by unfold readClientHello; good_tac
  | n + 1, hs, l => by
    have ih := readClientHello_good ms c n
    unfold readClientHello; good_tac
    all_goals exact ih _ _
macro_rules | `(tactic| good_lemma) => `(tactic| apply readClientHello_good)

theorem readFirstHello_good (ms : Nat) (c : Bool) (l) : Good none l (readFirstHello ms c) := by
  unfold readFirstHello; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply readFirstHello_good)

theorem finishedLoop_good (chs tr : ByteArray) (e : Bool) (ms : Nat) :
    ∀ n cbuf sk l, Good none l (finishedLoop chs tr e ms n cbuf sk)
  | 0, _, _, _ => by unfold finishedLoop; good_tac
  | n + 1, cbuf, sk, l => by
    have ih := finishedLoop_good chs tr e ms n
    unfold finishedLoop; good_tac
    all_goals exact ih _ _ _
macro_rules | `(tactic| good_lemma) => `(tactic| apply finishedLoop_good)

theorem serverFinish_good (ident ms ch pre c g pub sh alpn su) (l) :
    Good none l (serverFinish ident ms ch pre c g pub sh alpn su) := by
  unfold serverFinish; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply serverFinish_good)

theorem serverKeys_good (ident ms ch pre c g peer alpn su) (l) :
    Good none l (serverKeys ident ms ch pre c g peer alpn su) := by
  unfold serverKeys; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply serverKeys_good)

theorem serverRetry_good (ident ms b ch g su) (l) : Good none l (serverRetry ident ms b ch g su) := by
  unfold serverRetry; good_tac
macro_rules | `(tactic| good_lemma) => `(tactic| apply serverRetry_good)

theorem good_recvBytes_none (ms : Nat) (l) : Good none l (recvBytes ms) := .recv _ _ _ trivial fun _ => .pure _ _
macro_rules | `(tactic| good_lemma) => `(tactic| apply good_recvBytes_none)

/-- **The whole server handshake**: every byte string `serverAccept` sends is well-formed records. -/
theorem serverAccept_good (pick ms) (l) : Good none l (serverAccept pick ms) := by
  unfold serverAccept; good_tac

/-! ## What `Good` means for a run -/

/-- **Only well-formed records are sent**: running a `Good` program appends to the output only
byte strings that are sequences of well-formed records. -/
theorem Good.run_out {dl l : Option Int} {p : Prog α} (h : Good dl l p) (w : World) :
    ∃ new, (run p w).2.out = w.out ++ new ∧ ∀ b ∈ new, Wire b := by
  induction h generalizing w with
  | pure => exact ⟨[], by simp [run]⟩
  | fail => exact ⟨[], by simp [run]⟩
  | send b k l hb _ ih =>
    obtain ⟨n, h1, h2⟩ := ih { w with out := w.out ++ [b] }
    exact ⟨b :: n, by simp [run, h1], by simp only [List.mem_cons]; rintro x (rfl | hx); exact hb; exact h2 x hx⟩
  | trySend b k l hb _ ih =>
    obtain ⟨n, h1, h2⟩ := ih { w with out := w.out ++ [b] }
    exact ⟨b :: n, by simp [run, h1], by simp only [List.mem_cons]; rintro x (rfl | hx); exact hb; exact h2 x hx⟩
  | recv ms k l _ _ ih => exact ih _ _
  | random n k l _ ih => exact ih _ _
  | now k l _ ih => exact ih _ _
  | get k l _ ih => exact ih _ _
  | set s k l _ ih => exact ih _

/-- **Nothing is received once the deadline has passed**: if every clock reading from now on is
at least `d` (and the last reading, if any, too), a program `Good` for deadline `d` receives
nothing more. -/
theorem Good.run_no_recv {d : Int} {l : Option Int} {p : Prog α} (h : Good (some d) l p) (w : World)
    (hc : ∀ i, w.ticks ≤ i → d ≤ w.clock i) (hl : ∀ t, l = some t → d ≤ t) :
    (run p w).2.recvs = w.recvs := by
  induction h generalizing w with
  | pure => rfl
  | fail => rfl
  | send b k l _ _ ih => exact ih _ hc hl
  | trySend b k l _ _ ih => exact ih _ hc hl
  | recv ms k l hr _ _ =>
    obtain ⟨t, ht, hlt, _⟩ := hr
    have := hl t ht; omega
  | random n k l _ ih => exact ih _ _ hc hl
  | now k l _ ih =>
    exact ih _ { w with ticks := w.ticks + 1 } (fun i hi => hc i (by simp at hi; omega))
      (fun t ht => by simp at ht; subst ht; exact hc _ (Nat.le_refl _))
  | get k l _ ih => exact ih _ _ hc hl
  | set s k l _ ih => exact ih _ hc hl

/-- **A receive waits at most until the deadline** (log form): each receive of a `Good` program
for deadline `d` happens at a clock reading `t < d` and asks for at most `d - t` milliseconds. -/
theorem recvBefore_spec (ms : Nat) (d : Int) (w : World) :
    run (recvBefore ms (some d)) w =
      if d ≤ w.clock w.ticks then (.ok none, { w with ticks := w.ticks + 1 })
      else (.ok (recvOf w.input).1, { w with
        ticks := w.ticks + 1
        input := (recvOf w.input).2
        recvs := w.recvs ++ [min ms (d - w.clock w.ticks).toNat] }) := by
  show run (Prog.bind (Prog.now Prog.pure) _) w = _
  simp only [Prog.bind, run]
  split <;> rfl

/-- Past the deadline with no complete record buffered, `readRecord` gives a timeout without
receiving. -/
theorem readRecord_timeout (ms : Nat) (d : Int) (n : Nat) (w : World) (hb : takeRecord w.st.rbuf = none)
    (hc : d ≤ w.clock w.ticks) :
    run (readRecord ms (some d) (n + 1)) w = (.ok .timeout, { w with ticks := w.ticks + 1 }) := by
  simp only [readRecord, run_getSt_bind, hb]
  rw [run_bind, recvBefore_spec, if_pos hc]
  rfl

/-- **The handshake ends when its deadline has passed** (client): if the clock is past the
deadline when `readPlainHs` (reading the ServerHello) or `flightLoop` (reading the server's
encrypted flight) needs another record, the handshake fails ("handshake timed out"), the
connection is marked failed, and nothing is received. -/
theorem readPlainHs_timeout (ms : Nat) (d : Int) (n : Nat) (hs : ByteArray) (w : World)
    (hp : parseHs hs = none) (hb : takeRecord w.st.rbuf = none) (hc : d ≤ w.clock w.ticks) :
    (run (readPlainHs ms d (n + 1) hs) w).1 = .error "TLS: handshake timed out" ∧
    (run (readPlainHs ms d (n + 1) hs) w).2.st.failed = true ∧
    (run (readPlainHs ms d (n + 1) hs) w).2.recvs = w.recvs := by
  simp only [readPlainHs, hp]
  rw [run_bind, show recvFuel = (recvFuel - 1) + 1 from rfl, readRecord_timeout ms d _ w hb hc]
  simp only [failConn_run]
  have := markFailed_quiet none { w with ticks := w.ticks + 1 } (Or.inr rfl)
  refine ⟨by simp, this.2.1, ?_⟩
  simp [markFailed, run_getSt_bind]

theorem flightLoop_timeout (ms : Nat) (d : Int) (shs : ByteArray) (v) (n : Nat) (buf : ByteArray) (f : AuthFlight)
    (w : World) (hf : f.f.st ≠ .connected) (hp : parseHs buf = none) (hb : takeRecord w.st.rbuf = none)
    (hc : d ≤ w.clock w.ticks) :
    (run (flightLoop ms d shs v (n + 1) buf f) w).1 = .error "TLS: handshake timed out" ∧
    (run (flightLoop ms d shs v (n + 1) buf f) w).2.st.failed = true ∧
    (run (flightLoop ms d shs v (n + 1) buf f) w).2.recvs = w.recvs := by
  simp only [flightLoop, hf, ite_false, hp]
  rw [run_bind, show recvFuel = (recvFuel - 1) + 1 from rfl, readRecord_timeout ms d _ w hb hc]
  simp only [failConn_run]
  have := markFailed_quiet none { w with ticks := w.ticks + 1 } (Or.inr rfl)
  refine ⟨by simp, this.2.1, ?_⟩
  simp [markFailed, run_getSt_bind]

end LeanTLS.Model
