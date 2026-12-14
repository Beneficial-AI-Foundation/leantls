import LeanTLS.Server
/-!
# Words the specifications use: the connection model

Definitions only, moved here from the proof files that introduced them (`Spec/IOModel`,
`Spec/IOPaths`, `Spec/IODispatch`, `Spec/ReadKeys`, `Requirements`, `Requirements/Engine`) so
that the specifications can be stated without importing any proof. Names and namespaces are
unchanged. `Model.run` runs a connection program over a pure `World` (input stream, random tape,
clock); the proofs show it is the interpreter the binaries use (`Model.run_eq_interp`).
-/

namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng

/-- The bytes `tape[p], …, tape[p+n-1]`. -/
def seg (tape : Nat → UInt8) (p n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => tape (p + i)⟩

structure World where
  /-- what each receive returns, in order (`none`: a receive that timed out); then end of stream -/
  input : List (Option ByteArray)
  /-- everything sent, in order -/
  out : List ByteArray := []
  /-- the random tape -/
  tape : Nat → UInt8
  /-- the first unused position of the tape -/
  pos : Nat := 0
  /-- every random draw so far: `(start, length)` -/
  draws : List (Nat × Nat) := []
  /-- the clock: the `i`-th reading gives `clock i` (milliseconds) -/
  clock : Nat → Int := fun _ => 0
  /-- how many clock readings so far -/
  ticks : Nat := 0
  /-- the wait (ms) of every receive so far -/
  recvs : List Nat := []
  /-- the connection state -/
  st : St := {}

/-- One receive from the input stream. -/
def recvOf : List (Option ByteArray) → Option (Option ByteArray) × List (Option ByteArray)
  | [] => (some none, [])
  | none :: r => (none, r)
  | some b :: r => (some (some b), r)

/-- Run a program in the world: its result (or failure message) and the world afterwards. -/
def run : Prog α → World → Except String α × World
  | .pure a, w => (.ok a, w)
  | .send b k, w => run k { w with out := w.out ++ [b] }
  | .trySend b k, w => run k { w with out := w.out ++ [b] }
  | .recv ms k, w =>
    run (k (recvOf w.input).1) { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] }
  | .random n k, w =>
    run (k (seg w.tape w.pos n)) { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] }
  | .now k, w => run (k (w.clock w.ticks)) { w with ticks := w.ticks + 1 }
  | .get k, w => run (k w.st) w
  | .set s k, w => run k { w with st := s }
  | .fail m, w => (.error m, w)

/-- The model's effects, in a pure state-and-exception monad. -/
def modelEffects : Effects (ExceptT String (StateM World)) where
  send b := modify fun w => { w with out := w.out ++ [b] }
  trySend b := modify fun w => { w with out := w.out ++ [b] }
  recv ms := modifyGet fun w =>
    ((recvOf w.input).1, { w with input := (recvOf w.input).2, recvs := w.recvs ++ [ms] })
  random n := modifyGet fun w =>
    (seg w.tape w.pos n, { w with pos := w.pos + n, draws := w.draws ++ [(w.pos, n)] })
  now := modifyGet fun w => (w.clock w.ticks, { w with ticks := w.ticks + 1 })
  get := do return (← getThe World).st
  set s := modify fun w => { w with st := s }
  fail msg := throw msg

/-- Concatenation of the sends. -/
def flat : List ByteArray → ByteArray
  | [] => .empty
  | b :: l => b ++ flat l

/-- Records protecting messages `ms` under traffic secret `sec`, sequence numbers `s, s+1, …`. -/
def sealedRun (sec : ByteArray) (kl : Nat) (s : Nat) : List (UInt8 × ByteArray) → ByteArray
  | [] => .empty
  | (ty, c) :: ms => sealRecord (trafficKeys sec kl).key (trafficKeys sec kl).iv s ty c ++ sealedRun sec kl (s + 1) ms

/-- Everything sent under a sequence of traffic secrets: each secret's records from sequence
number 0. -/
def epochBytes (kl : Nat) : List (ByteArray × List (UInt8 × ByteArray)) → ByteArray
  | [] => .empty
  | (sec, ms) :: es => sealedRun sec kl 0 ms ++ epochBytes kl es

/-- The direction for traffic secret `sec` after `n` records. -/
def dirAt (sec : ByteArray) (kl : Nat) (n : Nat) : Dir := { keys := trafficKeys sec kl, secret := sec, seq := n }

/-- A message a side may protect: at most 2^14 bytes of content (§5.1) of type alert,
handshake or application data. -/
def MsgOK (m : UInt8 × ByteArray) : Prop := m.2.size ≤ maxPlaintextLen ∧ (m.1 = 21 ∨ m.1 = 22 ∨ m.1 = 23)

/-- **The sending invariant**, for a side whose keys are installed and whose plaintext output was
`pre`: everything sent after `pre` is records under a sequence of traffic secrets, each numbered
0, 1, 2, … with no gap and no repeat; the stored sending direction is the last secret's with the
next unused sequence number; every protected message is `MsgOK`; and **no secret protects more
than `keyRecordLimit` records** (RFC 9846 §5.5). -/
def SealInv (pre : ByteArray) (w : World) : Prop :=
  ∃ (kl : Nat) (es : List (ByteArray × List (UInt8 × ByteArray))) (sec : ByteArray) (ms : List (UInt8 × ByteArray)),
    w.st.wr = some (dirAt sec kl ms.length) ∧ flat w.out = pre ++ epochBytes kl (es ++ [(sec, ms)]) ∧
    (∀ e ∈ es ++ [(sec, ms)], ∀ m ∈ e.2, MsgOK m) ∧
    ∀ e ∈ es ++ [(sec, ms)], e.2.length ≤ keyRecordLimit

/-- `p` preserves `I`: from every world satisfying `I`, the world after running `p` does. -/
def Pres (I : World → Prop) (p : Prog α) : Prop := ∀ w, I w → I (run p w).2

end LeanTLS.Model

namespace LeanTLS.Model
open LeanTLS TLS13 Record Eng Server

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

/-- The run stopped with an error after `markFailed (some a)`: the connection is marked failed
and alert `a` was sent once (`markFailed_alert`: one record, sealed under the current sending key
when there is one, plaintext before) unless it had already failed. -/
def AbortsWith (a : Nat) (w : World) (r : Except String α × World) : Prop :=
  (∃ m, r.1 = .error m) ∧ r.2 = (run (markFailed (some a)) w).2

end LeanTLS.Model

namespace LeanTLS.Requirements
open LeanTLS TLS13 Record

/-- `Dir.seal` applied to a list of records in turn (what `Dir.sealAll` does, one record at a
time). -/
def sealRun (d : Dir) : List (UInt8 × ByteArray) → Option (List ByteArray × Dir)
  | [] => some ([], d)
  | (ty, c) :: ms =>
    match d.seal ty c with
    | none => none
    | some (r, d') =>
      match sealRun d' ms with
      | none => none
      | some (rs, d'') => some (r :: rs, d'')

/-- Successive writes on one connection, each through `Dir.sendStep` with the direction the
previous one returned (what the engine does: `sendSealed` and `closeOp` store the direction
`Dir.sendStep` returns before sending; `T31_seal_inv` proves it for whole connections). The result is the bytes each write
sends. -/
def writeRun (d : Dir) : List (UInt8 × ByteArray) → Option (List ByteArray × Dir)
  | [] => some ([], d)
  | (ty, data) :: ws =>
    match Dir.sendStep ty data d with
    | (none, _) => none
    | (some out, d') => (writeRun d' ws).map fun (outs, d'') => (out :: outs, d'')

/-- **T15a — handshake message order (§4, §4.4.1, §4.5.3, Appendix A).**
"Protocol messages MUST be sent in the order defined in Section 4.5.1 and shown in the diagrams in
Section 2. A peer which receives a handshake message in an unexpected order MUST abort the
handshake with an "unexpected_message" alert."

Proved: the client's transition table `clientStep` reaches `connected` from `waitEE` exactly on
the RFC sequence EncryptedExtensions, Certificate, CertificateVerify, Finished; every other message
type in any state is refused (`flightStep` then answers `unexpected_message`, 10). -/
def clientRun : CState → List Nat → Option CState
  | st, [] => some st
  | st, t :: ts => (clientStep st t).bind (clientRun · ts)

end LeanTLS.Requirements

namespace LeanTLS.Requirements
open LeanTLS TLS13 Record Eng Model Server

/-- The plaintext records `plainRecords ty ver body` (non-empty `body`) are records of type `ty`
and version `ver` whose fragments, in order, are exactly `body`. -/
def wireRecs (ty ver : Nat) : List ByteArray → ByteArray
  | [] => .empty
  | c :: cs => Model.wireRec ty ver c ++ wireRecs ty ver cs

/-- The concatenation of a list of byte strings. -/
def joinAll : List ByteArray → ByteArray
  | [] => .empty
  | c :: cs => c ++ joinAll cs

/-- The part of a direction a KeyUpdate changes: keys and traffic secret. -/
def gen (d : Dir) : TrafficKeys × ByteArray := (d.keys, d.secret)

/-- The number of KeyUpdate messages `handlePost t n` takes from the buffer, by `parseHs` and
`postHandshake`; counting stops at the first message refused. -/
def kuCount (t : Bool) : Nat → ByteArray → Nat
  | 0, _ => 0
  | n + 1, buf =>
    match parseHs buf with
    | none => 0
    | some (ty, body, rest) =>
      match postHandshake t ty body rest with
      | .ignore => kuCount t n rest
      | .keyUpdate _ => kuCount t n rest + 1
      | .fatal _ => 0

/-- `k` KeyUpdate generations: `Dir.next` applied `k` times. -/
def nextN : Nat → Dir → Dir
  | 0, d => d
  | k + 1, d => nextN k d.next

end LeanTLS.Requirements
