# Stability

## What is proved here

Nothing yet: this folder has no specs. Some structural facts hold by construction and are checked
by Lean, but are not stated as specs: the pure core (hashing, encryption, parsing, the HTML
tokenizer) uses only total functions (no `partial`), so it always terminates.

## Open obligations (wanted, not proved)

- **No hangs.** The record readers and connection loops in `Client.lean`, `Server.lean` and
  `LeanBrowse/Http.lean` are `partial` (they wait for the network); the server takes a timeout
  from its caller. No spec bounds how long a connection or a handshake can take.
- **Bounded memory.** No spec bounds the memory used per connection; for example, a server may
  send a very large certificate chain or page.
- **No crash on malformed input.** Lean code cannot write outside its memory, and the parsers
  return errors rather than failing, but no spec states that the programs never panic on any
  input.
