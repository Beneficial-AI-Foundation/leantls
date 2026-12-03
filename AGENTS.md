# Conventions for changes to this repository

- Layout: SRC/LEAN is the Lake project with CODE (implementation), SPEC (statements) and PROOF
  (proofs). CODE imports neither SPEC nor PROOF; SPEC imports CODE only.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : <Lib>Spec.<name>` in PROOF.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs too):
  SRC/LEAN/SPEC/<Lib>Spec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean.
  SECONDARY = used by another spec's proof: SRC/LEAN/SPEC/<Lib>Spec/SECONDARY_SPECS/<Group>.lean.
  Regenerate the graph (SRC/TOOLS/SpecGraph.lean) after changing proofs, and reclassify.
- Each category folder has a README saying what is proved and what is not (open obligations).
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Security, Privacy, Stability, Correctness. The docstrings and
  specs.csv say the same thing. Regenerate it whenever specs change.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.

Specific to LeanTLS:

- Here `<Lib>` is `LeanTLS`: specs live in namespace `LeanTLSSpec`, proofs in `LeanTLSProofs`.
  Column D of specs.csv uses the full proof name (`LeanTLSProofs.<name>`), because most spec
  proofs restate a lemma of the same short name in a `LeanTLS.*` namespace.
- Lemmas about the code live in `PROOF/LeanTLSProofs/Lemmas/<module path>.lean`, one file per CODE
  module. Known-answer checks (RFC test vectors) live in `PROOF/LeanTLSProofs/Vectors/`, and the
  data they are stated about in `SPEC/LeanTLSSpec/Data/`. Prove new known answers with
  `decide +kernel`. The older checks that still use `native_decide` (axiom `Lean.ofReduceBool`)
  are tests, not specs: they must not appear in specs.csv until they are moved to the kernel.
- Exception: the proof that the fast Poly1305 equals its definition (`macFast_eq`) stays in
  `CODE/LeanTLS/Poly1305.lean`, because the `@[csimp]` lemma that makes the compiled code use the
  fast version must be next to the code.
- Build with `cd SRC/LEAN && lake build` (every proof) and `lake build tlsget lbrowse` (the
  programs). Regenerate the graph with `lake env lean --run ../TOOLS/SpecGraph.lean`, and
  specs.csv from the PRIMARY docstrings.
