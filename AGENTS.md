# Conventions for changes to this repository

- Layout: the Lake project is the repository root (`lakefile.toml`); every Lean file is under
  `SRC/LEAN`, in CODE (implementation), SPECS (statements) and PROOFS (proofs). CODE imports
  only CODE; SPECS imports CODE and SPECS; PROOFS imports anything. `python3 SRC/TOOLS/check_layers.py`
  checks this. The executables `tlsget`, `lbrowse` and `tlsserve` are built from CODE alone.
- Module names do not follow the folders: `SRC/LEAN/PROOFS/LeanTLS/Spec/IOModel.lean` is still
  `LeanTLS.Spec.IOModel`, so downstream `import`s keep working. Each library in `lakefile.toml`
  lists its modules by name (`globs`), and no module may belong to two libraries: when you add,
  move or remove a module, update the globs of its library.
- `LeanTLSMath` (Mathlib) is proof-only: nothing in CODE or SPECS may import it or Mathlib.
- Every guarantee is a `def <name> : Prop` in SPECS with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  docstring (the marker alone on its line, the `def` directly after the docstring), and exactly
  one proof `theorem <name> : <spec>` of the same name in PROOFS.
  - Primary specs (shown on veriapps.org): namespace `LeanTLSSpec`, in
    `SRC/LEAN/SPECS/LeanTLSSpec/SPECS_FOR_HUMANS/<Category>/<Topic>.lean`; proofs in namespace
    `LeanTLSProofs`, in `SRC/LEAN/PROOFS/LeanTLSProofs/<Category>/<Topic>.lean`. Categories:
    `Privacy & Security` (folder `PrivacyAndSecurity`), `Stability`, `Correctness` (in that order); the topic order is the
    category's `ORDER` file. A primary spec is the conjunction of the secondary specs it rests on.
  - Secondary specs: `SRC/LEAN/SPECS/LeanTLSSpec/SECONDARY_SPECS/`, namespace
    `LeanTLS.Requirements.Spec` (or `LeanTLSMath.Requirements.Spec`, `LeanBrowse.BrowserSpec`).
    Each is the statement of one requirement theorem T1-T105 (or browser theorem) copied word for
    word, proved in `SRC/LEAN/PROOFS/LeanTLSProofs/Secondary/` by `:= @<the theorem>`. When you
    change a requirement theorem, change its secondary spec the same way.
  - Definitions needed only to state specs live in SPECS (`LeanTLS/Spec/Defs/*`, the reference
    models `LeanTLS/Spec/*Spec.lean`); keep their names and namespaces.
- Primary spec English (C.3 of the VeriApps guidelines): one to three plain sentences for someone
  who has never programmed; a fair summary of the Lean that never claims more than it, with every
  assumption, exception and scope stated (the trusted OS randomness, socket and clock; the
  compiler; RSA p and q prime). Recheck the English whenever the statement changes. Merge specs a
  reader could not tell apart.
- specs.csv at the root is generated: `python3 SRC/TOOLS/specs_csv.py --output specs.csv`, and
  `--check` (run by `sh SRC/TEST/run.sh`) fails if it is stale. Never edit it by hand.
- The VeriApps Challenge (`SRC/LEAN/SPEC/`) and the Lake project around it (`SRC/LEAN/lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`) are generated too: after changing a primary spec or the
  root lakefile run `python3 SRC/TOOLS/make_challenge.py`.
- VeriLib checks the Challenge with about 15 GB of memory, half of it taken by Mathlib's files, and
  several Lean processes at once. Keep every proof module under about 1.5 GB: split a `decide +kernel`
  over many hash or cipher blocks into lemmas with literal results (`LeanTLS.Spec.Server`), or
  evaluate with `LeanTLS.Spec.KernelEval`.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no `sorry`, no new `axiom`; `native_decide` only in the existing known-answer
  tests. Every spec in specs.csv may use only the axioms propext, Classical.choice, Quot.sound:
  `python3 SRC/packaging/check_axioms.py specs.csv LeanTLSSpec LeanTLSProofs LeanTLSSpec LeanTLSProofs`.
- Build: `lake build` (all libraries: every proof and spec) and `lake build tlsget lbrowse tlsserve` (the
  programs). `sh SRC/TEST/run.sh --lean` runs the build, the checks and the axiom audit.
- veriapps-build.toml builds offline from pinned `[[source]]` files only (no URLs, no downloads);
  `SRC/packaging/deps.txt` is the same list for the build scripts. When `lake-manifest.json`
  changes, update both with the new revs and sha256s.
