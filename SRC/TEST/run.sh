#!/bin/sh
# The LeanTLS checks that do not need Lean: specs.csv and the VeriApps Challenge are up to date with
# the PRIMARY SPEC docstrings, the CODE/SPECS/PROOFS imports go one way, and the version tlsget and
# lbrowse print (LeanBrowse.Cli.version) is lakefile.toml's. The Lean tests are the specs
# themselves (`lake build`), and the known-answer tests in PROOFS; with --lean this also runs the
# build and the axiom audit of every spec in specs.csv.
#   sh SRC/TEST/run.sh [--lean]
set -eu
cd "$(dirname "$0")/../.."
python3 SRC/TOOLS/specs_csv.py --check
python3 SRC/TOOLS/make_challenge.py --check
python3 SRC/TOOLS/check_layers.py
v=$(sed -n 's/^version = "\(.*\)"$/\1/p' lakefile.toml)
grep -q "^def version : String := \"$v\"$" SRC/LEAN/CODE/LeanBrowse/Cli.lean ||
  { echo "LeanBrowse.Cli.version is not lakefile.toml's version $v"; exit 1; }
echo "version: LeanBrowse.Cli.version is lakefile.toml's $v"
if [ "${1:-}" = "--lean" ]; then
  lake build
  lake build tlsget lbrowse
  python3 SRC/packaging/check_axioms.py specs.csv LeanTLSSpec LeanTLSProofs LeanTLSSpec LeanTLSProofs
fi
echo "tests: ok"
