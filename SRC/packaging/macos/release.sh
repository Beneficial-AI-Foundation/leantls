#!/bin/bash
# LeanTLS release (the tlsget and lbrowse programs) for macOS on Apple silicon, offline and
# reproducible. The programs link no C libraries of their own; the proofs use Mathlib, built
# from the pinned sources in <deps_dir> (SRC/packaging/deps.txt).
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P); mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
OUTPUT=LeanTLS-macos-arm64.zip
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4.36.0,' || fail "$TOOLCHAIN is not Lean 4.36.0"
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX

WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT
sh "$ROOT/SRC/packaging/use-deps.sh" "$DEPS" "$WORK"

cd "$ROOT"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build tlsget lbrowse
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
sh "$ROOT/SRC/TEST/run.sh"
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" LeanTLSSpec LeanTLSProofs LeanTLSSpec LeanTLSProofs

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/LeanTLS"; mkdir -p "$STAGE/bin"
cp .lake/build/bin/tlsget .lake/build/bin/lbrowse "$STAGE/bin/"
cp "$ROOT/LICENSE" "$ROOT/README.md" "$STAGE/"
for exe in tlsget lbrowse; do
  strip -S "$STAGE/bin/$exe"
  codesign --force --sign - "$STAGE/bin/$exe"
  otool -l "$STAGE/bin/$exe" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "$exe does not target macOS 14.0"
done
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
