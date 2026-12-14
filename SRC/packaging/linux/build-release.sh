#!/bin/sh
# Builds, checks and packs the Linux release of LeanTLS (the tlsget and lbrowse programs),
# offline and reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# The programs are built from SRC/LEAN/CODE alone and use no Lake dependency. The proofs
# (LeanTLSMath) use Mathlib, so step 1 builds the Mathlib modules they import from the pinned
# sources in DEPS_DIR (SRC/packaging/deps.txt): that is most of the build time.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 deps=$2 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 0. Lake dependencies from DEPS_DIR, not the network.
sh "$root/SRC/packaging/use-deps.sh" "$deps" "$work"

# 1. Build the libraries (every proof) and the two executables. Lean reports every sorry as
#    "declaration uses 'sorry'"; fail on it (comments that mention sorry are fine).
cd "$root"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build tlsget lbrowse
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: specs.csv up to date, one-way imports, the axiom audit of every spec in specs.csv.
sh "$root/SRC/TEST/run.sh"
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" LeanTLSSpec LeanTLSProofs LeanTLSSpec LeanTLSProofs

# 3. Stage.
dist="$work/dist/LeanTLS"
mkdir -p "$dist/bin"
cp .lake/build/bin/tlsget .lake/build/bin/lbrowse "$dist/bin/"
cp "$root/LICENSE" "$root/README.md" "$dist/"
strip "$dist/bin/tlsget" "$dist/bin/lbrowse"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - LeanTLS) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
