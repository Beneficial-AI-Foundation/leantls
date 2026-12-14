#!/bin/sh
# Points Lake at the Lake dependencies unpacked from DEPS_DIR instead of the network.
#   sh SRC/packaging/use-deps.sh DEPS_DIR WORK_DIR
# DEPS_DIR holds <name>/<file> (or <file>) for every line of SRC/packaging/deps.txt; each sha256 is
# checked, the archive unpacked into WORK_DIR/deps/<name>, and a path entry per package written to
# .lake/package-overrides.json, which replaces the manifest's git entry. If Lake ignored it, it
# would try to clone and fail loudly (the build has no network).
set -eu
[ $# -eq 2 ] || { echo "usage: $0 DEPS_DIR WORK_DIR" >&2; exit 2; }
deps=$1 work=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
entries=""
while read -r name file sum; do
  case "$name" in ''|'#'*) continue;; esac
  path="$deps/$name/$file"; [ -f "$path" ] || path="$deps/$file"
  [ -f "$path" ] || { echo "missing $file in $deps" >&2; exit 1; }
  [ "$(sha "$path")" = "$sum" ] || { echo "sha256 mismatch: $file" >&2; exit 1; }
  mkdir -p "$work/deps/$name"
  tar -xzf "$path" -C "$work/deps/$name" --strip-components=1
  cfg=lakefile.lean; [ -f "$work/deps/$name/lakefile.toml" ] && cfg=lakefile.toml
  entries="$entries${entries:+,}{\"type\":\"path\",\"name\":\"$name\",\"dir\":\"$work/deps/$name\",\"inherited\":false,\"scope\":\"\",\"configFile\":\"$cfg\",\"manifestFile\":\"lake-manifest.json\"}"
done < "$root/SRC/packaging/deps.txt"
mkdir -p "$root/.lake"
printf '{"version": "1.3.0", "packages": [%s]}\n' "$entries" > "$root/.lake/package-overrides.json"
echo "use-deps: $(grep -c '"type":"path"' "$root/.lake/package-overrides.json" 2>/dev/null || true) override file written"
