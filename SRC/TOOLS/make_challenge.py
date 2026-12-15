#!/usr/bin/env python3
"""Generate the VeriApps Challenge and its Lake project from the primary specs.

    python3 SRC/TOOLS/make_challenge.py           # regenerate
    python3 SRC/TOOLS/make_challenge.py --check   # fail if a file below is stale

Writes SRC/LEAN/SPEC/Challenge.lean and SRC/LEAN/SPEC/Challenge/: every primary spec as
`theorem LeanTLSProofs.<name> : LeanTLSSpec.<name> := sorry`, one file per topic of specs.csv, with
the specs.csv text as its docstring, and unchanged copies of the SPECS_FOR_HUMANS files in
Challenge/Definitions/. VeriLib's certificate checks that PROOFS proves exactly these statements.

Also writes SRC/LEAN/lakefile.toml, the root lakefile.toml with source folders relative to
SRC/LEAN (the checker builds the project that holds SPEC/), and copies lake-manifest.json and
lean-toolchain next to it. Nothing here is written by hand: change the specs or the root files.
"""
import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
import specs_csv

ROOT = specs_csv.ROOT
LEAN = ROOT / "SRC" / "LEAN"
SPECS = LEAN / "SPECS"
CHALLENGE = LEAN / "SPEC" / "Challenge"
SPEC_NS, PROOF_NS = "LeanTLSSpec", "LeanTLSProofs"
LAKE_HEADER = """\
# Generated from the root lakefile.toml by SRC/TOOLS/make_challenge.py; do not edit.
# The Lake project VeriLib certifies (SRC/LEAN, where SPEC/Challenge.lean is): the same libraries,
# executables and Mathlib, with srcDirs relative to this folder. Releases and CI build the root
# project. The Challenge (SPEC/Challenge.lean, SPEC/Challenge/) is part of no library.

"""


def plain(text):
    """A category or topic as a Lean module name part: `Privacy & Security` is Privacy_and_Security."""
    return re.sub(r"[^A-Za-z0-9]+", "_", text.replace("&", "and")).strip("_")


def files():
    """Every generated file: path -> text."""
    sfh = next(SPECS.glob("**/SPECS_FOR_HUMANS"))
    folder = {label: name for name, label in specs_csv.LABELS.items()}
    out, modules, category, claims = {}, [], "", None
    for cat, topic, text, name in specs_csv.rows()[1:]:
        if cat:
            category = cat
        elif topic:
            source = sfh / folder.get(category, category) / f"{topic}.lean"
            rel = source.relative_to(SPECS)
            out[CHALLENGE / "Definitions" / rel] = source.read_text(encoding="utf-8")
            modules.append(f"Challenge.{plain(category)}.{plain(topic)}")
            claims = CHALLENGE / plain(category) / f"{plain(topic)}.lean"
            out[claims] = (f"import Challenge.Definitions.{'.'.join(rel.with_suffix('').parts)}\n\n"
                           f"namespace {PROOF_NS}\n\n")
        else:
            out[claims] += f"/-- {text} -/\ntheorem {name} : {SPEC_NS}.{name} := sorry\n\n"
    for path in out:
        if path.is_relative_to(CHALLENGE) and not path.is_relative_to(CHALLENGE / "Definitions"):
            out[path] += f"end {PROOF_NS}\n"
    out[LEAN / "SPEC" / "Challenge.lean"] = "".join(f"import {m}\n" for m in modules)
    lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    out[LEAN / "lakefile.toml"] = LAKE_HEADER + lake.replace('srcDir = "SRC/LEAN/', 'srcDir = "')
    for name in ("lake-manifest.json", "lean-toolchain"):
        out[LEAN / name] = (ROOT / name).read_text(encoding="utf-8")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="write nothing; fail if a file is stale")
    check = ap.parse_args().check
    want = files()
    stale = [p for p, text in want.items() if not p.exists() or p.read_text(encoding="utf-8") != text]
    extra = [p for p in CHALLENGE.rglob("*") if p.is_file() and p not in want]
    claims = sum(text.count(" := sorry\n") for p, text in want.items() if p.is_relative_to(CHALLENGE))
    if check:
        for p in stale + extra:
            print(f"make_challenge: {p.relative_to(ROOT)} is stale; run: python3 SRC/TOOLS/make_challenge.py",
                  file=sys.stderr)
        if not stale and not extra:
            print(f"make_challenge: the Challenge is up to date ({claims} claims)")
        return 1 if stale or extra else 0
    for p in extra:
        p.unlink()
    for p in stale:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(want[p], encoding="utf-8", newline="\n")
    print(f"make_challenge: {claims} claims, {len(stale)} files written, {len(extra)} removed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
