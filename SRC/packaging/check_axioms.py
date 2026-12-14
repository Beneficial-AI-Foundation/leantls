#!/usr/bin/env python3
"""Fail unless every spec in specs.csv (column 4) has a proof that proves exactly that spec and
uses only the standard axioms propext, Classical.choice and Quot.sound (or an axiom that
allowed-axioms.txt, next to this script, lists for it).

    python3 SRC/packaging/check_axioms.py specs.csv LeanTLSSpec LeanTLSProofs LeanTLSSpec LeanTLSProofs

Arguments: specs.csv, the spec namespace, the proof namespace, then the modules to import (enough
to reach every spec and proof). Run it from the Lake project folder (the repository root) after
`lake build`: it calls `lake env lean`. Column 4 holds the spec's name as written after `def`
(or its full name `<SpecNs>.<name>`); the spec is `<SpecNs>.<name>` and its proof
`<ProofNs>.<name>`. For each, the check elaborates `example : <spec> := <proof>` (the proof
proves that spec, not something else) and prints `#print axioms <proof>`.

allowed-axioms.txt (optional): one line per exception, "<full proof name> <axiom pattern>", the
pattern matched with fnmatch. LeanTLS lists none. Anything else (sorryAx, another axiom) fails."""
import csv, fnmatch, os, re, subprocess, sys, tempfile

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
if len(sys.argv) < 5:
    sys.exit(__doc__)
specs_csv, spec_ns, proof_ns, modules = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]

allowed = {}
allow_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'allowed-axioms.txt')
if os.path.exists(allow_file):
    for line in open(allow_file, encoding='utf-8'):
        parts = line.split('#', 1)[0].split()
        if len(parts) == 2:
            allowed.setdefault(parts[0], []).append(parts[1])
        elif parts:
            sys.exit(f'{allow_file}: expected "<proof name> <axiom pattern>": {line.strip()}')

rows = list(csv.reader(open(specs_csv, encoding='utf-8-sig')))[1:]
specs, bad = [], []
for i, r in enumerate(rows, start=2):
    desc, name = (r[2].strip() if len(r) > 2 else ''), (r[3].strip() if len(r) > 3 else '')
    if name:
        if '.' not in name:
            name = f'{spec_ns}.{name}'
        if not name.startswith(spec_ns + '.'):
            bad.append(f'row {i}: {name} is not in namespace {spec_ns}')
        specs.append(name)
    elif desc:
        bad.append(f'row {i}: a description without a Lean name')
if bad:
    sys.exit('specs.csv:\n' + '\n'.join(bad))
if not specs:
    sys.exit('no Lean names in specs.csv: nothing to certify')
if len(set(specs)) != len(specs):
    sys.exit('specs.csv lists a Lean name twice')
proofs = [proof_ns + n[len(spec_ns):] for n in specs]

src = ''.join(f'import {m}\n' for m in modules)
src += ''.join(f'example : {s} := {p}\n' for s, p in zip(specs, proofs))
src += ''.join(f'#print axioms {p}\n' for p in proofs)
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
    f.write(src)
try:
    r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
finally:
    os.unlink(f.name)
out = r.stdout + r.stderr
if r.returncode != 0 or re.search(r':\d+:\d+: error', out):
    sys.exit('lean failed (a missing proof, or a proof of another statement?):\n' + out)
found = re.findall(r'depends on axioms: \[([^\]]*)\]|does not depend on any axioms', out)
if len(found) != len(proofs):
    sys.exit(f'expected {len(proofs)} results, got {len(found)}:\n' + out)
failed, trusted, union = [], [], set()
for name, axioms in zip(proofs, found):
    union |= {a.strip() for a in axioms.split(',') if a.strip()}
    used = {a.strip() for a in axioms.split(',') if a.strip()} - STANDARD
    ok = {a for a in used if any(fnmatch.fnmatchcase(a, p) for p in allowed.get(name, []))}
    if ok:
        trusted.append(f'{name}: {sorted(ok)}')
    if used - ok:
        failed.append(f'{name}: {sorted(used - ok)}')
if failed:
    sys.exit('non-standard axioms (sorryAx means a sorry):\n' + '\n'.join(failed))
for t in trusted:
    print('trusted (listed in allowed-axioms.txt):', t)
print('axioms used, over all specs:', ', '.join(sorted(union)) or 'none')
print(f'axioms ok: {len(proofs)} specs, each proved by {proof_ns}.<name> with only '
      'propext, Classical.choice, Quot.sound' + (f'; {len(trusted)} with listed exceptions' if trusted else ''))
