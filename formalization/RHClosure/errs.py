#!/usr/bin/env python3
"""Résume un journal `lake build` : fichiers portant des erreurs propres (hors cascades d'import)."""
import collections, os, re, sys

lines = open(sys.argv[1]).read().splitlines()
show = int(sys.argv[2]) if len(sys.argv) > 2 else 8
blocks, cur = collections.OrderedDict(), None
for line in lines:
    m = re.match(r"error: (\S+?\.lean):(\d+):\d+: (.*)", line)
    if m:
        cur = [f"  l.{m.group(2)} {m.group(3)}"]
        blocks.setdefault(m.group(1), []).append(cur)
    elif re.match(r"(error|warning|info|trace|✖|✔|⚠|Note|Some)", line):
        cur = None
    elif cur is not None and len(cur) < show:
        cur.append("    " + line)
bad = [l for l in lines if re.match(r"error: .*bad import 'Mathlib", l)]
files = [os.path.join(d, f) for r in ("RHV3Lean", "RHV6Fresh") for d, _, fs in os.walk(r) for f in fs if f.endswith(".lean")]
done = sum(os.path.exists(".lake/build/lib/lean/" + f[:-5] + ".olean") for f in files)
print(f"compilés {done}/{len(files)} ; fichiers avec erreurs propres {len(blocks)} ; erreurs {sum(map(len, blocks.values()))}")
print("\n".join(bad))
for f, es in blocks.items():
    print(f"## {f} ({len(es)})")
    for e in es[:3]:
        print("\n".join(x[:220] for x in e))
