"""E301 : extraction de l'inventaire R1–R136 + C126 (AUDIT_CONTRAINTES_C126.md) -> rigidities.json."""
import json, re, pathlib
src = pathlib.Path(__file__).parent.parent / "E264_E300_LocalSynchronization" / "AUDIT_CONTRAINTES_C126.md"
rows = []
for line in src.read_text().splitlines():
    if not re.match(r"^\| (R\d+|C126)", line):
        continue
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    rid = c[0].split()[0]
    names = re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)` ✓", c[3]) if len(c) > 3 else []
    rows.append(dict(id=rid, sem=c[1], math=c[2] if len(c) > 2 else "", lean=names,
                     statut=c[4] if len(c) > 4 else "", dep_rh=c[5] if len(c) > 5 else ""))
json.dump(rows, open(pathlib.Path(__file__).parent / "rigidities.json", "w"), ensure_ascii=False, indent=1)
allnames = sorted({n for r in rows for n in r["lean"]})
open(pathlib.Path(__file__).parent / "lean_names.txt", "w").write("\n".join(allnames) + "\n")
print(len(rows), "lignes,", len(allnames), "noms Lean")
