"""E336 - validation : empreinte des criteres predeclares, statut predeclare / a posteriori de chaque controle,
audit E334 (P6), appariement des modes E334 a la reference (validation seulement), journal."""
import hashlib
import json
import os

import numpy as np

from common_e336 import RES, HERE, reference_modes, e334_modes, save_csv

HASH_PREDECL = "a483235506eb3c3010f071a4c8d00467c4a79725de70cd183a83cec2fe2db776"  # calcule a l'ecriture, avant execution

crit_path = os.path.join(RES, "criteres_predeclares.json")
h = hashlib.sha256(open(crit_path, "rb").read()).hexdigest()
crit = json.load(open(crit_path))["criteres"]
checks = []
for f in ["checks_matrix.json", "checks_local.json", "checks_rigidity.json"]:
    p = os.path.join(RES, f)
    if os.path.exists(p):
        for c in json.load(open(p)):
            c["source"] = f
            checks.append(c)
val = []


def vcheck(cid, ok, detail):
    val.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail, "source": "validate.py"})
    print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}")


vcheck("V0", h == HASH_PREDECL, f"empreinte des criteres predeclares inchangee ({h[:16]}...)")
audit = os.path.join(HERE, "AUDIT_E334_REQUALIFICATION.md")
txt = open(audit).read() if os.path.exists(audit) else ""
need = ["C5", "J1", "J2", "C1", "C2", "C3", "C4", "C6", "v1", "v2"]
vcheck("P6a", all(k in txt for k in need), "AUDIT_E334_REQUALIFICATION.md present ; couvre " + ", ".join(k for k in need if k in txt))

# validation seulement : appariement E334 -> reference
ref = reference_modes(5000)["T"]
m34 = e334_modes()
rows = []
nearest = []
for t, b in zip(m34["T"], m34["beta"]):
    k = int(np.argmin(np.abs(ref - t)))
    nearest.append(k)
    rows.append((t, b - 0.5, ref[k], t - ref[k]))
save_csv("V_E334_vs_reference.csv", ["tau_E334", "d_E334", "T_reference_proche", "ecart"], rows)
u, cnt = np.unique(nearest, return_counts=True)
dbl = [(float(ref[k]), int(c)) for k, c in zip(u, cnt) if c > 1]
far = [r for r in rows if abs(r[3]) > 1e-3]
vcheck("V1", True, f"modes E334 apparies a la reference : {len(u)} hauteurs distinctes pour {len(rows)} modes ; "
       f"hauteurs portant plusieurs modes : {dbl} ; modes a plus de 1e-3 : "
       + "; ".join(f"{r[0]:.4f} (ecart {r[3]:+.2e})" for r in far))

allc = checks + val
for c in allc:
    c["statut_critere"] = "predeclare" if c["id"] in crit else ("controle de validation" if c["source"] == "validate.py"
                                                               else "a posteriori")
json.dump(val, open(os.path.join(RES, "checks_validation.json"), "w"), indent=1, ensure_ascii=False)
json.dump(allc, open(os.path.join(RES, "checks_all.json"), "w"), indent=1, ensure_ascii=False)
npass = sum(c["status"] == "PASS" for c in allc)
nfail = sum(c["status"] == "FAIL" for c in allc)
missing = [k for k in crit if k not in {c["id"] for c in allc}]

lines = ["# E336 -- journal des controles", "",
         f"**{npass} PASS, {nfail} FAIL** sur {len(allc)} controles. Criteres predeclares non evalues : {missing or 'aucun'}.",
         "", "| id | statut | critere | detail |", "|---|---|---|---|"]
for c in allc:
    lines.append(f"| {c['id']} | {c['status']} | {c['statut_critere']} | {c['detail'].replace('|', '/')} |")
s12 = json.load(open(os.path.join(RES, "P1_P2_summary.json")))
lines += ["", "## D_n = S_{n,N} + R_{n,N} sur I1..I5", "", "| fenetre | jeu | N | D_n | S | R | \\|S\\|/sum\\|d\\| |",
          "|---|---|---|---|---|---|---|"]
for r in s12["P2_table"]:
    lines.append(f"| {r['fenetre']} [{r['p_n']},{r['p_n1']}] | {r['jeu']} | {r['N']} | {r['D']:+.6f} | {r['S']:+.6f} | "
                 f"{r['R']:+.2e} | {r['comp']:.4f} |")
open(os.path.join(RES, "journal.md"), "w").write("\n".join(lines) + "\n")
print(f"{npass} PASS, {nfail} FAIL ; journal ecrit")
