#!/usr/bin/env python3
"""E343 — contrôle de non-circularité du PRODUCTEUR (premiers seuls).

(1) Statique : aucun accès aux zéros (zetazero, Odlyzko, data/, certificats E176/E185), aucune hauteur connue écrite
    en dur, aucun comptage N(T), aucune coupure, aucune bande de fréquences imposée, aucune valeur de β imposée.
(2) Dynamique : le producteur est rejoué (échantillon réduit) dans un sous-processus où `open` refuse tout chemin hors
    de producer/ et producer_out/ et où mpmath est inaccessible ; la sortie réduite doit être identique octet pour octet
    à une seconde exécution sous la même garde (déterminisme), et les couples du stade K = 3 identiques à ceux publiés.
"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROD = HERE / "producer"
FORBIDDEN = [r"zetazero", r"odlyzko", r"siegelz", r"riemannzeta", r"mpmath", r"/data/", r"e176", r"e185", r"14\.13",
             r"21\.02", r"25\.01", r"30\.42", r"zeros1", r"n_cut", r"t_cut", r"band\s*=", r"beta\s*=\s*0\.5\b", r"0\.5\s*\+\s*1j"]
LOG = []


def check(name, ok, detail):
    LOG.append(dict(test=name, status="PASS" if ok else "FAIL", detail=detail))
    print(("PASS " if ok else "FAIL ") + name + " — " + detail)


def main():
    hits = []
    for f in sorted(PROD.glob("*.py")):
        txt = f.read_text().lower()
        for pat in FORBIDDEN:
            for m in re.finditer(pat, txt):
                hits.append(f"{f.name}:{txt[:m.start()].count(chr(10)) + 1}:{pat}")
    check("static_scan_producer", not hits, "aucun motif interdit" if not hits else "; ".join(hits))
    guard = f"""
import builtins, io, os, sys
ALLOW = ({str(PROD)!r}, {str(HERE / 'producer_out')!r})
_open = builtins.open
def guarded(file, *a, **k):
    p = os.path.realpath(str(file))
    if not (p.startswith(ALLOW) or p.startswith('/usr') or '/site-packages/' in p or p.startswith('/proc') or p.startswith('/dev')):
        raise PermissionError('E343 garde : lecture interdite ' + p)
    return _open(file, *a, **k)
builtins.open = guarded; io.open = guarded
sys.modules['mpmath'] = None
sys.path.insert(0, {str(PROD)!r})
import numpy as np, json
import inverse_gaps as ig
P = ig.Primes(2000)
r = ig.invert(P.consecutive(11, g=36), P, 'guard', np.random.default_rng(0), k_max=3)
print('GUARD_JSON ' + json.dumps(r['stages'][0]['couples']))
"""
    outs = []
    for _ in range(2):
        p = subprocess.run([sys.executable, "-E", "-c", guard], capture_output=True, text=True, cwd="/tmp")
        line = next((ln for ln in p.stdout.splitlines() if ln.startswith("GUARD_JSON ")), "")
        outs.append((p.returncode, line, p.stderr[-300:]))
    check("guarded_rerun_exit", all(o[0] == 0 for o in outs), "codes " + ", ".join(str(o[0]) for o in outs) + ("" if all(o[0] == 0 for o in outs) else " : " + outs[0][2]))
    check("guarded_rerun_deterministic", outs[0][1] == outs[1][1] and outs[0][1] != "", hashlib.sha256(outs[0][1].encode()).hexdigest()[:16])
    pub = json.loads((HERE / "producer_out" / "inverse_gaps.json").read_text())
    ref = next(r for r in pub["results"] if r["label"] == "consecutive_36_from_11")["stages"][0]["couples"]
    got = json.loads(outs[0][1][len("GUARD_JSON "):]) if outs[0][1] else None
    same = got is not None and all(abs(a["T"] - b["T"]) < 1e-9 and abs(a["beta"] - b["beta"]) < 1e-9 for a, b in zip(got, ref))
    check("guarded_rerun_matches_published_K3", same, "couples K=3 identiques aux sorties publiées" if same else f"écart : {got} vs {ref}")
    (HERE / "producer_out" / "noncircularity_log.json").write_text(json.dumps(dict(log=LOG), indent=1))


if __name__ == "__main__":
    main()
