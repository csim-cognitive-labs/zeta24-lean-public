#!/usr/bin/env python3
"""E342 — contrôle de non-circularité du PRODUCTEUR.

(1) Statique : aucun fichier de producer/ ne contient d'accès aux zéros (zetazero, Odlyzko,
    fichiers data/, certificats E176/E185) ni de hauteur connue écrite en dur.
(2) Dynamique : le producteur est rejoué dans un sous-processus où `open` refuse tout chemin
    hors de producer/ et producer_out/, où mpmath.zetazero / siegelz / zeta lèvent une erreur,
    et l'on vérifie que ses sorties sont identiques (empreintes SHA-256) à celles publiées.
"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROD = HERE / "producer"
FORBIDDEN = [r"zetazero", r"odlyzko", r"siegelz", r"riemannzeta", r"\bmp\.zeta\b", r"/data/", r"e176", r"e185",
             r"14\.13", r"21\.02", r"25\.01", r"30\.42", r"zeros1"]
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

    outs = ["minimal_closed_windows.csv", "inverse_results_cut28.json", "weighted_fit_cut28.json", "weighted_enclosure_cut28.json", "ghost_check_cut28.json"]
    before = {o: hashlib.sha256((HERE / "producer_out" / o).read_bytes()).hexdigest() for o in outs}
    guard = f"""
import builtins, io, os, sys
ALLOW = ({str(PROD)!r}, {str(HERE / 'producer_out')!r})
_open = builtins.open
def guarded(file, *a, **k):
    p = os.path.realpath(str(file))
    if not (p.startswith(ALLOW) or p.startswith('/usr') or p.startswith(os.path.expanduser('~/.local')) or '/site-packages/' in p or p.startswith('/proc') or p.startswith('/dev')):
        raise PermissionError('E342 garde : lecture interdite ' + p)
    return _open(file, *a, **k)
builtins.open = guarded
io.open = guarded
import mpmath
for name in ('zetazero', 'siegelz', 'zeta', 'siegeltheta', 'grampoint'):
    setattr(mpmath, name, lambda *a, **k: (_ for _ in ()).throw(RuntimeError('E342 garde : ' + name)))
sys.argv = ['x']
sys.path.insert(0, {str(PROD)!r})
import runpy
runpy.run_path({str(PROD / 'grammar_windows.py')!r}, run_name='__main__')
sys.argv = ['x', '28']
runpy.run_path({str(PROD / 'inverse_e342.py')!r}, run_name='__main__')
for f in ('weighted_fit_correction.py', 'weighted_enclosure.py', 'ghost_check.py'):
    sys.argv = ['x']
    runpy.run_path(str(__import__('pathlib').Path({str(PROD)!r}) / f), run_name='__main__')
"""
    r = subprocess.run([sys.executable, "-E", "-c", guard], capture_output=True, text=True, cwd="/tmp")
    check("guarded_rerun_exit", r.returncode == 0, f"code {r.returncode}" + (": " + r.stderr[-400:] if r.returncode else ""))
    after = {o: hashlib.sha256((HERE / "producer_out" / o).read_bytes()).hexdigest() for o in outs}
    same = all(before[o] == after[o] for o in outs)
    check("guarded_rerun_identical_outputs", same,
          "; ".join(f"{o}: {before[o][:12]}→{after[o][:12]}" for o in outs))
    imported = "mpmath" in open(PROD / "spectral_core.py").read() or "mpmath" in open(PROD / "inverse_e342.py").read()
    check("producer_does_not_use_mpmath", not imported, "le producteur n'importe pas mpmath")
    (HERE / "producer_out" / "noncircularity_log.json").write_text(json.dumps(dict(log=LOG, hashes=after), indent=1))


if __name__ == "__main__":
    main()
