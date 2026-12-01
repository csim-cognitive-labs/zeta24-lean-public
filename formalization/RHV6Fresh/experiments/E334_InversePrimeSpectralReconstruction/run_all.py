"""E334 - orchestration : controle de non-circularite (E334-I), reconstruction,
puis validation separee.  Ecrit results/journal.md (controles PASS/FAIL)."""
import hashlib
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)
sys.path.insert(0, HERE)

RECON_SOURCES = ["common.py", "reconstruct.py"]
FORBIDDEN = ["odlyzko", "zetazero", "zeta", "ζ"]
checks_I = []


def chk(cid, ok, detail):
    checks_I.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
    print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)


# E334-I1 : recherche textuelle dans les sources de la reconstruction
hits = []
hashes = {}
for fn in RECON_SOURCES:
    txt = open(os.path.join(HERE, fn), encoding="utf-8").read()
    hashes[fn] = hashlib.sha256(txt.encode()).hexdigest()
    for i, line in enumerate(txt.splitlines(), 1):
        for w in FORBIDDEN:
            if re.search(re.escape(w), line, re.IGNORECASE):
                hits.append(f"{fn}:{i}:{w}")
chk("I1", not hits, "aucune occurrence de odlyzko / zetazero / zeta / ζ dans common.py, reconstruct.py"
    + ("" if not hits else f" -- TROUVE : {hits}"))

# E334-I2 : fonctions analytiques interdites rendues inutilisables pendant la reconstruction
import mpmath  # noqa: E402
forbidden_attrs = [a for a in dir(mpmath) if "zeta" in a.lower()] + ["siegelz", "siegeltheta", "grampoint",
                                                                      "riemannr", "primezeta"]
saved = {}
called = []


def _trap(name):
    def f(*a, **k):
        called.append(name)
        raise RuntimeError(f"appel interdit : mpmath.{name}")
    return f


for a in forbidden_attrs:
    if hasattr(mpmath, a):
        saved[a] = getattr(mpmath, a)
        setattr(mpmath, a, _trap(a))

# E334-I3 : journal des fichiers ouverts pendant la reconstruction
opened = []


def hook(event, args):
    if event == "open" and args and isinstance(args[0], (str, bytes, os.PathLike)):
        opened.append(os.fsdecode(args[0]))


sys.addaudithook(hook)
recording = True

t0 = time.time()
import reconstruct  # noqa: E402,F401  (execute la reconstruction)
t_rec = time.time() - t0
recording = False
n_open = len(opened)
bad_open = [p for p in opened[:n_open] if "odlyzko" in p.lower() or os.sep + "data" + os.sep in p]
chk("I2", not called, f"aucune fonction mpmath interdite appelee ({len(saved)} piegees)")
chk("I3", not bad_open, f"aucun fichier de donnees ouvert pendant la reconstruction ({n_open} ouvertures, "
    f"{'aucune' if not bad_open else bad_open[:3]} interdite)")
for a, f in saved.items():
    setattr(mpmath, a, f)

summ = json.load(open(os.path.join(RES, "reconstruction_summary.json")))
chk("I4", "sha256_primes" in summ["inputs"], f"empreintes des entrees enregistrees : sha256(premiers<=1e8)="
    f"{summ['inputs']['sha256_primes'][:16]}...")

# Validation separee (seul module lisant les hauteurs publiees)
t1 = time.time()
import validate  # noqa: E402
vout, vchecks = validate.run()
t_val = time.time() - t1

rec_checks = json.load(open(os.path.join(RES, "checks_reconstruction.json")))
allc = checks_I + rec_checks + vchecks
npass = sum(c["status"] == "PASS" for c in allc)
nfail = sum(c["status"] == "FAIL" for c in allc)
with open(os.path.join(RES, "non_circularity.json"), "w") as f:
    json.dump({"source_sha256": hashes, "forbidden_hits": hits, "trapped_mpmath": sorted(saved),
               "trapped_called": called, "files_opened_during_reconstruction": sorted(set(opened[:n_open])),
               "inputs": summ["inputs"]}, f, indent=1)
with open(os.path.join(RES, "journal.md"), "w") as f:
    f.write("# E334 -- journal des controles\n\n")
    f.write(f"Duree : reconstruction {t_rec:.0f} s, validation {t_val:.0f} s.\n\n")
    f.write(f"**{npass} PASS, {nfail} FAIL** sur {len(allc)} controles.\n\n")
    f.write("| id | statut | detail |\n|---|---|---|\n")
    for c in allc:
        f.write(f"| {c['id']} | {c['status']} | {c['detail']} |\n")
print(f"\n{npass} PASS, {nfail} FAIL ; reconstruction {t_rec:.0f} s, validation {t_val:.0f} s")
