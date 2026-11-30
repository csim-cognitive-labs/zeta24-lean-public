"""E335 - orchestration : critères prédéclarés (empreinte), contrôles de non-circularité, reconstruction
(reconstruct_anchor puis reconstruct_regime), validation séparée (validate_anchor), puis rupture hypothétique
paramétrique (hypothetical_rupture).  Écrit results/journal.md et results/non_circularity.json."""
import hashlib
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
sys.path.insert(0, HERE)
CRIT = os.path.join(RES, "criteres_predeclares.json")
checks_I = []


def chk(cid, ok, detail):
    checks_I.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
    print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


# critères écrits avant exécution : empreinte enregistrée, vérifiée au début et à la fin
crit_hash_file = open(os.path.join(RES, "criteres_predeclares.sha256")).read().split()[0]
h0 = sha(CRIT)
chk("P0", h0 == crit_hash_file, f"critères prédéclarés inchangés depuis leur écriture (sha256 {h0[:16]}...)")

# NC1 : recherche textuelle dans les sources du producteur
RECON = ["common_e335.py", "reconstruct_anchor.py", "reconstruct_regime.py"]
FORBIDDEN = ["odlyzko", "zetazero", "zeta", "ζ", "siegel", "14.134", "21.022", "25.010", "e176", "e185"]
hits, hashes = [], {}
for fn in RECON:
    txt = open(os.path.join(HERE, fn), encoding="utf-8").read()
    hashes[fn] = hashlib.sha256(txt.encode()).hexdigest()
    for i, line in enumerate(txt.splitlines(), 1):
        for w in FORBIDDEN:
            if re.search(re.escape(w), line, re.IGNORECASE):
                hits.append(f"{fn}:{i}:{w}")
chk("NC1", not hits, f"aucune occurrence de {FORBIDDEN} dans {RECON}" + ("" if not hits else f" -- TROUVÉ : {hits}"))

# NC2 : pièges sur les fonctions analytiques de mpmath
import mpmath  # noqa: E402
forbidden_attrs = [a for a in dir(mpmath) if "zeta" in a.lower()] + ["siegelz", "siegeltheta", "grampoint",
                                                                      "riemannr", "primezeta"]
saved, called = {}, []


def _trap(name):
    def f(*a, **k):
        called.append(name)
        raise RuntimeError(f"appel interdit : mpmath.{name}")
    return f


for a in forbidden_attrs:
    if hasattr(mpmath, a):
        saved[a] = getattr(mpmath, a)
        setattr(mpmath, a, _trap(a))

# NC3 : journal des fichiers ouverts pendant la reconstruction
opened = []
state = {"rec": True}


def hook(event, args):
    if state["rec"] and event == "open" and args and isinstance(args[0], (str, bytes, os.PathLike)):
        opened.append(os.path.abspath(os.fsdecode(args[0])))


sys.addaudithook(hook)
t0 = time.time()
import reconstruct_anchor  # noqa: E402,F401
import reconstruct_regime  # noqa: E402,F401
t_rec = time.time() - t0
state["rec"] = False
EXP = os.path.dirname(HERE)
bad = [p for p in opened if p.startswith(os.path.join(EXP, "data")) or "odlyzko" in p.lower()
       or p == os.path.abspath(CRIT)
       or (p.startswith(EXP + os.sep) and not p.startswith(HERE + os.sep))]
chk("NC2", not called, f"aucune fonction mpmath piégée appelée ({len(saved)} piégées : {sorted(saved)})")
chk("NC3", not bad, f"{len(set(opened))} fichiers ouverts pendant la reconstruction ; interdits ouverts : "
    f"{'aucun' if not bad else bad[:3]}")
for a, f in saved.items():
    setattr(mpmath, a, f)
summ = json.load(open(os.path.join(RES, "reconstruction_summary.json")))
chk("NC4", "sha256_primes" in summ["inputs"], f"empreintes : sha256(premiers <= 1e8) = {summ['inputs']['sha256_primes'][:16]}..., "
    f"sha256(atomes) = {summ['inputs']['sha256_atoms'][:16]}...")
with open(os.path.join(RES, "non_circularity.json"), "w") as f:
    json.dump({"source_sha256": hashes, "forbidden_words": FORBIDDEN, "forbidden_hits": hits,
               "trapped_mpmath": sorted(saved), "trapped_called": called,
               "files_opened_during_reconstruction": sorted(set(opened)), "forbidden_opened": bad,
               "inputs": summ["inputs"], "criteria_sha256": h0}, f, indent=1)

# validation séparée, puis partie hypothétique
t1 = time.time()
import validate_anchor  # noqa: E402
_, vchecks = validate_anchor.run()
import hypothetical_rupture  # noqa: E402
_, hchecks = hypothetical_rupture.run()
t_val = time.time() - t1
chk("P1", sha(CRIT) == h0, "critères prédéclarés inchangés en fin d'exécution")

rec_checks = json.load(open(os.path.join(RES, "checks_reconstruction.json")))
groups = [("Contrôles préalables et non-circularité", checks_I), ("Reconstruction (producteur, premiers seuls)", rec_checks),
          ("Validation (hauteurs publiées, E176, E185)", vchecks),
          ("Rupture hypothétique, paramétrique (jamais un zéro)", hchecks)]
allc = [c for _, g in groups for c in g]
npass = sum(c["status"] == "PASS" for c in allc)
nfail = sum(c["status"] == "FAIL" for c in allc)
with open(os.path.join(RES, "journal.md"), "w") as f:
    f.write("# E335 — journal des contrôles\n\n")
    f.write(f"Durée : reconstruction {t_rec:.0f} s, validation et partie hypothétique {t_val:.0f} s.\n\n")
    f.write(f"**{npass} PASS, {nfail} FAIL** sur {len(allc)} contrôles. Les échecs sont conservés.\n\n")
    for name, g in groups:
        f.write(f"## {name}\n\n| id | statut | détail |\n|---|---|---|\n")
        for c in g:
            f.write(f"| {c['id']} | {c['status']} | {c['detail'].replace('|', '/')} |\n")
        f.write("\n")
print(f"\n{npass} PASS, {nfail} FAIL ; reconstruction {t_rec:.0f} s, validation + hypothétique {t_val:.0f} s")
