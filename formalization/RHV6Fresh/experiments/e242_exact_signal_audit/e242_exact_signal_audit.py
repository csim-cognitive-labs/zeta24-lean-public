#!/usr/bin/env python3
"""E242 — audit radial total : signal exact x^ρ/ρ contre représentations normalisées (2026-10-13).

Trois représentations (Lean : Terminal/ExactSignalArchitecture.lean) :
  E_ρ(t) = e^{ρt}/ρ (exact, = zeroTerm), R_ρ(t) = e^{−t/2}E_ρ(t), U_ρ(t) = e^{(d+iT)t} (complexMode d'E224–E241).
Parties :
  A. inventaire statique Lean (identifiants listés par la mission) ;
  B. inventaire des scripts d'expérience (marqueurs de normalisation) ;
  C. recalculs exacts : contacts et inversion, courants, rapport, courant croisé, paire miroir, interférence ;
  D. quatre scénarios (ON→ON, ON→OFF bas, ON→OFF haut avec miroir bas, fibre mixte) et combinaison 4.4 ;
  E. figures (géométrie exacte des trois premières Tours, champ de comptage autour de li, interférences, ON/OFF miroir).
Les arrivées hors ligne sont HYPOTHÉTIQUES (jamais des zéros de ζ).
"""
import os, re, sys, csv, time, glob
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); EXP = os.path.dirname(HERE); ROOT = os.path.dirname(EXP)
sys.path.insert(0, EXP)
from e231_e238_common import TS, PAL, Log, save, ei, vonmangoldt_upto, primes_upto

T0 = time.time(); OUT = HERE; L = Log()


def E(beta, T, t):
    rho = beta + 1j * T
    return np.exp(rho * t) / rho


def U(beta, T, t):
    return np.exp((beta - .5 + 1j * T) * t)


def theta(beta, T):
    return np.arctan(T / beta)


def contacts(beta, T, ks):
    return np.exp((theta(beta, T) + ks * np.pi) / T)


def J_exact(beta, T, t):
    return T * np.exp(2 * beta * t) / (beta ** 2 + T ** 2)


def W_exact(b1, T1, b2, T2, t):
    dphi = (T2 - T1) * t + theta(b1, T1) - theta(b2, T2)
    A = np.exp((b1 + b2) * t) / (np.hypot(b1, T1) * np.hypot(b2, T2))
    return A * (T2 * np.cos(dphi) + b2 * np.sin(dphi))


def W_unit(b1, T1, b2, T2, t):
    d1, d2 = b1 - .5, b2 - .5
    return np.exp((d1 + d2) * t) * (T2 * np.cos((T2 - T1) * t) + d2 * np.sin((T2 - T1) * t))


T1, T2, T3 = TS[:3]

# ---------------------------------------------------------------- A. inventaire statique Lean
IDS = {
    "complexMode":       ("unitaire", "oui (e^{dt})", "non", "supprimé", "rapports entre Tours : facteur constant perdu, phase θ perdue"),
    "harmonicMode":      ("unitaire réel", "oui (e^{dt})", "paramètre φ libre", "supprimé", "φ non lié à (β,T) dans la définition"),
    "harmonicEnergy":    ("unitaire", "oui", "φ libre", "supprimé", "E' = 2dE vraie pour tout (d,T,φ)"),
    "harmonicCurrent":   ("unitaire", "oui (e^{2dt})", "non", "supprimé", "multiple réel positif du courant exact : test deux points inchangé"),
    "crossCurrent":      ("unitaire", "oui", "non (θ₁ − θ₂ perdu)", "supprimé", "rotation complexe 1/ρ̄₁ perdue : zéros et maxima déplacés"),
    "currentRatio":      ("unitaire", "oui", "sans objet", "supprimé (constante)", "constante (T₂‖ρ₁‖²)/(T₁‖ρ₂‖²) perdue, caractérisations inchangées"),
    "reducedCurrent":    ("unitaire", "oui", "sans objet", "supprimé", "= ‖U‖²"),
    "collectiveCurrent": ("unitaire", "oui", "non", "supprimé", "partie croisée miroir aveugle (artefact, corrigé)"),
    "zeroTerm":          ("exact", "oui", "oui (θ)", "conservé", "aucune perte"),
    "energyRatio":       ("exact (normes)", "oui", "sans objet", "conservé (‖ρ‖)", "aucune perte"),
    "towerPosition":     ("exact (phase)", "non", "oui (θ)", "conservé (arg ρ)", "aucune perte"),
}
rows = []
for f in sorted(glob.glob(os.path.join(ROOT, "RHV6Fresh", "**", "*.lean"), recursive=True)):
    rel = os.path.relpath(f, ROOT)
    for i, line in enumerate(open(f, encoding="utf-8"), 1):
        for ident in IDS:
            if re.search(r"(?<![A-Za-z_])" + ident + r"(?![A-Za-z_'])", line):
                kind = "définition" if re.search(r"\bdef\s+" + ident + r"\b", line) else (
                    "énoncé" if re.match(r"\s*(theorem|lemma)\b", line) else "usage")
                rows.append(dict(fichier=rel, ligne=i, identifiant=ident, nature=kind, signal=IDS[ident][0],
                                 beta_amplitude=IDS[ident][1], beta_phase=IDS[ident][2], coeff_1_sur_rho=IDS[ident][3],
                                 consequence=IDS[ident][4]))
with open(os.path.join(OUT, "e242_lean_inventory.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)
files_unit = sorted({r["fichier"] for r in rows if r["signal"].startswith("unitaire")})
files_exact = sorted({r["fichier"] for r in rows if r["signal"].startswith("exact")})
L.check("A — inventaire Lean : occurrences des onze identifiants relevées", len(rows) > 100,
        f"{len(rows)} occurrences ; fichiers à signal unitaire : {len(files_unit)} ; fichiers à signal exact : {len(files_exact)}")
L.note("fichiers à signal unitaire : " + ", ".join(os.path.basename(f) for f in files_unit))

# ---------------------------------------------------------------- B. inventaire des scripts d'expérience
MARK_EXACT = re.compile(r"/\s*rho\b|/\s*\(rho|\*\*\s*rho\s*/|power\([^)]*rho\)\s*/|arctan\(\s*T\s*/\s*b|arctan\(T\s*/\s*beta|zeroTerm|/\s*\(?beta\s*\+\s*1j")
MARK_UNIT = re.compile(r"exp\(\s*\(?\s*d\w*\s*\+\s*1j|complexMode|e\^\{dt|exp\(d\s*\*\s*t\)|harmonic")
MARK_ZERO = re.compile(r"odlyzko|zeros|rho|gamma|\bTS\b")
srows = []
for f in sorted(glob.glob(os.path.join(EXP, "**", "*.py"), recursive=True)):
    if "__pycache__" in f or f.endswith("e242_exact_signal_audit.py"):
        continue
    txt = open(f, encoding="utf-8", errors="replace").read()
    m = re.search(r"e(\d{3}[a-z]?)", os.path.basename(f)) or re.search(r"e(\d{3}[a-z]?)", f)
    ex, un, zr = bool(MARK_EXACT.search(txt)), bool(MARK_UNIT.search(txt)), bool(MARK_ZERO.search(txt))
    cls = "EXACT+UNIT" if ex and un else "EXACT" if ex else "UNIT" if un else "ZERO_SANS_TERME" if zr else "SANS_ZERO"
    srows.append(dict(script=os.path.relpath(f, EXP), experience=("E" + m.group(1).upper()) if m else "", classe=cls))
with open(os.path.join(OUT, "e242_script_inventory.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(srows[0])); wr.writeheader(); wr.writerows(srows)
from collections import Counter
cnt = Counter(r["classe"] for r in srows)
L.check("B — inventaire des scripts : chaque script classé par marqueurs (exact / unitaire / mixte / sans terme)",
        len(srows) > 150, ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())))
unit_scripts = [r["script"] for r in srows if "UNIT" in r["classe"]]
L.note("scripts à marqueur unitaire (revue manuelle, EXPERIMENTS_RADIAL_CORRECTION_INDEX.md) : " + ", ".join(unit_scripts))

# ---------------------------------------------------------------- C. recalculs exacts
rng = np.random.default_rng(242)
# C1 forme polaire, module, Re, Im
err = 0
for _ in range(500):
    b, T, t = rng.uniform(.05, .95), rng.uniform(1, 500), rng.uniform(-2, 10)
    v = E(b, T, t); a = np.exp(b * t) / np.hypot(b, T)
    err = max(err, abs(abs(v) - a) / a, abs(v.real - a * np.cos(T * t - theta(b, T))) / a,
              abs(v.imag - a * np.sin(T * t - theta(b, T))) / a)
L.check("C1 — |F| = x^β/|ρ|, Re = (x^β/|ρ|)cos(T log x − θ), Im = (x^β/|ρ|)sin(T log x − θ) (500 tirages)", err < 1e-9, f"{err:.1e}")
# C2 conversions
err = max(abs(E(b, T, t) - np.exp(t / 2) / (b + 1j * T) * U(b, T, t)) / abs(E(b, T, t))
          for b, T, t in rng.uniform([.05, 1, -2], [.95, 300, 8], (200, 3)))
L.check("C2 — E = (e^{t/2}/ρ)·U, R = U/ρ, U = ρR", err < 1e-12, f"{err:.1e}")
# C3 contacts absolus et inversion ; mode unitaire : annulations en kπ/T, aveugles à β
ks = np.arange(0, 4)
inv = []
for T in (T1, T2, T3):
    C = contacts(.5, T, ks)
    Tr = np.pi / np.log(C[1] / C[0]); br = Tr / np.tan(Tr * np.log(C[0]))
    inv.append((T, Tr, br))
L.check("C3 — contacts absolus des trois premiers zéros : inversion T = π/log(C₁/C₀), β = T/tan(T log C₀)",
        all(abs(Tr - T) < 1e-9 and abs(br - .5) < 1e-8 for T, Tr, br in inv),
        "; ".join(f"T={T:.4f} → ({br:.10f}, {Tr:.6f})" for T, Tr, br in inv))
zu = {b: np.pi * ks / T1 for b in (.5, .3, .1)}
L.check("C3' — annulations de Im U : kπ/T pour toute β (phase initiale θ perdue), alors que les contacts exacts bougent",
        all(np.allclose(zu[b], zu[.5]) for b in zu) and abs(np.log(contacts(.3, T1, 0) / contacts(.5, T1, 0))) > 1e-4,
        f"décalage log des contacts exacts β=0,3 contre 0,5 à T₁ : {np.log(contacts(.3, T1, 0) / contacts(.5, T1, 0)):.3e}")
# C4 courants : exact = multiple réel positif du courant unitaire ; test deux points inchangé
err = 0
for _ in range(300):
    b, T, t = rng.uniform(.05, .95), rng.uniform(1, 500), rng.uniform(-2, 10)
    h = 1e-6
    dE = (E(b, T, t + h) - E(b, T, t - h)) / (2 * h)
    Jn = np.imag(np.conj(E(b, T, t)) * dE)
    err = max(err, abs(Jn - J_exact(b, T, t)) / J_exact(b, T, t))
L.check("C4 — J_exact = Im(Ē E') = T e^{2βt}/(β² + T²) (dérivée numérique)", err < 1e-6, f"{err:.1e}")
var_rows = []
for j in (0, 9, 99, 299):
    Te, Tl = TS[j], TS[j + 1]
    Ce = contacts(.5, Te, np.array([0, 1]))
    for d in (.01, .1, .25, .4):
        bl = .5 - d
        Qx = J_exact(bl, Tl, np.log(Ce)) / J_exact(.5, Te, np.log(Ce))
        Qu = np.exp(2 * (bl - .5) * np.log(Ce))
        var_rows.append(dict(j=j + 1, d=d, var_exact=abs(Qx[1] / Qx[0] - 1), var_unit=abs(Qu[1] / Qu[0] - 1),
                             const=Qx[0] / Qu[0], pred=(Tl * (.25 + Te ** 2)) / (Te * (bl ** 2 + Tl ** 2))))
L.check("C4' — E240 recalculé au signal exact : variation relative du rapport entre deux contacts IDENTIQUE au cas unitaire "
        "(1 − e^{−2dπ/T_e}) ; seule une constante (T_l‖ρ_e‖²)/(T_e‖ρ_l‖²) apparaît",
        all(abs(r["var_exact"] - r["var_unit"]) < 1e-12 and abs(r["const"] / r["pred"] - 1) < 1e-12 for r in var_rows),
        f"constante ∈ [{min(r['const'] for r in var_rows):.6f}, {max(r['const'] for r in var_rows):.6f}]")
# C5 courant croisé exact
err = 0
for _ in range(300):
    b1, b2 = rng.uniform(.05, .95, 2); Ta, Tb = rng.uniform(1, 300, 2); t = rng.uniform(-2, 8)
    h = 1e-6
    dE2 = (E(b2, Tb, t + h) - E(b2, Tb, t - h)) / (2 * h)
    Wn = np.imag(np.conj(E(b1, Ta, t)) * dE2)
    ref = W_exact(b1, Ta, b2, Tb, t)
    err = max(err, abs(Wn - ref) / (np.exp((b1 + b2) * t) * Tb / (np.hypot(b1, Ta) * np.hypot(b2, Tb))))
L.check("C5 — W₁₂ = e^{(β₁+β₂)t}/(|ρ₁||ρ₂|)·[T₂cos ΔΦ + β₂ sin ΔΦ], ΔΦ = (T₂−T₁)t + θ₁ − θ₂ (coefficient β₂ + iT₂)",
        err < 1e-6, f"{err:.1e}")
# déplacement des annulations du courant croisé ON→ON (zéros 1→2)
tt = np.linspace(0, np.log(1e4), 200001)
def zeros_of(y):
    s = np.nonzero(np.sign(y[:-1]) != np.sign(y[1:]))[0]; return tt[s]
zx, zu_ = zeros_of(W_exact(.5, T1, .5, T2, tt)), zeros_of(W_unit(.5, T1, .5, T2, tt))
dT = T2 - T1
kx = np.arange(1, 200); px = (kx * np.pi - theta(.5, T1)) / dT; px = px[(px > tt[0]) & (px < tt[-1])]
pu = (np.arange(0, 200) * np.pi + np.pi / 2) / dT; pu = pu[(pu > tt[0]) & (pu < tt[-1])]
n = min(len(zx), len(px)); m = min(len(zu_), len(pu))
L.check("C5' — annulations du courant croisé exact ON→ON (zéros 1→2) en t = (kπ − θ₁)/(T₂ − T₁) (phase de Ē₁·ρ₂E₂ = ΔT t + θ₁) ; "
        "mode unitaire en t = (k + 1/2)π/(T₂ − T₁) : décalage (π/2 − θ₁)/(T₂ − T₁) = arctan(β₁/T₁)/(T₂ − T₁), dépendant de β₁",
        n > 5 and np.max(np.abs(zx[:n] - px[:n])) < 1e-4 and np.max(np.abs(zu_[:m] - pu[:m])) < 1e-4,
        f"{n} annulations exactes, écart max {np.max(np.abs(zx[:n] - px[:n])):.1e} ; décalage (π/2 − θ₁)/ΔT = {(np.pi/2 - theta(.5, T1)) / dT:.5f} en t = log x")
# C6 paire miroir : partie croisée exacte contre double ON
mir = []
for d in (.05, .1, .2, .3, .4):
    for T in (T1, TS[9], TS[99]):
        bp, bm = .5 + d, .5 - d
        t = 1.7
        sym = W_exact(bp, T, bm, T, t) + W_exact(bm, T, bp, T, t)
        dbl = 2 * J_exact(.5, T, t)
        symu = W_unit(bp, T, bm, T, t) + W_unit(bm, T, bp, T, t)
        mir.append(dict(d=d, T=T, rel_exact=sym / dbl - 1, unit_minus_2T=symu - 2 * T,
                        closed=T * np.exp(t) * (1 / (bp ** 2 + T ** 2) + 1 / (bm ** 2 + T ** 2)) / dbl - 1))
L.check("C6 — paire miroir de même hauteur : partie croisée unitaire = 2T pour toute d (aveugle), partie croisée EXACTE "
        "< double ON dès d ≠ 0 (exact_mirror_cross_lt_double), écart d'ordre d²",
        all(abs(r["unit_minus_2T"]) < 1e-9 and r["rel_exact"] < 0 and abs(r["rel_exact"] - r["closed"]) < 1e-12 for r in mir),
        "écart relatif (T₁) : " + ", ".join(f"d={r['d']}: {r['rel_exact']:.2e}" for r in mir if r["T"] == T1))
L.note("C6 : l'écart est pair en d, d'ordre d²/T², et porte sur une configuration HYPOTHÉTIQUE : détecteur, pas contrainte")
# C7 interférence exacte
err = 0
for _ in range(300):
    b1, b2 = rng.uniform(.05, .95, 2); Ta, Tb = rng.uniform(1, 300, 2); t = rng.uniform(-2, 8)
    F = E(b1, Ta, t) + E(b2, Tb, t)
    dphi = (Tb - Ta) * t + theta(b1, Ta) - theta(b2, Tb)
    ref = (np.exp(2 * b1 * t) / (b1 ** 2 + Ta ** 2) + np.exp(2 * b2 * t) / (b2 ** 2 + Tb ** 2)
           + 2 * np.exp((b1 + b2) * t) / (np.hypot(b1, Ta) * np.hypot(b2, Tb)) * np.cos(dphi))
    err = max(err, abs(abs(F) ** 2 - ref) / ref)
L.check("C7 — |F₁ + F₂|² exact avec déphasage θ₁ − θ₂", err < 1e-9, f"{err:.1e}")
# C8 information : sensibilité en β du log-module, part apportée par 1/ρ
sens = []
for T in (T1, TS[99], TS[4999]):
    for x in (2., 1e3, 1e6):
        t = np.log(x); extra = .5 / (.25 + T ** 2)
        sens.append(dict(T=T, x=x, d_logF_dbeta=t - extra, unit=t, rel_extra=extra / t))
L.check("C8 — sensibilité ∂log|F|/∂β = log x − β/|ρ|² : la part portée par 1/ρ est ≤ 1,1·10⁻² de celle de l'exposant (x ≥ 2)",
        max(r["rel_extra"] for r in sens) < 1.2e-2, f"max {max(r['rel_extra'] for r in sens):.2e} (T₁, x = 2)")

# ---------------------------------------------------------------- D. scénarios et combinaison 4.4
def window_ok(beta, T):
    lam = contacts(beta, T, 0) / contacts(.5, T, 0)
    return 1 - 1e-15 <= lam < np.exp(1 / (2 * T ** 2))
scen = []
for j in (0, 9, 99):
    Te, Tl = TS[j], TS[j + 1]
    for name, members in (("ON→ON", [(.5, Tl)]), ("ON→OFF bas", [(.3, Tl)]),
                          ("ON→OFF haut (miroir bas)", [(.7, Tl), (.3, Tl)]),
                          ("fibre mixte", [(.5, Tl), (.3, Tl), (.7, Tl)])):
        arrival = min(members)          # arrivée = membre de partie réelle minimale de sa fibre
        b, T = arrival
        win = window_ok(b, T) if b <= .5 else None
        x = 1e3
        ident = abs(abs(E(b, T, np.log(x))) / abs(E(.5, Te, np.log(x)))
                    - x ** (b - .5) * np.hypot(.5, Te) / np.hypot(b, T)) < 1e-12
        tw = np.log(contacts(.5, Te, np.array([0, 1])))
        Q = J_exact(b, T, tw) / J_exact(.5, Te, tw)
        scen.append(dict(j=j + 1, scenario=name, arrivee_beta=b, fenetre_contacts=win, raccord_identite=ident,
                         courant_deux_points_egal=abs(Q[1] / Q[0] - 1) < 1e-12))
L.check("D — quatre scénarios : l'arrivée est le membre minimal de sa fibre ; fenêtre des contacts tenue, identité du raccord "
        "tenue dans TOUS les cas ; seul le test deux points (⟺ but) sépare ON",
        all(r["raccord_identite"] and (r["fenetre_contacts"] in (True, None)) for r in scen)
        and all(r["courant_deux_points_egal"] == (r["arrivee_beta"] == .5) for r in scen),
        f"{len(scen)} cas ; arrivée bas dans les scénarios OFF")
# 4.4 : contacts absolus + premier partagé + 1/ρ + deux écarts : balayage de β_l
P = primes_upto(20000)
viol = 0; tested = 0
for j in range(0, 300, 7):
    Te, Tl = TS[j], TS[j + 1]
    n = j + 1; M = P[n]; p, q, r = P[n - 1], P[n], P[n + 1]
    for bl in np.linspace(.02, .5, 25):
        tested += 1
        ok = window_ok(bl, Tl)
        lhs = abs(E(bl, Tl, np.log(M))) / abs(E(.5, Te, np.log(M)))
        ok &= abs(lhs - M ** (bl - .5) * np.hypot(.5, Te) / np.hypot(bl, Tl)) < 1e-9 * lhs
        ok &= (q - p) >= 1 and (r - q) >= 1 and np.log(q * q / (p * r)) != 0
        ok &= np.isfinite(Tl / np.tan(Tl * np.log(contacts(bl, Tl, 0))))
        viol += not ok
L.check("4.4 — combinaison contacts absolus + premier partagé M + coefficients 1/ρ + deux écarts : aucune relation violée pour "
        "β_l ∈ [0,02 ; 0,5] (toutes sont des fonctions de (β_l, T_l) qui existent pour toute β_l)",
        viol == 0, f"{tested} cas, {viol} violation")

# ---------------------------------------------------------------- E. figures
plt.rcParams.update({"font.size": 9})
# E1 géométrie exacte des trois premières Tours
fig, ax = plt.subplots(3, 1, figsize=(12, 9), sharex=True)
x = np.linspace(1.0, 60, 6000)
for i, (T, c) in enumerate(zip((T1, T2, T3), PAL)):
    v = E(.5, T, np.log(x)); a = np.sqrt(x) / np.hypot(.5, T)
    ax[i].plot(x, v.real, color=c, lw=1.2, label=f"Re x^ρ/ρ, ρ = 1/2 + i·{T:.4f}")
    ax[i].plot(x, a, color=c, lw=.8, ls="--", label="± x^β/|ρ|"); ax[i].plot(x, -a, color=c, lw=.8, ls="--")
    C = contacts(.5, T, np.arange(0, 12)); C = C[C <= 60]
    for k, ck in enumerate(C):
        ax[i].axvline(ck, color="#999", lw=.5, ls=":")
        if ck > 6:
            ax[i].text(ck, a.max() * 1.02, f"C{k}", fontsize=6, ha="center", color="#555")
    pr = P[P <= 60]
    ax[i].plot(pr, np.zeros_like(pr), "|", color="#333", ms=8, label="premiers")
    ax[i].set_ylabel("contribution (axe x réel)"); ax[i].legend(fontsize=7, loc="upper left"); ax[i].grid(alpha=.2)
    ax[i].set_title(f"Tour {i + 1} : contacts C_k = exp((arctan(T/β) + kπ)/T), cellules [C_k, C_{{k+1}}], amplitude exacte", fontsize=8)
ax[2].set_xlabel("x (abscisse positive)")
fig.suptitle("E242 — géométrie exacte des trois premières Tours (β = 1/2 certifié, contacts produits par (β, T) seuls)")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e242_fig1_geometrie_exacte.{ext}"), dpi=120)
plt.close(fig)

# E2 champ de comptage autour de li (canal J), trois premiers zéros ajoutés successivement
from scipy.special import expi
xs = np.linspace(2.0, 100, 4000)
lam = vonmangoldt_upto(100)
def J0(x):          # J(x) = Σ_{p^k ≤ x} 1/k, convention de demi-saut ignorée hors des sauts
    n = np.arange(2, int(x) + 1); w = lam[n] / np.log(n); return w.sum()
J0v = np.array([J0(v) for v in xs])
pi_v = np.array([np.sum(P <= v) for v in xs])
bg = expi(np.log(xs)) - np.log(2)                 # li(x) − log 2 (l'intégrale ∫_x^∞ dt/(t(t²−1)log t) < 0,15 omise, annoncée)
parts = [bg]
for T in (T1, T2, T3):
    parts.append(parts[-1] + (-2 * np.real(ei((.5 + 1j * T) * np.log(xs)))))
fig, ax = plt.subplots(2, 1, figsize=(12, 8), sharex=True)
ax[0].step(xs, J0v, where="post", color="#111", lw=1.2, label="J(x) exact = Σ_{p^k ≤ x} 1/k")
ax[0].step(xs, pi_v, where="post", color="#888", lw=.9, ls="--", label="π(x) exact (canal distinct de J)")
labels = ["fond li(x) − log 2", "+ zéro 1", "+ zéros 1, 2", "+ zéros 1, 2, 3"]
for k, (y, c) in enumerate(zip(parts, ["#5a5a5a"] + PAL[:3])):
    ax[0].plot(xs, y, color=c, lw=1.0, label=labels[k])
ax[0].set_ylabel("valeur de comptage"); ax[0].legend(fontsize=7); ax[0].grid(alpha=.2)
ax[0].set_title("Canal J : fond li et contributions −2 Re li(x^ρ) = −2 Re Ei(ρ log x) (jamais x^ρ/ρ ajouté à li)", fontsize=9)
ax[1].plot(xs, J0v - parts[-1], color=PAL[3], lw=1, label="complément des zéros omis + troncature (J − fond − 3 zéros)")
ax[1].plot(xs, J0v - parts[0], color="#5a5a5a", lw=.8, label="J − fond")
ax[1].set_xlabel("x"); ax[1].set_ylabel("écart"); ax[1].legend(fontsize=7); ax[1].grid(alpha=.2)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e242_fig2_champ_li.{ext}"), dpi=120)
plt.close(fig)
rms = [np.sqrt(np.mean((J0v - y) ** 2)) for y in parts]
L.check("E2 — canal J : ajouter les zéros 1, 2, 3 par −2 Re Ei(ρ log x) réduit l'écart RMS au comptage exact sur [2, 100]",
        rms[3] < rms[0], " → ".join(f"{v:.3f}" for v in rms))

# E3 interférences : unitaire contre exact (zéros 1 et 2)
t = np.linspace(0, np.log(200), 4000); xx = np.exp(t)
Fx = E(.5, T1, t) + E(.5, T2, t); Fu = U(.5, T1, t) + U(.5, T2, t)
fig, ax = plt.subplots(3, 2, figsize=(13, 10), sharex=True)
ax[0, 0].plot(xx, np.abs(Fx) / np.sqrt(xx), color=PAL[0], label="|F₁ + F₂|/√x (exact)")
ax[0, 0].plot(xx, np.abs(Fu) / max(np.abs(Fu)) * max(np.abs(Fx) / np.sqrt(xx)), color=PAL[1], ls="--", label="|U₁ + U₂| (unitaire, recalé)")
ax[0, 0].set_title("amplitude"); ax[0, 1].plot(xx, np.angle(Fx), color=PAL[0], lw=.8, label="arg exact")
ax[0, 1].plot(xx, np.angle(Fu), color=PAL[1], lw=.8, ls="--", label="arg unitaire"); ax[0, 1].set_title("phase")
ax[1, 0].plot(xx, Fx.real / np.sqrt(xx), color=PAL[0], label="Re exact /√x"); ax[1, 0].plot(xx, Fu.real / 10, color=PAL[1], ls="--", label="Re unitaire /10")
ax[1, 0].set_title("partie réelle"); ax[1, 1].plot(xx, Fx.imag / np.sqrt(xx), color=PAL[0], label="Im exact /√x")
ax[1, 1].plot(xx, Fu.imag / 10, color=PAL[1], ls="--", label="Im unitaire /10"); ax[1, 1].set_title("partie imaginaire")
ax[2, 0].plot(xx, W_exact(.5, T1, .5, T2, t) / xx, color=PAL[0], label="W₁₂ exact /x")
ax[2, 0].plot(xx, W_unit(.5, T1, .5, T2, t) / (np.hypot(.5, T1) * np.hypot(.5, T2)), color=PAL[1], ls="--", label="W₁₂ unitaire /(|ρ₁||ρ₂|)")
ax[2, 0].set_title("courant croisé : annulations déplacées de arctan(β₁/T₁)/(T₂−T₁) (petit)")
ax[2, 1].plot(xx, (J_exact(.5, T1, t) + J_exact(.5, T2, t)) / xx, color=PAL[0], label="J₁ + J₂ exact /x")
ax[2, 1].plot(xx, (T1 / (.25 + T1 ** 2) + T2 / (.25 + T2 ** 2)) * np.ones_like(xx), color=PAL[1], ls="--", label="unitaire × T/|ρ|² (identique)")
ax[2, 1].set_title("courants individuels : multiple réel, aucune perte")
for a in ax.flat:
    a.set_xscale("log"); a.legend(fontsize=7); a.grid(alpha=.2)
for a in ax[2]:
    a.set_xlabel("x")
fig.suptitle("E242 — interférences des Tours 1 et 2 : signal exact x^ρ/ρ contre mode unitaire e^{(d+iT)t}")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e242_fig3_interferences.{ext}"), dpi=120)
plt.close(fig)

# E4 ON/OFF miroir à la hauteur T₁
fig, ax = plt.subplots(2, 2, figsize=(13, 8))
xg = np.linspace(1.0, 1e3, 20000); tg = np.log(xg)
for d, c in zip((0, .1, .25), PAL):
    if d == 0:
        y = -2 * np.real(E(.5, T1, tg)); ax[0, 0].plot(xg, y / np.sqrt(xg), color=c, lw=1, label="double ON (×2 contribution ON)")
        ax[0, 0].plot(xg, 2 * y / np.sqrt(xg), color=c, lw=.6, alpha=.4)
    else:
        y = -2 * np.real(E(.5 + d, T1, tg)) - 2 * np.real(E(.5 - d, T1, tg))
        ax[0, 0].plot(xg, y / np.sqrt(xg), color=c, lw=1, label=f"paire ρ± = 1/2 ± {d} + iT₁ (avec conjugués)")
    ax[0, 1].plot(xg, (np.abs(E(.5 + d, T1, tg)) + np.abs(E(.5 - d, T1, tg))) / np.sqrt(xg), color=c, label=f"amplitude |F₊| + |F₋|, d = {d}")
ax[0, 0].set_xscale("log"); ax[0, 0].set_title("contributions de Chebyshev / √x"); ax[0, 0].legend(fontsize=7)
ax[0, 1].set_xscale("log"); ax[0, 1].set_title("amplitudes / √x (cosh(d log x)·2/|ρ|)"); ax[0, 1].legend(fontsize=7)
ds = np.linspace(0, .45, 200)
ax[1, 0].plot(ds, [np.arctan(T1 / (.5 + d)) - np.arctan(T1 / (.5 - d)) for d in ds], color=PAL[0], label="θ₊ − θ₋ (rad)")
ax[1, 0].set_xlabel("d"); ax[1, 0].set_title("déphasage initial de la paire (porté par 1/ρ)"); ax[1, 0].legend(fontsize=7)
for T, c in zip((T1, TS[9], TS[99]), PAL):
    rel = [(T * (1 / ((.5 + d) ** 2 + T ** 2) + 1 / ((.5 - d) ** 2 + T ** 2))) / (2 * T / (.25 + T ** 2)) - 1 for d in ds]
    ax[1, 1].plot(ds, rel, color=c, label=f"T = {T:.2f}")
ax[1, 1].axhline(0, color="#999", lw=.6)
ax[1, 1].set_xlabel("d"); ax[1, 1].set_title("partie croisée exacte / double ON − 1 (unitaire : 0 pour toute d)")
ax[1, 1].legend(fontsize=7)
for a in ax.flat:
    a.grid(alpha=.2)
fig.suptitle("E242 — ON contre paire miroir hypothétique à la hauteur T₁ : différences conservées (paires en d), détecteurs")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e242_fig4_on_off_miroir.{ext}"), dpi=120)
plt.close(fig)

for nm, data in (("e242_current_ratio_exact.csv", var_rows), ("e242_mirror_cross.csv", mir),
                 ("e242_scenarios.csv", scen), ("e242_sensitivity.csv", sens)):
    with open(os.path.join(OUT, nm), "w", newline="") as fh:
        wr = csv.DictWriter(fh, fieldnames=list(data[0])); wr.writeheader(); wr.writerows(data)
save(OUT, "e242", L, dict(lean_occurrences=len(rows), scripts=len(srows), script_classes=dict(cnt), combinations_44=tested,
                          violations_44=viol, verdict="RADIAL_INFORMATION_PRESERVED=PASS (constantes 1/ρ restaurées) ; "
                          "INDEPENDENT_CLOSURE_CONSTRAINT=NOT_PROVED"), T0)
