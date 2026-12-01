#!/usr/bin/env python3
"""E218 — domination des Tours ON et croisement d'une Tour OFF hypothétique (mission E218–E223, 2026-10-13).

Objet : A_rho(x) = x^beta / |rho| (module du terme brut u_rho(x) = x^rho/rho ; Lean norm_zeroTerm_eq).
Données : 5000 premiers zéros publiés (Odlyzko), ON ; les trois premiers sont démontrés ON dans Lean (coupures 15/22/28),
les 300 premiers certifiés hors Lean sous 543,09 (E174, Arb), les autres numériques. Profils OFF : HYPOTHÉTIQUES, jamais des
zéros de zeta, étiquetés « hyp » partout : membre haut 1/2 + d + iT, membre bas 1/2 − d + iT (quartet complet par conjugaison :
le module ne dépend pas du signe de T).

Formules exactes (Lean) :
  * ON, T_n < T_{n+1} :  A_{n+1}(x)/A_n(x) = |rho_n|/|rho_{n+1}| = sqrt(T_n^2+1/4)/sqrt(T_{n+1}^2+1/4) < 1 pour tout x > 0
    (onLine_amplitude_hierarchy, GlobalGapSignature).
  * membre haut contre une Tour ON z : A_w(x) <= A_z(x)  <=>  x <= (|rho_w|/|rho_z|)^{1/d}   (upper_member_exact_horizon).
  * membre bas contre une Tour ON z  : A_w'(x) <= A_z(x) <=>  x^d >= |rho_z|/|rho_w'|          (lower_member_below_iff).
Frontière : log x_cross = log(|rho_w|/|rho_z|)/d : l'atténuation par la hauteur (log |rho|) contre l'amplification par la partie
réelle (d log x). Seuils extrêmes calculés en précision arbitraire (mpmath, 60 et 100 chiffres, comparés).
PORTÉE : identités et seuils ; aucun croisement n'est une contradiction avec zeta ; rien n'interdit ici le croisement.
"""
import os, csv, json, math, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e218_global_tower_dominance"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
assert len(TS) == 5000
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
DS = [0.001, 0.005, 0.01, 0.05, 0.1]
LOG = []


def check(label, cond, detail):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def rho(b, t):
    return mp.sqrt(mp.mpf(b) ** 2 + mp.mpf(t) ** 2)


# 1. Hiérarchie ON : 4999 passages, rapport constant en x et < 1
mp.mp.dps = 50
ratios = [float(rho(.5, TS[n]) / rho(.5, TS[n + 1])) for n in range(4999)]
check("hiérarchie ON : |rho_n|/|rho_{n+1}| < 1 sur 4999 passages", max(ratios) < 1, f"max {max(ratios):.12f}")
xs_test = [mp.mpf(10) ** k for k in (-30, -12, -3, 0, 3, 12, 30)]
dev = 0
for n in range(0, 4999, 97):
    c = rho(.5, TS[n]) / rho(.5, TS[n + 1])
    for x in xs_test:
        r = (x ** mp.mpf(.5) / rho(.5, TS[n + 1])) / (x ** mp.mpf(.5) / rho(.5, TS[n]))
        dev = max(dev, abs(r / c - 1))
check("hiérarchie ON : rapport indépendant de x en précision 50 chiffres (x de 1e−30 à 1e30)", dev < mp.mpf(10) ** -45,
      f"écart relatif max {mp.nstr(dev, 3)}")
check("hiérarchie ON : rapport = sqrt(T_n²+1/4)/sqrt(T_{n+1}²+1/4) (forme fermée)",
      all(abs(ratios[n] - math.sqrt(TS[n] ** 2 + .25) / math.sqrt(TS[n + 1] ** 2 + .25)) < 1e-14 for n in range(4999)),
      "écart < 1e−14 sur 4999 passages")

# 2. Seuils de croisement du membre haut contre la première Tour et contre la Tour ON précédente
HEIGHTS = [("T_2", TS[1], TS[0]), ("T_3", TS[2], TS[1]), ("T_10", TS[9], TS[8]), ("T_100", TS[99], TS[98]),
           ("T_300", TS[299], TS[298]), ("T_1000", TS[999], TS[998]), ("T_5000", TS[4999], TS[4998])]
for H in (1e6, 1e10, 1e20):  # hauteurs hypothétiques : Tour précédente à l'écart moyen 2π/log(T/2π)
    HEIGHTS.append((f"hyp T={H:.0e}", H, ("gap", 2 * math.pi / math.log(H / (2 * math.pi)))))
rows = []
for dps in (60, 100):
    mp.mp.dps = dps
    for lab, T, Tprev in HEIGHTS:
        for d in DS:
            r1 = rho(.5, TS[0])
            rw = rho(.5 + d, T)
            rwl = rho(.5 - d, T)
            rp = rho(.5, mp.mpf(T) - Tprev[1]) if isinstance(Tprev, tuple) else rho(.5, Tprev)
            l10_first = mp.log10(rw / r1) / d
            l10_prev = mp.log10(rw / rp) / d
            l10_low = -mp.log10(rwl / r1) / d
            if dps == 60:
                rows.append(dict(hauteur=lab, T=T, d=d, log10_xcross_premier=l10_first, log10_xcross_precedent=l10_prev,
                                 log10_xbas_premier=l10_low))
            else:
                ref = [r for r in rows if r["hauteur"] == lab and r["d"] == d][0]
                ref["ecart_60_100"] = float(abs(ref["log10_xcross_premier"] - l10_first))
check("seuils extrêmes : 60 et 100 chiffres concordent", max(r["ecart_60_100"] for r in rows) < 1e-40,
      f"écart max {max(r['ecart_60_100'] for r in rows):.1e} sur log10 x_cross")
# contrôle direct par l'inégalité en précision 100 chiffres, de part et d'autre du seuil
mp.mp.dps = 100
ok = True
for r in rows:
    d = mp.mpf(r["d"]); T = mp.mpf(r["T"])
    for eps, want in ((mp.mpf("-1e-6"), False), (mp.mpf("1e-6"), True)):
        lx = (mp.mpf(r["log10_xcross_premier"]) + eps) * mp.log(10)
        aw = mp.exp((mp.mpf(.5) + d) * lx) / rho(.5 + d, T)
        a1 = mp.exp(mp.mpf(.5) * lx) / rho(.5, TS[0])
        ok &= ((aw > a1) == want)
check("seuil du membre haut confirmé par l'inégalité directe (100 chiffres, ±1e−6 en log10 x)", ok, f"{len(rows)} cas")
check("membre haut : seuil contre la première Tour toujours > 1 (log10 > 0)",
      all(r["log10_xcross_premier"] > 0 for r in rows), "le croisement est dans la zone des premiers")
check("membre bas : seuil contre la première Tour toujours < 1 dès T > T_1 (log10 < 0)",
      all(r["log10_xbas_premier"] < 0 for r in rows), "le membre bas croise dans 0 < x < 1, sans premier")
check("seuil contre la Tour précédente ≪ seuil contre la première (hauteurs ≥ T_10)",
      all(r["log10_xcross_precedent"] < r["log10_xcross_premier"] for r in rows if r["T"] > TS[8]), "")

# frontière : log x_cross · d = log(|rho_w|/|rho_1|) ≈ log(T/T_1) ; tableau pour toutes les hauteurs 2..5000
mp.mp.dps = 30
frontier = []
for n in range(1, 5000):
    lr = float(mp.log(rho(.5 + .01, TS[n]) / rho(.5, TS[0])))
    frontier.append((n + 1, TS[n], lr, math.log(TS[n] / TS[0])))
check("frontière : d·log x_cross − log(T/T_1) → 0 avec T (écart < 1e−3 au-delà de T_100)",
      max(abs(a - b) for (_, T, a, b) in frontier if T > TS[99]) < 1e-3,
      f"écart max {max(abs(a - b) for (_, T, a, b) in frontier if T > TS[99]):.1e}")

for r in rows:
    for k in ("log10_xcross_premier", "log10_xcross_precedent", "log10_xbas_premier"):
        r[k] = float(r[k])
with open(os.path.join(OUT, "e218_seuils_croisement.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
with open(os.path.join(OUT, "e218_hierarchie_on.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "T_n", "T_n+1", "rapport_A_n+1_sur_A_n"])
    for n in range(4999):
        w.writerow([n + 1, TS[n], TS[n + 1], ratios[n]])
with open(os.path.join(OUT, "e218_frontiere.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["rang", "T", "log(|rho_w|/|rho_1|)_d=0.01", "log(T/T_1)"]); w.writerows(frontier)

# ------------------------------------------------------------------ figures
fig, ax = plt.subplots(1, 2, figsize=(13, 5))
Tgrid = np.logspace(np.log10(TS[1]), 20, 300)
for i, d in enumerate(DS):
    l10 = [math.log10(math.hypot(.5 + d, T) / math.hypot(.5, TS[0])) / d for T in Tgrid]
    ax[0].plot(Tgrid, l10, color=PAL[i], lw=2, label=f"hyp membre haut d = {d}")
    pts = [r for r in rows if r["d"] == d]
    ax[0].plot([r["T"] for r in pts], [r["log10_xcross_premier"] for r in pts], "o", color=PAL[i], ms=8,
               markeredgecolor="white")
ax[0].set_xscale("log"); ax[0].set_yscale("log")
ax[0].set_xlabel("hauteur T (échelle log)"); ax[0].set_ylabel("log10 x_cross contre la première Tour (échelle log)")
ax[0].set_title("Seuil de croisement x_cross = (|ρ|/|ρ₁|)^{1/d}\n(points : hauteurs du tableau ; rien n'est tronqué)")
ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
# rapport R(x) = A_w/A_1 en log-log, domaine contenant les deux croisements
lx = np.linspace(-80, 80, 2000)
for i, (d, n) in enumerate([(0.1, 9), (0.05, 9), (0.01, 9)]):
    T = TS[n]
    lr_up = d * lx + math.log10(math.hypot(.5, TS[0]) / math.hypot(.5 + d, T))
    lr_lo = -d * lx + math.log10(math.hypot(.5, TS[0]) / math.hypot(.5 - d, T))
    ax[1].plot(lx, lr_up, color=PAL[i], lw=2, label=f"hyp haut d={d}, T_10")
    ax[1].plot(lx, lr_lo, color=PAL[i], lw=2, ls="--", label=f"hyp bas d={d}, T_10")
ax[1].plot(lx, np.full_like(lx, math.log10(math.hypot(.5, TS[0]) / math.hypot(.5, TS[9]))), color="#555", lw=2,
           label="ON T_10 (constant)")
ax[1].axhline(0, color="#999", lw=1); ax[1].axvline(0, color="#999", lw=1)
ax[1].set_xlabel("log10 x"); ax[1].set_ylabel("log10 A_ρ(x)/A_1(x)")
ax[1].set_title("Atténuation par la hauteur contre amplification radiale\n(au-dessus de 0 : la Tour dépasse la première)")
ax[1].legend(fontsize=7); ax[1].grid(alpha=.25); ax[1].set_ylim(-4, 4)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e218_fig_croisements.{ext}"), dpi=130)
plt.close(fig)

fig, ax = plt.subplots(figsize=(8, 4.5))
ax.plot(range(2, 5001), ratios, color=PAL[0], lw=1)
ax.set_xlabel("rang n + 1"); ax.set_ylabel("A_{n+1}/A_n (constant en x)")
ax.set_title("Hiérarchie ON : rapport exact sqrt(T_n²+1/4)/sqrt(T_{n+1}²+1/4) < 1 (4999 passages)")
ax.set_xscale("log"); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e218_fig_hierarchie.{ext}"), dpi=130)
plt.close(fig)

tab = ["| hauteur | d | log10 x_cross (premier) | log10 x_cross (précédent) | log10 x_bas (premier) |", "|---|---|---|---|---|"]
for r in rows:
    tab.append(f"| {r['hauteur']} | {r['d']} | {r['log10_xcross_premier']:.4f} | {r['log10_xcross_precedent']:.4g} | "
               f"{r['log10_xbas_premier']:.4f} |")
metrics = dict(passages_on=4999, rapport_on_max=max(ratios), seuils=len(rows), duree_s=round(time.time() - T0, 1),
               pass_=sum("PASS" in l for l in LOG), fail=sum("FAIL" in l for l in LOG))
json.dump(metrics, open(os.path.join(OUT, "e218_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e218_output.md"), "w").write("# E218 — sortie\n\n" + "\n".join(LOG) + "\n\n" + "\n".join(tab) + "\n")
print("\n".join(LOG)); print(metrics)
