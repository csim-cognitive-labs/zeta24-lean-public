#!/usr/bin/env python3
"""E222 — extraction des signatures (beta, T) depuis l'arithmétique (mission E218–E223, 2026-10-13).

Signal d'entrée (exact, premiers seuls) : s(u) = (psi(e^u) − e^u)/e^{u/2}, psi(x) = sum_{n <= x} Lambda(n), u = log x, x <= 10^7.
Formule explicite (référence, non formalisée dans Lean pour psi brut) : s(u) ≈ −sum_rho 2 Re(e^{(rho−1/2)u}/rho) + petits termes.
Méthodes :
  M1 Fourier en log x, fenêtre de Hann sur [u0, u1] : |S(T)| a des pics en T = T_n, hauteur ∝ 1/|rho_n| (ON) ;
  M2 amplitude glissante : pour un pic, log|S_window(U)| contre le centre U de fenêtres glissantes ; pente = beta − 1/2 ;
  M3 exposant dominant : régression de log max_{fenêtre}|psi − x| contre log x.
Les fenêtres sont des INSTRUMENTS d'identité (une transformée sur un intervalle fini) ; aucun résultat n'est lissé pour conclure.
Contrôles : composante HYPOTHÉTIQUE −2 Re(x^{rho'}/rho')/sqrt(x), rho' = 1/2 + d + i T', T' = (T_10 + T_11)/2, ajoutée au signal
réel (jamais un zéro de zeta) : la méthode doit retrouver d.
Ce qui est démontré (Lean) : une série de profils x^s qui s'annule identiquement a tous ses coefficients nuls
(cpow_series_fibre_sum_zero) et une borne de croissance C x^theta du reste exclut tout exposant > theta
(cpow_series_growth_fibre_zero, radial_le_of_remainder_growth). Une extraction IDENTIFIE donc (beta, T) ; elle ne BORNE rien.
"""
import os, csv, json, math, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e222_frequency_extraction"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []
N = 10 ** 7


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


# Lambda(n) exact, psi cumulée
lam = np.zeros(N + 1)
s = np.ones(N + 1, dtype=bool); s[:2] = False
for i in range(2, int(N ** .5) + 1):
    if s[i]:
        s[i * i::i] = False
for p in np.nonzero(s)[0]:
    lp = math.log(p); v = p
    while v <= N:
        lam[v] = lp; v *= p
psi = np.cumsum(lam)
check("psi(10^7) − 10^7 conforme à la valeur connue (|·| < 2000)", abs(psi[N] - N) < 2000, f"{psi[N] - N:.2f}")
U0, U1, NU = math.log(10.0), math.log(N), 2 ** 17
u = np.linspace(U0, U1, NU)
x = np.exp(u)
sig = (psi[np.floor(x).astype(int)] - x) / np.sqrt(x)


def hyp_component(d, Tp):
    r = complex(.5 + d, Tp)
    return -2 * np.real(np.exp(r * u) / r) / np.sqrt(x)


def spectrum(sgl, Tgrid, ua, ub):
    m = (u >= ua) & (u <= ub)
    w = np.hanning(m.sum())
    uu = u[m]; du = uu[1] - uu[0]
    return np.array([np.sum(sgl[m] * w * np.exp(-1j * T * uu)) * du for T in Tgrid]), np.sum(w) * du


# M1 : pics de Fourier
Tgrid = np.linspace(5, 80, 7500)
S, W = spectrum(sig, Tgrid, U0, U1)
A = np.abs(S) / W
pk = [Tgrid[i] for i in range(1, len(A) - 1) if A[i] > A[i - 1] and A[i] > A[i + 1] and A[i] > 0.003]
found = [min(pk, key=lambda t: abs(t - T)) for T in TS[:15]]
err = [abs(f - T) for f, T in zip(found, TS[:15])]
check("M1 : les 15 premiers pics de |S(T)| sont aux hauteurs publiées (écart < 0,1)", max(err) < 0.1,
      f"écart max {max(err):.4f} ; largeur de pic ≈ 4π/(u1 − u0) = {4 * math.pi / (U1 - U0):.3f}")
amp_ratio = [A[np.argmin(abs(Tgrid - T))] * abs(complex(.5, T)) for T in TS[:10]]
LOG.append("- M1 : hauteur de pic × |ρ| (ON : constante attendue ≈ 1) : " + ", ".join(f"{a:.3f}" for a in amp_ratio))

# M2 : amplitude glissante et pente beta − 1/2
L = 6.0
centers = np.linspace(U0 + L / 2, U1 - L / 2, 12)


def slope_at(sgl, T):
    vals = []
    for c in centers:
        Sc, Wc = spectrum(sgl, np.array([T]), c - L / 2, c + L / 2)
        vals.append(math.log(abs(Sc[0]) / Wc))
    sl, ic = np.polyfit(centers, vals, 1)
    resid = np.array(vals) - (sl * centers + ic)
    se = math.sqrt(np.sum(resid ** 2) / (len(centers) - 2) / np.sum((centers - centers.mean()) ** 2))
    return sl, se, vals


rows = []
for n in range(5):
    sl, se, vals = slope_at(sig, TS[n])
    rows.append(dict(cas=f"zéro {n + 1} (réel)", T=TS[n], d_vrai=0.0, pente=sl, erreur_type=se))
Tp = 0.5 * (TS[9] + TS[10])
for d in (0.002, 0.01, 0.05, 0.1):
    sl, se, vals = slope_at(sig + hyp_component(d, Tp), Tp)
    rows.append(dict(cas=f"hyp d={d} à T'", T=Tp, d_vrai=d, pente=sl, erreur_type=se))
LOG.append("- M2 : pente (β − 1/2) estimée : " + " ; ".join(f"{r['cas']} {r['pente']:+.4f} ± {r['erreur_type']:.4f}" for r in rows))
check("M2 : zéros réels — pente compatible avec 0 à 3 erreurs-types", all(abs(r["pente"]) < 3 * r["erreur_type"] + 0.01
                                                                       for r in rows[:5]))
check("M2 : profil hypothétique d = 0,05 et 0,1 retrouvé (|pente − d| < 0,02)",
      all(abs(r["pente"] - r["d_vrai"]) < 0.02 for r in rows if r["d_vrai"] >= 0.05))
LOG.append("- M2 : résolution radiale sur u ∈ [log 10, log 10^7] : un décalage d n'est séparé du bruit des autres zéros que si "
           "d·(u1 − u0) dépasse l'erreur-type ; d = 0,002 donne " +
           f"{[r for r in rows if r['d_vrai'] == 0.002][0]['pente']:+.4f} (non séparé)")

# M3 : exposant dominant
xs_w = np.logspace(2, 7, 26)
mx = [np.max(np.abs(psi[int(a):int(b)] - np.arange(int(a), int(b)))) for a, b in zip(xs_w[:-1], xs_w[1:])]
th, _ = np.polyfit(np.log(xs_w[1:]), np.log(mx), 1)
check("M3 : exposant dominant mesuré de max|psi − x| proche de 1/2 (observation, pas une borne)", 0.4 < th < 0.6, f"{th:.3f}")

with open(os.path.join(OUT, "e222_pentes.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
np.savetxt(os.path.join(OUT, "e222_spectre.csv"), np.c_[Tgrid, A], delimiter=",", header="T,|S|/W", comments="")

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
ax[0].plot(Tgrid, A, color=PAL[0], lw=1, label="|S(T)| (ψ, x ≤ 10^7)")
ax[0].plot(TS[:20], [1 / abs(complex(.5, T)) for T in TS[:20]], "o", color=PAL[1], ms=8, markeredgecolor="white",
           label="1/|ρ_n| aux hauteurs publiées")
ax[0].set_xlabel("T"); ax[0].set_ylabel("amplitude spectrale normalisée")
ax[0].set_title("M1 : transformée en log x du reste des premiers ; pics en T_n"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
for i, r in enumerate(rows):
    if r["cas"].startswith("hyp") or r["cas"] == "zéro 1 (réel)":
        sl, se, vals = slope_at(sig + (hyp_component(r["d_vrai"], Tp) if r["cas"].startswith("hyp") else 0), r["T"])
        ax[1].plot(centers, vals, "o-", color=PAL[i % 6], ms=4, label=f"{r['cas']} : pente {sl:+.3f}")
ax[1].set_xlabel("centre de fenêtre u = log x"); ax[1].set_ylabel("log amplitude au pic")
ax[1].set_title("M2 : amplitude glissante ; pente = β − 1/2 (identifie, ne borne pas)")
ax[1].legend(fontsize=7); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e222_fig_extraction.{ext}"), dpi=120)
plt.close(fig)

metrics = dict(N=N, duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               exposant_dominant=th, pentes=rows)
json.dump(metrics, open(os.path.join(OUT, "e222_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e222_output.md"), "w").write("# E222 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
