#!/usr/bin/env python3
"""E219 — signature d'un zéro sur tous les écarts de premiers (mission E218–E223, 2026-10-13).

Objet exact (Lean, Terminal/GlobalGapSignature.lean) : Delta_{rho,n} = u_rho(p_{n+1}) − u_rho(p_n) = (p_{n+1}^rho − p_n^rho)/rho
  = int_{p_n}^{p_{n+1}} t^{rho−1} dt                                    (gapVariation_eq_integral, signatureGap_eq_integral)
  ≠ 0 pour tout écart et toute partie réelle > 0                         (signatureGap_ne_zero)
  |Delta| <= (p_{n+1}^beta − p_n^beta)/beta                               (signatureGap_norm_le)
  sum_n Delta_{rho,n} = u_rho(p_N) − u_rho(p_1)                           (gapVariation_telescope)
  profil décalé rho + d : intégrande × t^d, |Delta_{rho+d}| <= p_{n+1}^d·(enveloppe de rho)   (signatureGap_shift_norm_le)
Approximation locale Delta ≈ g p^{rho−1}, erreur EXACTEMENT bornée : |Delta − g p^{rho−1}| <= |rho−1| p^{beta−2} g^2/2
(beta <= 2), donc relative <= |rho−1| g/(2p) : NON uniforme en T (elle exige |rho| g/p petit).
Données : 300 zéros publiés (ON) ; profils HYPOTHÉTIQUES 1/2 ± d + iT (d = 0,01 ; 0,1) à hauteur identique, jamais des zéros ;
premiers <= 10^5 (9591 écarts). Vocabulaire : écart, famille (valeur de l'écart), pattern (classe de transition mod 6 :
AA, AB, BA, BB, états A ≡ 5, B ≡ 1 mod 6), méta-pattern (mot de deux transitions), ordre (rang de l'écart).
PORTÉE : identités et mesures ; aucune densité par famille ; rien ici n'est une contrainte sur beta.
"""
import os, csv, json, math, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e219_prime_gap_zero_dna"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))[:300]
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


P = sieve(100000).astype(float)
a, b = P[:-1], P[1:]
g = b - a
NG = len(g)


def delta(beta, T):
    """(b^rho − a^rho)/rho, forme stable a^rho·expm1(rho log1p(g/a))/rho."""
    r = complex(beta, T)
    la = np.log(a)
    return np.exp(r * la) * np.expm1(r * np.log1p(g / a)) / r


# 1. exactitude : forme stable / forme directe / intégrale (mpmath quad) / précision 40 chiffres
mp.mp.dps = 40
D1 = delta(.5, TS[0])
direct = (b ** complex(.5, TS[0]) - a ** complex(.5, TS[0])) / complex(.5, TS[0])
check("forme stable = forme directe (zéro 1, 9591 écarts)", np.max(np.abs(D1 - direct) / np.abs(D1)) < 1e-9,
      f"écart relatif max {np.max(np.abs(D1 - direct) / np.abs(D1)):.1e}")
idx = list(range(0, NG, 401)) + [NG - 1]
errq = errmp = 0
for n in idx:
    for (beta, T) in [(.5, TS[0]), (.5, TS[299]), (.6, TS[9]), (.4, TS[9])]:
        r = mp.mpc(beta, T)
        ex = (mp.mpf(b[n]) ** r - mp.mpf(a[n]) ** r) / r
        q = mp.quad(lambda t: t ** (r - 1), [a[n], b[n]])
        errq = max(errq, abs(q - ex) / abs(ex))
        errmp = max(errmp, abs(complex(ex) - delta(beta, T)[n]) / abs(complex(ex)))
check("Delta = intégrale de t^{rho−1} sur l'écart (quadrature 40 chiffres, 4 signatures × 25 écarts)", errq < 1e-30,
      f"écart relatif max {mp.nstr(errq, 3)}")
check("valeurs flottantes conformes à la précision 40 chiffres", errmp < 1e-9, f"écart relatif max {errmp:.1e}")

# 2. signatures : ON (300), profils hypothétiques
sig = {("ON", n): (.5, TS[n]) for n in range(300)}
for d in (0.01, 0.1):
    for n in (0, 1, 2, 9, 99, 299):
        sig[(f"hyp+{d}", n)] = (.5 + d, TS[n]); sig[(f"hyp-{d}", n)] = (.5 - d, TS[n])
D = {k: delta(*v) for k, v in sig.items()}
check("aucun écart ne rejette aucune signature : Delta ≠ 0 partout (ON et hyp)", all(np.all(np.abs(v) > 0) for v in D.values()),
      f"{len(D)} signatures × {NG} écarts, min |Delta| {min(np.min(np.abs(v)) for v in D.values()):.2e}")
envok = all(np.all(np.abs(D[k]) <= (b ** sig[k][0] - a ** sig[k][0]) / sig[k][0] * (1 + 1e-12)) for k in D)
check("enveloppe exacte |Delta| <= (b^β − a^β)/β (Lean signatureGap_norm_le)", envok, "toutes signatures, tous écarts")
telok = max(abs(np.sum(D[k]) - (b[-1] ** complex(*sig[k]) - a[0] ** complex(*sig[k])) / complex(*sig[k])) /
            abs((b[-1] ** complex(*sig[k])) / complex(*sig[k])) for k in D)
check("télescopage : somme sur 9591 écarts = différence des extrémités (Lean gapVariation_telescope)", telok < 1e-10,
      f"écart relatif {telok:.1e}")

# 3. approximation locale et son erreur
rows_err = []
for n in (0, 9, 99, 299):
    r = complex(.5, TS[n])
    approx = g * a ** (r - 1)
    rel = np.abs(D[("ON", n)] - approx) / np.abs(approx)
    bound = abs(r - 1) * g / (2 * a)
    check(f"erreur de l'approximation g p^(ρ−1) <= |ρ−1| g/(2p) (zéro {n + 1})", np.all(rel <= bound * (1 + 1e-9) + 1e-13),
          f"max rel {rel.max():.2e} ; écarts où |ρ|g/p < 0,1 : {np.mean(abs(r) * g / a < .1):.3f}")
    for k in range(0, NG, 50):
        rows_err.append(dict(zero=n + 1, p=a[k], g=g[k], rho_g_sur_p=abs(r) * g[k] / a[k], erreur_rel=rel[k], borne=bound[k]))

# 4. décalage radial à hauteur fixée : rapport hyp/ON
rows_ratio = []
for d in (0.01, 0.1):
    for n in (0, 9, 99, 299):
        rr = np.abs(D[(f"hyp+{d}", n)]) / np.abs(D[("ON", n)])
        bnd = np.abs(D[(f"hyp+{d}", n)]) <= b ** d * (b ** .5 - a ** .5) / .5 * (1 + 1e-12)
        inside = np.mean((rr >= a ** d * (1 - 1e-12)) & (rr <= b ** d * (1 + 1e-12)))
        dev = np.abs(rr / a ** d - 1)
        rows_ratio.append(dict(d=d, zero=n + 1, frac_rapport_dans_ad_bd=inside, max_ecart_a_p_puissance_d=dev.max(),
                               mediane_ecart=float(np.median(dev)), borne_lean_ok=bool(np.all(bnd))))
        check(f"profil décalé d={d}, zéro {n + 1} : |Delta_hyp| <= b^d·enveloppe ON (Lean signatureGap_shift_norm_le)",
              bool(np.all(bnd)), f"rapport dans [a^d, b^d] sur {inside:.3f} des écarts ; écart médian à p^d {np.median(dev):.2e}")

# 5. familles, patterns, méta-patterns : sommes SIGNÉES par famille (aucune densité), zéro 1 ON et hyp ±0,1
cls = np.where(P % 6 == 5, "A", np.where(P % 6 == 1, "B", "-"))
trans = np.array([cls[i] + cls[i + 1] for i in range(NG)])
fams = sorted(set(int(x) for x in g))
rows_fam = []
for key in [("ON", 0), ("hyp+0.1", 0), ("hyp-0.1", 0), ("ON", 9), ("hyp+0.1", 9)]:
    for fam in fams:
        m = g == fam
        if m.sum() == 0:
            continue
        v = D[key][m]
        rows_fam.append(dict(signature=f"{key[0]} zéro {key[1] + 1}", famille=fam, nombre=int(m.sum()),
                             somme_re=float(np.sum(v.real)), somme_im=float(np.sum(v.imag)), somme_abs=float(np.sum(np.abs(v))),
                             frac_re_pos=float(np.mean(v.real > 0))))
    for tr in ("AA", "AB", "BA", "BB"):
        m = trans == tr
        v = D[key][m]
        rows_fam.append(dict(signature=f"{key[0]} zéro {key[1] + 1}", famille="pattern " + tr, nombre=int(m.sum()),
                             somme_re=float(np.sum(v.real)), somme_im=float(np.sum(v.imag)), somme_abs=float(np.sum(np.abs(v))),
                             frac_re_pos=float(np.mean(v.real > 0))))
# méta-patterns (deux transitions successives) : la différence ON/hyp par méta-pattern est-elle jamais de signe imposé ?
meta = np.array([trans[i] + "|" + trans[i + 1] for i in range(NG - 1)])
sign_flip = {}
for mt in sorted(set(meta)):
    m = np.nonzero(meta == mt)[0]
    if len(m) < 20:
        continue
    diff = (D[("hyp+0.1", 0)] - D[("ON", 0)])[m].real
    sign_flip[mt] = (int(len(m)), float(np.mean(diff > 0)))
check("aucun pattern ni méta-pattern ne fixe le signe de la différence hyp − ON (zéro 1, d = 0,1)",
      all(0.05 < v[1] < 0.95 for v in sign_flip.values()), "fractions positives " +
      ", ".join(f"{k}:{v[1]:.2f}" for k, v in sign_flip.items()))
# changements d'ordre : rang de l'écart où la contribution hyp+0,1 dépasse celle de la première Tour ON
r1 = np.abs(D[("ON", 0)])
first_exceed = {}
for n in (0, 9, 99, 299):
    ex = np.nonzero(np.abs(D[("hyp+0.1", n)]) > r1)[0] if ("hyp+0.1", n) in D else []
    first_exceed[n + 1] = int(ex[0]) if len(ex) else None
LOG.append(f"- premier écart où |Delta_hyp+0,1(zéro n)| > |Delta_ON(zéro 1)| : {first_exceed} (index d'écart ; None = jamais "
           f"sous 10^5) — lecture de l'enveloppe, pas une contradiction")

# matrice brute (300 zéros ON × écarts <= 2·10^4) et valeurs signées complètes (zéros 1–3, ON et hyp) sous 10^5
m20 = a < 20000
np.savez_compressed(os.path.join(OUT, "e219_matrice_on_300x_ecarts_2e4.npz"),
                    p=a[m20], g=g[m20], T=TS, delta=np.array([D[("ON", n)][m20] for n in range(300)]).astype(np.complex64))
with open(os.path.join(OUT, "e219_valeurs_signees_zeros_1_3.csv"), "w", newline="") as f:
    w = csv.writer(f)
    keys = [("ON", 0), ("ON", 1), ("ON", 2), ("hyp+0.1", 0), ("hyp-0.1", 0), ("hyp+0.01", 0), ("hyp-0.01", 0)]
    hdr = ["p_n", "g_n", "pattern"]
    for k in keys:
        hdr += [f"re_{k[0]}_{k[1] + 1}", f"im_{k[0]}_{k[1] + 1}", f"abs_{k[0]}_{k[1] + 1}", f"phase_{k[0]}_{k[1] + 1}"]
    hdr += ["rapport_zero2_sur_zero1", "rapport_voisin_zero1"]
    w.writerow(hdr)
    for i in range(NG):
        row = [int(a[i]), int(g[i]), trans[i]]
        for k in keys:
            v = D[k][i]; row += [f"{v.real:.12e}", f"{v.imag:.12e}", f"{abs(v):.12e}", f"{np.angle(v):.10f}"]
        row += [f"{abs(D[('ON', 1)][i]) / abs(D[('ON', 0)][i]):.10e}",
                f"{abs(D[('ON', 0)][i]) / abs(D[('ON', 0)][i - 1]):.10e}" if i else ""]
        w.writerow(row)
for name, rows in (("e219_familles_patterns.csv", rows_fam), ("e219_erreur_approximation.csv", rows_err),
                   ("e219_decalage_radial.csv", rows_ratio)):
    with open(os.path.join(OUT, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

# figures
fig, ax = plt.subplots(2, 1, figsize=(12, 8), sharex=True)
for i, (k, lab) in enumerate([(("ON", 0), "ON zéro 1"), (("hyp+0.1", 0), "hyp 1/2+0,1, même T"),
                              (("hyp-0.1", 0), "hyp 1/2−0,1, même T")]):
    ax[0].plot(a, D[k].real, ".", ms=1.5, color=PAL[i], label=lab)
    ax[1].plot(a, np.abs(D[k]), ".", ms=1.5, color=PAL[i], label=lab)
ax[1].plot(a, (b ** .5 - a ** .5) / .5, color="#333", lw=1, label="enveloppe exacte ON (b^β−a^β)/β")
ax[0].set_ylabel("Re Δ_{ρ,n} (signé)"); ax[1].set_ylabel("|Δ_{ρ,n}|")
ax[1].set_xscale("log"); ax[1].set_yscale("log"); ax[1].set_xlabel("p_n (échelle log)")
ax[0].set_title("Variation de la Tour du zéro 1 sur chaque écart de premiers (9591 écarts ≤ 10^5)")
for x in ax:
    x.legend(fontsize=8, markerscale=6); x.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e219_fig_ecarts_zero1.{ext}"), dpi=120)
plt.close(fig)

fig, ax = plt.subplots(figsize=(8, 5))
for i, n in enumerate((0, 9, 99, 299)):
    rr = [r for r in rows_err if r["zero"] == n + 1]
    ax.loglog([r["rho_g_sur_p"] for r in rr], [r["erreur_rel"] for r in rr], ".", ms=3, color=PAL[i], label=f"zéro {n + 1}")
xx = np.logspace(-6, 4, 50)
ax.loglog(xx, xx / 2, color="#333", lw=1.5, label="borne |ρ|g/(2p) (≈ |ρ−1|g/(2p))")
ax.set_xlabel("|ρ| g/p"); ax.set_ylabel("erreur relative de Δ ≈ g p^{ρ−1}")
ax.set_title("Approximation locale : erreur exacte bornée, non uniforme en T")
ax.legend(fontsize=8, markerscale=4); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e219_fig_approximation.{ext}"), dpi=120)
plt.close(fig)

fig, ax = plt.subplots(figsize=(12, 5))
M = np.array([np.abs(D[("ON", n)][:400]) / np.abs(D[("ON", 0)][:400]) for n in range(60)])
im = ax.imshow(np.log10(M), aspect="auto", cmap="Blues_r", origin="lower")
fig.colorbar(im, ax=ax, label="log10 |Δ_{ρ_n}| / |Δ_{ρ_1}|")
ax.set_xlabel("ordre de l'écart (400 premiers écarts)"); ax.set_ylabel("zéro n (60 premiers, ON)")
ax.set_title("Matrice zéros × écarts : rapport à la première Tour (sous 1 en moyenne, pas écart par écart)")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e219_fig_matrice.{ext}"), dpi=120)
plt.close(fig)
frac_above = float(np.mean(M[1:] > 1))
LOG.append(f"- matrice : fraction des cases (zéros 2–60, 400 écarts) où |Δ_n| > |Δ_1| : {frac_above:.3f} (oscillation ; la "
           f"hiérarchie ON porte sur l'amplitude u_ρ, pas sur sa variation par écart)")

metrics = dict(ecarts=NG, signatures=len(D), duree_s=round(time.time() - T0, 1), pass_=sum("PASS" in l for l in LOG),
               fail=sum(": FAIL" in l for l in LOG), premier_depassement=first_exceed, frac_variation_sup_premier=frac_above,
               meta_patterns=sign_flip)
json.dump(metrics, open(os.path.join(OUT, "e219_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e219_output.md"), "w").write("# E219 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics)
