#!/usr/bin/env python3
"""E311 — extraction successive des modes authentiques depuis les seuls premiers, exposant libre à chaque étape
(protocole d'un audit externe collé, 2026-10-15, étapes 2 à 5 : « retirer exactement les N modes identifiés, construire le
résidu depuis les premiers, identifier la fréquence suivante sans injecter sa hauteur, estimer son exposant radial
indépendamment, quantifier troncature / sommation / fenêtre, répéter »).

Protocole, déclaré avant exécution (aucune hauteur ni partie réelle connue n'entre avant le contrôle final) :
P1  Entrée : crible seul, X = 1e8 ; canal démontré en Lean (`smoothedRemainder`) R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π,
    lu en u = log x ∈ [log 1e2, log 1e8], pas 2e−4.
P2  Résidu R_0 = R. Pour k = 1, 2, … :
    (a) fréquence : pic principal de |∫ R_{k−1}(e^u) w(u) e^{−iTu} du| (Hann sur tout l'horizon), T ∈ [5, 70], hors d'un voisinage
        ±0,5 des fréquences déjà extraites (elles-mêmes lues sur les premiers) ; raffinement parabolique ⟹ T̂_k ;
    (b) exposant : profil c(u₀) = ∫ R_{k−1}(e^{u₀+s}) h(s) e^{−iT̂_k(u₀+s)} ds, h = Hann de longueur L = 4 ; pour un mode
        A x^β cos(T̂ log x − φ), |c(u₀)| = K(β) e^{β u₀} : la pente de log|c| EST l'exposant ; pente globale b_k, erreur type
        jackknife par décade σ_k, pentes locales par décade ; AUCUNE échelle commune imposée ;
    (c) amplitude et phase : coefficient complexe ĉ_k par moindres carrés linéaires du mode 2 Re(ĉ e^{(b_k + iT̂_k)u}) sur R_{k−1},
        poids e^{−b_k u} ; raffinement non linéaire (T, β, ĉ) libres depuis (T̂_k, b_k) ⟹ (T_k^{nls}, β_k^{nls}) ;
    (d) retrait : R_k = R_{k−1} − 2 Re(ĉ_k e^{(b_k + iT̂_k)u}) ; norme résiduelle RMS(R_k e^{−u/2}) ;
    répété K = 12 fois.
P3  Erreurs : fenêtre (L ∈ {3, 4, 5}), horizon (X ∈ {1e6, 1e7, 1e8}, même pipeline), somme (résidu après K retraits contre le
    résidu synthétique des zéros publiés au-delà du rang K).
P4  Contrôles : (a) signal synthétique des 300 zéros publiés (termes lissés exacts), même pipeline : erreur intrinsèque de la
    méthode ; (b) monde témoin ζ(s−δ)ζ(s+δ), poids Λ(n)(n^δ + n^{−δ}), δ = 0,1, même pipeline : les exposants lus ne sont pas 1/2.
P5  Validation APRÈS extraction : T̂_k contre les zéros publiés (plus proche), b_k contre 1/2, d_excl,k = 1/2 − (b_k − 3σ_k).
Portée : mesures finies sur un horizon fini ; aucune démonstration ; le but Lean est inchangé.
"""
import csv, json, math, os, time
import numpy as np
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
XMAX = 10**8
K_MODES = 12
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")


def note(label, detail):
    LOG.append(f"- {label} : MESURE — {detail}")


# ---------------- P1 crible, Λ, canal lissé
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]; del sieve
pp, lam = [primes.astype(np.float64)], [np.log(primes)]
for p in primes[primes <= int(XMAX ** 0.5)]:
    q = p * p
    while q <= XMAX:
        pp.append(np.array([q], float)); lam.append(np.array([math.log(p)])); q *= p
pp = np.concatenate(pp); lam = np.concatenate(lam)
o = np.argsort(pp); pp, lam = pp[o], lam[o]
print(f"crible {len(primes)} premiers, {len(pp)} puissances, {time.time() - T0:.1f}s", flush=True)


def smoothed_remainder(x, weights, background):
    c0 = np.cumsum(weights); c1 = np.cumsum(weights * pp)
    k = np.searchsorted(pp, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x - background(x)


U0, U1, DU = math.log(1e2), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)
R = smoothed_remainder(x, lam, lambda t: t / 2 - math.log(2 * math.pi))
DELTA = 0.1
wW = lam * (pp ** DELTA + pp ** (-DELTA))
RW = smoothed_remainder(x, wW, lambda t: t ** (1 + DELTA) / ((1 + DELTA) * (2 + DELTA))
                        + t ** (1 - DELTA) / ((1 - DELTA) * (2 - DELTA)) - 2 * math.log(2 * math.pi))

# ---------------- outils (identiques à E310 pour le profil)
SUB = 5                                   # sous-échantillonnage pour le spectre (pas 1e−3 : T < 3000 résolu)
Tgrid = np.arange(5.0, 70.0, 0.01)


def spectrum(sig, uu, u0, u1):
    us, ss = uu[::SUB], sig[::SUB]
    w = 0.5 * (1 - np.cos(2 * math.pi * (us - u0) / (u1 - u0)))
    spec = np.empty(len(Tgrid))
    for i in range(0, len(Tgrid), 100):
        E = np.exp(-1j * np.outer(Tgrid[i:i + 100], us))
        spec[i:i + 100] = np.abs(E @ (ss * w)) * DU * SUB
    return spec


def pick_peak(spec, excluded):
    mask = np.ones(len(Tgrid), bool)
    for Te in excluded:
        mask &= np.abs(Tgrid - Te) > 0.5
    sp = np.where(mask, spec, -1.0)
    iT = int(np.argmax(sp)); T_hat = float(Tgrid[iT])
    if 0 < iT < len(Tgrid) - 1 and mask[iT - 1] and mask[iT + 1]:
        y0, y1, y2 = spec[iT - 1], spec[iT], spec[iT + 1]
        den = y0 - 2 * y1 + y2
        if den != 0:
            T_hat += 0.01 * 0.5 * (y0 - y2) / den
    return T_hat, float(spec[iT])


def amplitude_profile(sig, uu, T, centers, L):
    half = int(round(L / 2 / DU))
    s = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * s / (L / 2)))
    hn = np.trapezoid(h, s)
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - uu[0]) / DU))
        seg = sig[k - half:k + half + 1]
        out[j] = np.trapezoid(seg * h * np.exp(-1j * T * (c + s)), s) / hn
    return out


def slope_with_jackknife(cc, y, width=math.log(10)):
    b, k = np.polyfit(cc, y, 1)
    blocks = np.floor((cc - cc[0]) / width).astype(int)
    ids = np.unique(blocks)
    bs = np.array([np.polyfit(cc[blocks != bid], y[blocks != bid], 1)[0] for bid in ids]); n = len(ids)
    se = math.sqrt((n - 1) / n * np.sum((bs - bs.mean()) ** 2)) if n > 1 else float("nan")
    local = [(float(np.exp(cc[blocks == bid].mean())), float(np.polyfit(cc[blocks == bid], y[blocks == bid], 1)[0]))
             for bid in ids if (blocks == bid).sum() >= 5]
    return float(b), float(k), float(se), local


def fit_complex_amplitude(sig, uu, T, beta):
    """moindres carrés linéaires de 2 Re(c e^{(β+iT)u}) sur sig, poids e^{−βu} : c = (a + ib)."""
    wgt = np.exp(-beta * uu)
    e = np.exp(beta * uu)
    A = np.stack([2 * e * np.cos(T * uu), -2 * e * np.sin(T * uu)], axis=1) * wgt[:, None]
    sol, *_ = np.linalg.lstsq(A, sig * wgt, rcond=None)
    return complex(sol[0], sol[1])


def mode(uu, c, T, beta):
    return 2 * np.real(c * np.exp((beta + 1j * T) * uu))


def nls_refine(sig, uu, T, beta, c):
    wgt = np.exp(-beta * uu)

    def resid(p):
        return (sig - mode(uu, complex(p[2], p[3]), p[0], p[1])) * wgt
    r = least_squares(resid, x0=[T, beta, c.real, c.imag], method="lm", max_nfev=400)
    return float(r.x[0]), float(r.x[1])


def extract(sig, uu, label, K=K_MODES, L=4.0, verbose=True):
    """P2 : extraction successive ; renvoie la liste des modes et la suite des normes résiduelles."""
    u0, u1 = uu[0], uu[-1]
    centers = np.arange(math.log(1e3) + L / 2, u1 - L / 2, 0.05)
    res = sig.copy(); modes = []; norms = [float(np.sqrt(np.mean((res * np.exp(-uu / 2)) ** 2)))]
    for k in range(1, K + 1):
        spec = spectrum(res, uu, u0, u1)
        T_hat, peak = pick_peak(spec, [m["T_hat"] for m in modes])
        prof = amplitude_profile(res, uu, T_hat, centers, L)
        b, _, se, local = slope_with_jackknife(centers, np.log(np.abs(prof)))
        c = fit_complex_amplitude(res, uu, T_hat, b)
        T_nls, b_nls = nls_refine(res, uu, T_hat, b, c)
        res = res - mode(uu, c, T_hat, b)
        norms.append(float(np.sqrt(np.mean((res * np.exp(-uu / 2)) ** 2))))
        modes.append(dict(k=k, T_hat=T_hat, b=b, se=se, local=local, T_nls=T_nls, b_nls=b_nls,
                          amp=abs(c), peak=peak, rms_after=norms[-1]))
        if verbose:
            print(f"[{label}] mode {k}: T̂ = {T_hat:.4f}  b = {b:.4f} ± {se:.4f}  nls (T, β) = ({T_nls:.4f}, {b_nls:.4f})  "
                  f"RMS résiduel {norms[-1]:.4f}  {time.time() - T0:.0f}s", flush=True)
    return modes, norms


# ---------------- P2 : ζ, X = 1e8
modes, norms = extract(R, u, "ζ")

# ---------------- P5 validation (après extraction)
TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))
rows = []
for m in modes:
    j = int(np.argmin(np.abs(TS - m["T_hat"]))); m["T_control"] = float(TS[j]); m["rank_control"] = j + 1
    m["dT"] = m["T_hat"] - m["T_control"]; m["d_excl"] = 0.5 - (m["b"] - 3 * m["se"])
    rows.append(m)
check("P2/P5 : les douze fréquences extraites successivement depuis les seuls premiers sont des hauteurs de zéros de zêta "
      "(écart < 0,05 à la plus proche, rangs distincts)",
      all(abs(m["dT"]) < 0.05 for m in modes) and len({m["rank_control"] for m in modes}) == len(modes),
      "rangs " + ", ".join(f"{m['rank_control']}" for m in modes) + " ; |ΔT| max "
      + f"{max(abs(m['dT']) for m in modes):.4f}")
check("P2/P5 : exposant libre de chaque mode, lu sur son résidu, égal à 1/2 à 3σ (jackknife par décade)",
      all(abs(m["b"] - 0.5) <= 3 * m["se"] for m in modes),
      " ; ".join(f"k={m['k']}: {m['b']:.4f}±{m['se']:.4f}" for m in modes))
note("exposants raffinés par moindres carrés non linéaires (T, β, c libres)",
     " ; ".join(f"k={m['k']}: β={m['b_nls']:.4f}, T={m['T_nls']:.4f}" for m in modes))
note("seuils d'exclusion numérique par mode, d_excl,k = 1/2 − (b_k − 3σ_k)",
     " ; ".join(f"k={m['k']}: {m['d_excl']:.4f}" for m in modes))
check("norme résiduelle RMS(R_k e^{−u/2}) strictement décroissante à chaque retrait",
      all(norms[i + 1] < norms[i] for i in range(len(norms) - 1)),
      " → ".join(f"{n:.4f}" for n in norms))

# ---------------- P3 erreurs : fenêtre, horizon, somme
win = {}
for L in (3.0, 5.0):
    mL, _ = extract(R, u, f"ζ L={L}", K=6, L=L, verbose=False)
    win[L] = mL
note("P3 fenêtre : exposants des six premiers modes pour L = 3, 4, 5",
     " ; ".join(f"k={k + 1}: L3 {win[3.0][k]['b']:.4f}, L4 {modes[k]['b']:.4f}, L5 {win[5.0][k]['b']:.4f}" for k in range(6)))
check("P3 fenêtre : dispersion des exposants entre L = 3, 4, 5 ≤ 0,01 sur les six premiers modes",
      all(max(win[3.0][k]['b'], modes[k]['b'], win[5.0][k]['b']) - min(win[3.0][k]['b'], modes[k]['b'], win[5.0][k]['b']) <= 0.01
          for k in range(6)), "voir ligne précédente")
hor = {}
for X in (1e6, 1e7):
    mask = u < math.log(X)
    mX, _ = extract(R[mask], u[mask], f"ζ X={X:.0e}", K=6, verbose=False)
    hor[X] = mX
note("P3 horizon : (T̂, b) des six premiers modes pour X = 1e6, 1e7, 1e8",
     " ; ".join(f"k={k + 1}: 1e6 ({hor[1e6][k]['T_hat']:.3f}, {hor[1e6][k]['b']:.3f}), 1e7 ({hor[1e7][k]['T_hat']:.3f}, "
                f"{hor[1e7][k]['b']:.3f}), 1e8 ({modes[k]['T_hat']:.3f}, {modes[k]['b']:.3f})" for k in range(6)))
check("P3 horizon : les six fréquences sont stables à 0,05 et les exposants à 0,02 de 1e6 à 1e8",
      all(abs(hor[X][k]['T_hat'] - modes[k]['T_hat']) < 0.05 and abs(hor[X][k]['b'] - modes[k]['b']) < 0.02
          for X in (1e6, 1e7) for k in range(6)), "voir ligne précédente")
# somme : résidu après K retraits contre le résidu synthétique des zéros publiés au-delà du rang K
def synthetic(uu, heights, beta=0.5, m=1):
    s = np.zeros_like(uu)
    for T in heights:
        r = complex(beta, T)
        s += 2 * np.real(-m * np.exp(r * uu) / (r * (r + 1)))
    return s


# reconstruit le résidu réel après les K retraits
res_K = R.copy()
for m in modes:
    res_K = res_K - mode(u, fit_complex_amplitude(res_K, u, m["T_hat"], m["b"]), m["T_hat"], m["b"])
ranks = sorted(m["rank_control"] for m in modes)
tail_syn = synthetic(u, [TS[j] for j in range(300) if (j + 1) not in ranks])
corr = float(np.corrcoef(res_K * np.exp(-u / 2), tail_syn * np.exp(-u / 2))[0, 1])
rel = float(np.sqrt(np.mean(((res_K - tail_syn) * np.exp(-u / 2)) ** 2)) / np.sqrt(np.mean((tail_syn * np.exp(-u / 2)) ** 2)))
note("P3 somme : résidu réel après douze retraits contre la somme synthétique des zéros publiés de rang 13 à 300",
     f"corrélation {corr:.3f}, écart relatif RMS {rel:.3f} (contient la queue > 300 et les erreurs d'estimation)")

# ---------------- P4 contrôles
Rsyn = synthetic(u, TS[:300])
msyn, nsyn = extract(Rsyn, u, "synthétique 300", verbose=False)
for m in msyn:
    j = int(np.argmin(np.abs(TS - m["T_hat"]))); m["T_control"] = float(TS[j]); m["dT"] = m["T_hat"] - TS[j]
check("P4a synthétique (300 zéros publiés, exposant 1/2 exact) : les douze modes retrouvés, |ΔT| < 0,05, |b − 1/2| ≤ 0,01",
      all(abs(m["dT"]) < 0.05 and abs(m["b"] - 0.5) <= 0.01 for m in msyn),
      "erreur intrinsèque : |ΔT| max " + f"{max(abs(m['dT']) for m in msyn):.4f}, |b − 1/2| max "
      + f"{max(abs(m['b'] - 0.5) for m in msyn):.4f}")
mW, nW = extract(RW, u, "témoin δ=0,1", K=6, verbose=False)
check("P4b monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1 : les six premiers exposants lus sont > 1/2 + δ/2 (famille hors ligne lue "
      "comme telle, aucun faux 1/2)", all(m["b"] > 0.5 + DELTA / 2 for m in mW),
      " ; ".join(f"T̂={m['T_hat']:.3f}: b={m['b']:.4f}" for m in mW))

# ---------------- sorties
with open(os.path.join(HERE, "e311_modes.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["k", "T_hat", "b", "se_jackknife", "T_nls", "beta_nls", "amp", "rms_after", "T_control", "rank_control",
                "dT", "d_excl", "local_slopes"])
    for m in modes:
        w.writerow([m["k"], f"{m['T_hat']:.5f}", f"{m['b']:.5f}", f"{m['se']:.5f}", f"{m['T_nls']:.5f}", f"{m['b_nls']:.5f}",
                    f"{m['amp']:.4e}", f"{m['rms_after']:.5f}", f"{m['T_control']:.5f}", m["rank_control"], f"{m['dT']:.5f}",
                    f"{m['d_excl']:.5f}", " ".join(f"{xx:.0e}:{s:.3f}" for xx, s in m["local"])])
with open(os.path.join(HERE, "e311_controls.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["control", "k", "T_hat", "b", "se", "T_control"])
    for m in msyn:
        w.writerow(["synthetic300", m["k"], f"{m['T_hat']:.5f}", f"{m['b']:.5f}", f"{m['se']:.5f}", f"{m['T_control']:.5f}"])
    for m in mW:
        w.writerow(["witness_delta_0.1", m["k"], f"{m['T_hat']:.5f}", f"{m['b']:.5f}", f"{m['se']:.5f}", ""])
metrics = dict(xmax=XMAX, K=K_MODES, modes=[{k: v for k, v in m.items() if k != "local"} for m in modes], norms=norms,
               window={str(L): [m["b"] for m in win[L]] for L in win}, horizon={f"{X:.0e}": [(m["T_hat"], m["b"]) for m in hor[X]]
               for X in hor}, sum_check=dict(corr=corr, rel=rel), synthetic=[(m["T_hat"], m["b"]) for m in msyn],
               witness=[(m["T_hat"], m["b"]) for m in mW], seconds=time.time() - T0)
json.dump(metrics, open(os.path.join(HERE, "e311_metrics.json"), "w"), indent=1)

fig, ax = plt.subplots(1, 3, figsize=(16, 4.6))
ax[0].errorbar([m["T_hat"] for m in modes], [m["b"] for m in modes], yerr=[3 * m["se"] for m in modes], fmt="o", color=PAL[0],
               ms=5, capsize=3, label="ζ, exposant libre (±3σ)")
ax[0].plot([m["T_hat"] for m in mW], [m["b"] for m in mW], "s", color=PAL[1], ms=5, label="témoin δ = 0,1")
ax[0].axhline(0.5, color="#888", lw=1, ls="--"); ax[0].axhline(0.6, color="#bbb", lw=1, ls=":")
ax[0].set_xlabel("fréquence extraite T̂"); ax[0].set_ylabel("exposant d'amplitude lu"); ax[0].legend(fontsize=8)
ax[0].set_title("E311 — exposant de chaque mode, lu sur son résidu")
ax[1].plot(range(len(norms)), norms, "o-", color=PAL[0], ms=4, label="ζ"); ax[1].plot(range(len(nsyn)), nsyn, "s-", color=PAL[2], ms=4, label="synthétique")
ax[1].set_xlabel("nombre de modes retirés"); ax[1].set_ylabel("RMS(R_k e^{−u/2})"); ax[1].legend(fontsize=8)
ax[1].set_title("norme résiduelle après chaque retrait")
ax[2].plot([m["T_control"] for m in modes], [m["dT"] for m in modes], "o", color=PAL[0], ms=5)
ax[2].axhline(0, color="#888", lw=1); ax[2].set_xlabel("hauteur publiée"); ax[2].set_ylabel("T̂ − T publié")
ax[2].set_title("validation après coup (zéros publiés)")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e311_successive_modes.png"), dpi=130)

with open(os.path.join(HERE, "e311_output.md"), "w") as f:
    f.write("# E311 — extraction successive des modes depuis les seuls premiers (exposant libre)\n\n")
    f.write(f"X = {XMAX:.0e}, K = {K_MODES}, {time.time() - T0:.0f} s.\n\n")
    f.write("| k | T̂ | b ± σ | β (nls) | T publié (rang) | ΔT | d_excl | RMS après |\n|---|---|---|---|---|---|---|---|\n")
    for m in modes:
        f.write(f"| {m['k']} | {m['T_hat']:.4f} | {m['b']:.4f} ± {m['se']:.4f} | {m['b_nls']:.4f} | {m['T_control']:.4f} "
                f"({m['rank_control']}) | {m['dT']:+.4f} | {m['d_excl']:.4f} | {m['rms_after']:.4f} |\n")
    f.write("\n## Contrôles et mesures\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(f"total {time.time() - T0:.0f}s")
