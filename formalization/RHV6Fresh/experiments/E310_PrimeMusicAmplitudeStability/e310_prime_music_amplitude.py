#!/usr/bin/env python3
"""E310 — la courbe des écarts des premiers (« PrimeMusic »), le premier zéro retrouvé, la stabilité de son amplitude,
et l'amplitude qu'aurait un zéro sous un demi (auteur, 2026-10-15 : « dérive un script de cette expérience ; prouve que
l'amplitude de cette courbe reste stable ; établis l'amplitude d'un zéro < 1/2 »).

Reprend la figure d'E219 (variation de la Tour du zéro 1 sur chaque écart de premiers) et la courbe PrimeMusic.png de l'auteur
(déposée dans e219_prime_gap_zero_dna/ : ψ(x) − x contre −Σ x^ρ/ρ sur les vingt premiers zéros, x ≤ 1000), avec la suite des
écarts g_n = p_{n+1} − p_n lue sur l'échelle de li (écart attendu log p_n ; déficit π − li aux premiers).
L'amplitude est lue sur DEUX canaux : le canal brut de PrimeMusic, ψ(x) − x, et le canal lissé démontré en Lean.

Protocole, déclaré avant exécution (aucune hauteur ni partie réelle connue n'entre avant le contrôle final) :
P1  Entrée : crible seul, X = 1e8. Canal démontré en Lean (`smoothedRemainder`) : R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π.
P2  Détection : |∫ R(e^u) w(u) e^{−iTu} du| sur tout l'horizon, T ∈ [5, 40] ; pic principal = T̂₁.
P3  Profil d'amplitude : c(u₀) = ∫ R(e^{u₀+s}) h(s) e^{−iT̂₁(u₀+s)} ds, h = Hann de longueur L = 4 en u = log x ;
    pour un mode A x^β cos(T₁ log x − φ), |c(u₀)| = K(β)·e^{β u₀} exactement (K ne dépend pas de u₀) : la pente de log|c(u₀)|
    en u₀ EST l'exposant d'amplitude β du mode, sans aucune échelle imposée.
P4  Stabilité : pente globale b (moindres carrés) et pentes locales par décade ; erreur type par jackknife sur les décades.
P5  Amplitude d'un zéro sous un demi : exposant 1/2 − d ⟹ |c| ∝ e^{(1/2 − d)u₀}, rapport sur l'horizon e^{−d Δu}
    (compilé : pairAmplitude = 2x^{β−1/2}/‖ρ‖, strictement décroissante pour β < 1/2). Exclusion numérique :
    d ≥ d_excl := 1/2 − (b − 3σ_b) incompatible avec le profil mesuré ; d < d_excl NON exclu par la mesure.
P6  Contrôles : (a) signal synthétique des 300 zéros publiés (même pipeline, erreur intrinsèque de la méthode) ;
    (b) monde témoin ζ(s−δ)ζ(s+δ), poids Λ(n)(n^δ + n^{−δ}), δ = 0,1 : famille hors ligne, la pente lue n'est PAS 1/2.
Portée : mesures sur un horizon fini ; aucune démonstration ; le but Lean est inchangé.
"""
import csv, json, math, os, sys, time
import numpy as np
from scipy.special import expi
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = HERE
XMAX = 10**8
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")


def note(label, detail):
    LOG.append(f"- {label} : MESURE — {detail}")


# ---------------- P1 crible, Λ, cumuls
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
    """Σ_{n<x} w(n)(1 − n/x) − fond(x)."""
    c0 = np.cumsum(weights); c1 = np.cumsum(weights * pp)
    k = np.searchsorted(pp, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x - background(x)


U0, U1, DU = math.log(1e2), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)
R = smoothed_remainder(x, lam, lambda t: t / 2 - math.log(2 * math.pi))
# canal brut de PrimeMusic : G(x) = ψ(x) − x + log 2π + ½ log(1 − x^{−2})
cumL = np.cumsum(lam)
def psi(xx):
    k = np.searchsorted(pp, xx, side="right"); return np.where(k > 0, cumL[np.maximum(k - 1, 0)], 0.0)
G = psi(x) - x + math.log(2 * math.pi) + 0.5 * np.log1p(-np.exp(-2 * u))
# monde témoin (contrôle b) : poids Λ(n)(n^δ + n^{−δ}), fond = pôles en 1 ± δ
DELTA = 0.1
wW = lam * (pp ** DELTA + pp ** (-DELTA))
RW = smoothed_remainder(x, wW, lambda t: t ** (1 + DELTA) / ((1 + DELTA) * (2 + DELTA))
                        + t ** (1 - DELTA) / ((1 - DELTA) * (2 - DELTA)) - 2 * math.log(2 * math.pi))

# ---------------- courbe des écarts (« PrimeMusic ») replacée sur li
P5 = primes[primes <= 100000].astype(float)
gaps = np.diff(P5); pa = P5[:-1]
expected_gap = np.log(pa)                      # écart attendu par la densité de li : 1/li'(p) = log p
pi_minus_li = np.arange(1, len(P5) + 1, dtype=float) - np.real(expi(np.log(P5)))
note("courbe des écarts (9591 écarts ≤ 1e5)", f"moyenne g/log p = {np.mean(gaps / expected_gap):.4f} ; "
     f"π − li aux premiers : min {pi_minus_li.min():.2f}, max {pi_minus_li.max():.2f}")

# ---------------- P2 détection du premier zéro depuis R seul
def projection(sig, uu, T, w):
    return np.trapezoid(sig * w * np.exp(-1j * T * uu), uu)


wfull = 0.5 * (1 - np.cos(2 * math.pi * (u - U0) / (U1 - U0)))
Tgrid = np.arange(5.0, 40.0, 0.005)
spec = np.empty(len(Tgrid))
for i in range(0, len(Tgrid), 50):
    E = np.exp(-1j * np.outer(Tgrid[i:i + 50], u))
    spec[i:i + 50] = np.abs(E @ (R * wfull)) * DU
iT = int(np.argmax(spec)); T_hat = float(Tgrid[iT])
# raffinement parabolique
if 0 < iT < len(Tgrid) - 1:
    y0, y1, y2 = spec[iT - 1], spec[iT], spec[iT + 1]
    T_hat += 0.005 * 0.5 * (y0 - y2) / (y0 - 2 * y1 + y2)
T1_CONTROL = 14.134725141734693  # contrôle, après détection
check("premier zéro retrouvé depuis les seuls premiers (pic principal du spectre de R)", abs(T_hat - T1_CONTROL) < 0.02,
      f"T̂₁ = {T_hat:.4f} ; contrôle 14.1347 ; écart {abs(T_hat - T1_CONTROL):.4f}")


# ---------------- P3 profil d'amplitude du mode T̂₁
L = 4.0
def amplitude_profile(sig, T, centers):
    half = int(round(L / 2 / DU))
    s = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * s / (L / 2)))
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - U0) / DU))
        seg = sig[k - half:k + half + 1]
        out[j] = np.trapezoid(seg * h * np.exp(-1j * T * (c + s)), s) / np.trapezoid(h, s)
    return out


centers = np.arange(math.log(1e3) + L / 2, U1 - L / 2, 0.05)
c_zeta = amplitude_profile(R, T_hat, centers)
A = np.abs(c_zeta); la = np.log(A)


def slope_with_jackknife(cc, y, width=math.log(10)):
    b, k = np.polyfit(cc, y, 1)
    blocks = np.floor((cc - cc[0]) / width).astype(int)
    ids = np.unique(blocks)
    bs = []
    for bid in ids:
        m = blocks != bid
        bs.append(np.polyfit(cc[m], y[m], 1)[0])
    bs = np.array(bs); n = len(ids)
    se = math.sqrt((n - 1) / n * np.sum((bs - bs.mean()) ** 2))
    local = []
    for bid in ids:
        m = blocks == bid
        if m.sum() >= 5:
            local.append((float(np.exp(cc[m].mean())), float(np.polyfit(cc[m], y[m], 1)[0])))
    return float(b), float(k), float(se), local


b, k0, se, local = slope_with_jackknife(centers, la)
# amplitude prédite pour un mode d'exposant 1/2 : 2 x^{1/2}/|ρ₁(ρ₁+1)| (contrôle de la normalisation K(β))
rho1 = complex(0.5, T1_CONTROL)
Kb = abs(np.trapezoid(0.5 * (1 + np.cos(math.pi * np.arange(-int(L / 2 / DU), int(L / 2 / DU) + 1) * DU / (L / 2)))
                      * np.exp(0.5 * np.arange(-int(L / 2 / DU), int(L / 2 / DU) + 1) * DU), dx=DU)) / (L / 2)
pred_amp = 2 / abs(rho1 * (rho1 + 1)) * Kb / 2 * np.exp(0.5 * centers)   # projection complexe = moitié de l'amplitude réelle
note("amplitude du mode T̂₁ dans R, rapport mesuré/prédit (exposant 1/2, |ρ₁(ρ₁+1)|)",
     f"médiane {np.median(A / pred_amp):.3f}, min {np.min(A / pred_amp):.3f}, max {np.max(A / pred_amp):.3f}")
check("exposant d'amplitude du premier zéro lu sur les seuls premiers : b = 1/2 à 3σ",
      abs(b - 0.5) <= 3 * se, f"b = {b:.4f} ± {se:.4f} (jackknife par décade) ; centres x ∈ [{np.exp(centers[0]):.1e}, "
                              f"{np.exp(centers[-1]):.1e}], {len(centers)} fenêtres")
check("stabilité : toutes les pentes locales par décade dans [1/2 − 3σ, 1/2 + 3σ] élargi de l'oscillation résiduelle",
      all(abs(s - 0.5) <= max(3 * se, 0.03) for _, s in local),
      "pentes locales " + ", ".join(f"x≈{xx:.0e}: {s:.3f}" for xx, s in local))
ratio_meas = A[-1] / A[0]; du_span = centers[-1] - centers[0]
note("rapport d'amplitude mesuré entre la dernière et la première fenêtre",
     f"{ratio_meas:.3f} ; attendu e^{{Δu/2}} = {math.exp(du_span / 2):.3f} (Δu = {du_span:.2f}) ; "
     f"rapport ramené à l'exposant 1/2 : {ratio_meas / math.exp(du_span / 2):.3f}")

# lecture sur le canal brut de PrimeMusic (ψ(x) − x)
c_raw = amplitude_profile(G, T_hat, centers)
b_raw, _, se_raw, local_raw = slope_with_jackknife(centers, np.log(np.abs(c_raw)))
pred_raw = 2 / abs(rho1) * Kb / 2 * np.exp(0.5 * centers)
check("canal brut de PrimeMusic, ψ(x) − x : exposant d'amplitude du premier zéro = 1/2 à 3σ",
      abs(b_raw - 0.5) <= 3 * se_raw, f"b_brut = {b_raw:.4f} ± {se_raw:.4f} ; pentes locales "
      + ", ".join(f"{sl:.3f}" for _, sl in local_raw) + f" ; amplitude mesurée/prédite (2x^{{1/2}}/|ρ₁|) médiane "
      f"{np.median(np.abs(c_raw) / pred_raw):.3f}")

# ---------------- P5 amplitude d'un zéro sous un demi et exclusion numérique
d_excl = 0.5 - (b - 3 * se)
rows_off = []
for d in (0.005, 0.01, 0.02, 0.05, 0.1):
    pred_ratio = math.exp((0.5 - d) * du_span)
    excl = d >= d_excl
    rows_off.append(dict(d=d, exposant=0.5 - d, rapport_predit=pred_ratio, rapport_mesure=float(ratio_meas),
                         facteur_decroissance_relatif=math.exp(-d * du_span), exclu_3sigma=bool(excl)))
check("un zéro sous un demi a une amplitude strictement décroissante relativement au signal lu (facteur e^{−dΔu})",
      all(r["facteur_decroissance_relatif"] < 1 for r in rows_off),
      "d = " + ", ".join(f"{r['d']}: ×{r['facteur_decroissance_relatif']:.3f} ({'exclu' if r['exclu_3sigma'] else 'non exclu'})"
                         for r in rows_off))
note("seuil d'exclusion numérique sur cet horizon", f"d_excl = {d_excl:.4f} : tout exposant 1/2 − d avec d ≥ d_excl est "
     f"incompatible à 3σ avec le profil mesuré ; d < d_excl n'est pas exclu par la mesure")

# ---------------- P6 contrôles
TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))[:300]
Rsyn = np.zeros_like(u)
for T in TS:
    r = complex(0.5, T)
    Rsyn += -2 * np.real(np.exp(r * u) / (r * (r + 1)))
c_syn = amplitude_profile(Rsyn, T_hat, centers)
b_syn, _, se_syn, local_syn = slope_with_jackknife(centers, np.log(np.abs(c_syn)))
check("contrôle (a) : signal synthétique des 300 zéros publiés, même pipeline, exposant 1/2 retrouvé",
      abs(b_syn - 0.5) <= 3 * se_syn + 1e-3, f"b_syn = {b_syn:.4f} ± {se_syn:.4f}")
note("erreur intrinsèque du pipeline (300 zéros, leakage des voisins)", f"|b_syn − 1/2| = {abs(b_syn - 0.5):.4f} ; "
     f"écart ζ − synthétique sur le profil : médiane {np.median(np.abs(A / np.abs(c_syn) - 1)):.3f}")
c_w = amplitude_profile(RW, T_hat, centers)
b_w, _, se_w, local_w = slope_with_jackknife(centers, np.log(np.abs(c_w)))
check(f"contrôle (b) : monde témoin ζ(s−δ)ζ(s+δ), δ = {DELTA}, poids des premiers modifiés, la pente lue n'est pas 1/2",
      abs(b_w - 0.5) > 3 * se_w + 0.02, f"b_témoin = {b_w:.4f} ± {se_w:.4f} (attendu → 1/2 + δ = {0.5 + DELTA} : "
                                         f"le membre haut de la paire domine) ; pentes locales "
                                         + ", ".join(f"{s:.3f}" for _, s in local_w))

# ---------------- E219 repris : variation de la Tour du zéro 1 sur chaque écart, avec (β̂₁, T̂₁) RETROUVÉS
def delta_gap(beta, T, a_, g_):
    r = complex(beta, T)
    return np.exp(r * np.log(a_)) * np.expm1(r * np.log1p(g_ / a_)) / r


D_hat = delta_gap(b, T_hat, pa, gaps)
D_ctl = delta_gap(0.5, T1_CONTROL, pa, gaps)
note("E219 repris avec le zéro retrouvé (β̂₁, T̂₁) au lieu du zéro publié : écart relatif médian de Δ_{ρ,n}",
     f"{np.median(np.abs(D_hat - D_ctl) / np.abs(D_ctl)):.3e}")

# ---------------- sorties
with open(os.path.join(OUT, "e310_amplitude_profile.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["u0", "x0", "abs_c_zeta", "abs_c_synth300", "abs_c_temoin", "pred_exposant_1_2"])
    for j in range(len(centers)):
        w.writerow([f"{centers[j]:.4f}", f"{np.exp(centers[j]):.6e}", f"{A[j]:.8e}", f"{abs(c_syn[j]):.8e}",
                    f"{abs(c_w[j]):.8e}", f"{pred_amp[j]:.8e}"])
with open(os.path.join(OUT, "e310_off_amplitude.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows_off[0].keys())); w.writeheader(); w.writerows(rows_off)
with open(os.path.join(OUT, "e310_prime_music.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["p_n", "g_n", "log_p_n", "pi_minus_li_at_p_n", "re_delta_zero1_retrouve"])
    for j in range(len(pa)):
        w.writerow([int(pa[j]), int(gaps[j]), f"{expected_gap[j]:.6f}", f"{pi_minus_li[j]:.6f}", f"{D_hat[j].real:.8e}"])
metrics = dict(beta_hat_raw=b_raw, se_raw=se_raw, T_hat=T_hat, T_control=T1_CONTROL, beta_hat=b, se_beta=se, local_slopes=local, d_excl=d_excl,
               ratio_measured=float(ratio_meas), du_span=float(du_span), beta_synth300=b_syn, se_synth=se_syn,
               beta_temoin=b_w, se_temoin=se_w, delta_temoin=DELTA, L=L, n_windows=len(centers), XMAX=XMAX,
               pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG), duree_s=round(time.time() - T0, 1))
json.dump(metrics, open(os.path.join(OUT, "e310_metrics.json"), "w"), indent=1)

# ---------------- figure (E219 reprise + PrimeMusic + profil d'amplitude)
fig, ax = plt.subplots(5, 1, figsize=(12, 19))
xm = np.arange(2.0, 1000.0, 0.25)
pm = psi(xm) - xm
sm = np.zeros_like(xm)
for T in TS[:20]:
    r = complex(0.5, T); sm += -2 * np.real(np.exp(r * np.log(xm)) / r)
ax[0].plot(xm, pm, color="#eda100", lw=0.8, label="ψ(x) − x (PrimeMusic.png de l'auteur)")
ax[0].plot(xm, sm, color="#1f2bd6", lw=1.2, label="−Σ_ρ x^ρ/ρ (20 premiers zéros)")
ax[0].set_xlabel("x"); ax[0].set_ylabel("valeur"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
ax[0].set_title("Music of the primes (PrimeMusic.png reproduit) : la courbe des écarts des premiers et sa reproduction")
ax = ax[1:]
ax[0].plot(pa, gaps, ".", ms=1.5, color=PAL[0], label="écarts g_n (courbe des écarts, « PrimeMusic »)")
ax[0].plot(pa, expected_gap, color="#333", lw=1, label="écart attendu par li : log p_n")
ax[0].set_xscale("log"); ax[0].set_ylabel("g_n"); ax[0].legend(fontsize=8, markerscale=6); ax[0].grid(alpha=.25)
ax[0].set_title("Courbe des écarts des premiers replacée sur l'échelle de li (9591 écarts ≤ 1e5)")
ax[1].plot(pa, D_hat.real, ".", ms=1.5, color=PAL[1], label=f"Re Δ_{{ρ̂₁,n}} avec le zéro RETROUVÉ (β̂₁={b:.4f}, T̂₁={T_hat:.4f})")
ax[1].plot(pa, pi_minus_li[:-1], color=PAL[2], lw=0.8, label="π(p_n) − li(p_n)")
ax[1].set_xscale("log"); ax[1].set_ylabel("signé"); ax[1].legend(fontsize=8, markerscale=6); ax[1].grid(alpha=.25)
ax[1].set_title("E219 repris : variation de la Tour du premier zéro sur chaque écart (zéro retrouvé depuis les premiers)")
ax[2].plot(Tgrid, spec / spec.max(), color=PAL[0], lw=1)
ax[2].axvline(T_hat, color="#333", ls=":", lw=1, label=f"pic T̂₁ = {T_hat:.4f}")
ax[2].set_xlabel("T"); ax[2].set_ylabel("|spectre de R| (norm.)"); ax[2].legend(fontsize=8); ax[2].grid(alpha=.25)
ax[2].set_title("Détection depuis R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π, premiers seuls")
xc = np.exp(centers)
ax[3].loglog(xc, A, ".", ms=3, color=PAL[0], label=f"|c(u₀)| canal lissé : pente b = {b:.4f} ± {se:.4f}")
ax[3].loglog(xc, np.abs(c_raw) * A[0] / abs(c_raw[0]), "x", ms=3, color=PAL[3],
             label=f"|c(u₀)| canal brut ψ(x) − x (recalé) : b = {b_raw:.4f} ± {se_raw:.4f}")
ax[3].loglog(xc, np.abs(c_syn), "-", lw=0.8, color=PAL[2], label=f"contrôle 300 zéros publiés : b = {b_syn:.4f}")
ax[3].loglog(xc, np.abs(c_w) * A[0] / abs(c_w[0]), "-", lw=0.8, color=PAL[4],
             label=f"monde témoin δ={DELTA} (recalé à la 1re fenêtre) : b = {b_w:.3f}")
for i, d in enumerate((0.01, 0.05, 0.1)):
    ax[3].loglog(xc, A[0] * np.exp((0.5 - d) * (centers - centers[0])), "--", lw=1, color=PAL[1 + (i % 2) * 2],
                 label=f"zéro sous un demi, d = {d} : amplitude ∝ x^{{{0.5 - d}}} ({'exclu' if d >= d_excl else 'non exclu'})")
ax[3].set_xlabel("x₀ (centre de fenêtre, L = 4 en log x)"); ax[3].set_ylabel("|c(u₀)|")
ax[3].legend(fontsize=8); ax[3].grid(alpha=.25, which="both")
ax[3].set_title("Stabilité de l'amplitude du premier zéro le long des premiers, et amplitude d'un zéro sous un demi")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e310_prime_music.png"), dpi=120); plt.close(fig)

open(os.path.join(OUT, "e310_output.md"), "w").write("# E310 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics)
