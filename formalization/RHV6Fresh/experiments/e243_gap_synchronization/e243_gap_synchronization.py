#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E243 -- synchronisation par écart : loi par écart de la formule explicite (aucune normalisation).
Déterministe. Zéros d'Odlyzko publiés (5000). Aucun fichier Lean touché."""
import os, sys, time, json, csv
import numpy as np
from scipy import special, integrate, stats
from scipy.signal import find_peaks
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data", "odlyzko_zeros1_first5000.txt")
os.chdir(HERE)
BLUE, ORANGE, TEAL, PURPLE, GRAY = "#2a6fdb", "#e8710a", "#1a9e77", "#7a5195", "#888888"
plt.rcParams.update({"font.size": 9, "axes.linewidth": 0.6, "axes.grid": True, "grid.alpha": 0.18,
                     "grid.linewidth": 0.4, "lines.linewidth": 1.0, "axes.spines.top": False,
                     "axes.spines.right": False, "legend.frameon": False})

LOG = []          # lignes de e243_output.md
METR = {}         # métriques JSON
STATUS = []       # (test, statut, texte)


def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.append(s)


def status(test, st, txt):
    STATUS.append((test, st, txt))
    P(f"[{st}] {test} : {txt}")


def savefig(fig, name):
    fig.savefig(name + ".png", dpi=160, bbox_inches="tight")
    fig.savefig(name + ".svg", bbox_inches="tight")
    plt.close(fig)


def csvw(name, header, rows):
    with open(name, "w", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)


# ------------------------------------------------------------------ données
Tz = np.loadtxt(DATA)
assert len(Tz) == 5000
rho = 0.5 + 1j * Tz
NS = [10, 100, 1000, 5000]
LIM = 12000
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PR = np.nonzero(sv)[0]
Lam = np.zeros(LIM + 1)
for p in PR:
    q = p
    while q <= LIM:
        Lam[q] = np.log(p); q *= p
nn = np.arange(LIM + 1)
psi_cum = np.cumsum(Lam)
psi0 = psi_cum - Lam / 2
wJ = np.zeros(LIM + 1); wJ[2:] = Lam[2:] / np.log(nn[2:])
J0 = np.cumsum(wJ) - wJ / 2


def gaps(limit):
    i = np.nonzero(PR[:-1] < limit)[0]
    return PR[i].astype(float), PR[i + 1].astype(float)


def Delta(r, p, q):
    """Delta[gap, zéro] = (e^{r b} - e^{r a})/r, a=log p, b=log q."""
    a = np.log(p)[:, None]; b = np.log(q)[:, None]
    return (np.exp(r[None, :] * b) - np.exp(r[None, :] * a)) / r[None, :]


def C_psi(p, q):
    ip, iq = p.astype(int), q.astype(int)
    dpsi = psi0[iq] - psi0[ip]
    lt = 0.5 * (np.log(1 - q ** -2.0) - np.log(1 - p ** -2.0))
    return (q - p) - dpsi - lt


def partial_sums(M, Ns, T=Tz):
    """M[gap,j] réel. Retourne dict N -> (brut, Cesàro 1-T_j/T_N)."""
    cs = np.cumsum(M, axis=1); cT = np.cumsum(M * T[None, :], axis=1)
    out = {}
    for N in Ns:
        raw = cs[:, N - 1]
        ces = cs[:, N - 1] - cT[:, N - 1] / T[N - 1]
        out[N] = (raw, ces)
    return out


def errstats(S, C):
    e = np.abs(S - C)
    rel = e / np.maximum(np.abs(C), 1e-12)
    return dict(med_abs=float(np.median(e)), max_abs=float(e.max()), med_rel=float(np.median(rel)),
                p90_rel=float(np.percentile(rel, 90)), med_err_over_gap=None)


pA, qA = gaps(2000)
pB, qB = gaps(10000)
CA, CB = C_psi(pA, qA), C_psi(pB, qB)

# ============================================================ T1 formes closes
P("# E243 -- synchronisation par écart (aucune normalisation)\n")
P("## T1 formes closes")
rng = np.random.default_rng(243)
errs_c, errs_s, errs_q, errs_u = [], [], [], []
xg, wg = np.polynomial.legendre.leggauss(300)
for _ in range(300):
    beta = rng.uniform(0.05, 1.3); T = rng.uniform(0.5, 300); a = rng.uniform(0.3, 8); h = rng.uniform(0.002, 0.25) / 2
    b = a + 2 * h; m = (a + b) / 2; r = beta + 1j * T
    val = (np.exp(r * b) - np.exp(r * a)) / r
    v2 = 2 * h * np.exp(r * m) * np.sinh(r * h) / (r * h)
    t = m + h * xg; vq = h * np.sum(wg * np.exp(r * t))
    L1 = (np.exp(beta * b) - np.exp(beta * a)) / beta
    errs_c.append(abs(val - v2) / abs(val)); errs_q.append(abs(val - vq) / abs(val))
    errs_s.append(abs(val - vq) / L1)
    th = rng.uniform(-3, 3)
    u1 = (np.exp(1j * (T * b - th)) - np.exp(1j * (T * a - th))) / (1j * T)
    u2 = 2 * h * np.sinc(T * h / np.pi) * np.exp(1j * (T * m - th))
    u3 = h * np.sum(wg * np.exp(1j * (T * t - th)))
    errs_u.append(max(abs(u1 - u2), abs(u1 - u3)) / abs(u1))
mx = dict(closed_vs_sinh=max(errs_c), closed_vs_quad=max(errs_q), closed_vs_quad_L1=max(errs_s), unit_sinc=max(errs_u))
METR["T1"] = mx
ok1 = all(v < 1e-10 for v in mx.values())
status("T1", "PASS" if ok1 else "FAIL", "erreurs relatives max " + ", ".join(f"{k}={v:.2e}" for k, v in mx.items()))

# ============================================================ T2 loi par écart (canal psi)
P("\n## T2 loi par écart, canal psi : S_N(n) = sum_{j<=N} 2 Re Delta_{rho_j,n}  contre  C_n")
MB = np.empty((len(pB), 5000))
for i0 in range(0, len(pB), 200):
    MB[i0:i0 + 200] = 2 * Delta(rho, pB[i0:i0 + 200], qB[i0:i0 + 200]).real
PSB = partial_sums(MB, NS)
nA = len(pA)
t2 = {}
rows_t2 = []
for lab, sl, C in (("p<2000", slice(0, nA), CA), ("p<1e4", slice(0, len(pB)), CB)):
    P(f"\nEnsemble {lab} ({C.size} écarts) ; |C_n| médian = {np.median(np.abs(C)):.3f}, C_n médian = {np.median(C):.3f}, "
      f"écart g_n médian = {np.median((qB-pB)[sl]):.1f}")
    P("N | variante | med|S-C| | max|S-C| | med rel | p90 rel")
    for N in NS:
        for vi, v in enumerate(("brut", "Cesàro")):
            S = PSB[N][vi][sl]
            st = errstats(S, C)
            t2[f"{lab}|{N}|{v}"] = st
            P(f"{N} | {v} | {st['med_abs']:.4f} | {st['max_abs']:.3f} | {st['med_rel']:.4f} | {st['p90_rel']:.4f}")
            rows_t2.append([lab, N, v, st["med_abs"], st["max_abs"], st["med_rel"], st["p90_rel"]])
csvw("t2_erreur_par_N.csv", ["ensemble", "N", "variante", "med_abs", "max_abs", "med_rel", "p90_rel"], rows_t2)
csvw("t2_ecarts_p_lt_2000.csv", ["p", "q", "g", "C_n"] + [f"S_{N}_{v}" for N in NS for v in ("brut", "ces")],
     [[pA[i], qA[i], qA[i] - pA[i], CA[i]] + [PSB[N][vi][i] for N in NS for vi in (0, 1)] for i in range(nA)])
METR["T2"] = t2
mA = [t2[f"p<2000|{N}|Cesàro"]["med_abs"] for N in NS]
okT2 = mA[3] < mA[1] < mA[0] and t2["p<2000|5000|Cesàro"]["med_rel"] < 0.05
status("T2", "PASS" if okT2 else "FAIL",
       f"médiane |S-C| (Cesàro, p<2000) N=10,100,1000,5000 : " + ", ".join(f"{x:.4f}" for x in mA) +
       f" ; erreur relative médiane à N=5000 : {t2['p<2000|5000|Cesàro']['med_rel']:.4f}"
       f" (brut {t2['p<2000|5000|brut']['med_rel']:.4f}) ; critère : décroissance N=10>100>5000 et rel<5 %")

# ============================================================ T3 canal J
P("\n## T3 loi par écart, canal J (comptage / li), quadrature de Gauss-Legendre en t")
p3, q3 = gaps(500)
a3, b3 = np.log(p3), np.log(q3)
li = lambda x: special.expi(np.log(x))
corr_int = np.array([integrate.quad(lambda t: 1 / (t * (t * t - 1) * np.log(t)), p, q, epsabs=1e-14, epsrel=1e-13)[0]
                     for p, q in zip(p3, q3)])
CJ = li(q3) - li(p3) - (J0[q3.astype(int)] - J0[p3.astype(int)]) - corr_int
M3 = np.empty((len(p3), 5000))
for i in range(len(p3)):
    h = (b3[i] - a3[i]) / 2; m = (a3[i] + b3[i]) / 2
    nq = int(1.3 * Tz[-1] * h) + 64
    x, w = np.polynomial.legendre.leggauss(nq)
    t = m + h * x
    E = np.exp(np.outer(t, rho)) / t[:, None]
    M3[i] = 2 * (h * (w @ E)).real
PS3 = partial_sums(M3, NS)
t3 = {}
P(f"{len(p3)} écarts p<500 ; C^J médian = {np.median(CJ):.4f}")
P("N | variante | med|S-C| | max|S-C| | med rel | p90 rel")
for N in NS:
    for vi, v in enumerate(("brut", "Cesàro")):
        st = errstats(PS3[N][vi], CJ); t3[f"{N}|{v}"] = st
        P(f"{N} | {v} | {st['med_abs']:.5f} | {st['max_abs']:.4f} | {st['med_rel']:.4f} | {st['p90_rel']:.4f}")
csvw("t3_canal_J.csv", ["p", "q", "C_J"] + [f"S_{N}_{v}" for N in NS for v in ("brut", "ces")],
     [[p3[i], q3[i], CJ[i]] + [PS3[N][vi][i] for N in NS for vi in (0, 1)] for i in range(len(p3))])
METR["T3"] = t3
m3 = [t3[f"{N}|Cesàro"]["med_abs"] for N in NS]
ok3 = m3[3] < m3[1] < m3[0] and t3["5000|Cesàro"]["med_rel"] < 0.1
status("T3", "PASS" if ok3 else "FAIL", "médiane |S-C^J| (Cesàro) N=10,100,1000,5000 : " + ", ".join(f"{x:.5f}" for x in m3) +
       f" ; relatif médian N=5000 : {t3['5000|Cesàro']['med_rel']:.4f} ; critère décroissance + rel<10 %")

# ============================================================ T4 filtre sinc/sinh
P("\n## T4 filtre sinh/sinc : |Delta| = e^{m/2} 2h |sinh(rho h)/(rho h)|")
aB, bB = np.log(pB), np.log(qB); mB = (aB + bB) / 2; hB = (bB - aB) / 2
absD = np.empty_like(MB)
for i0 in range(0, len(pB), 200):
    absD[i0:i0 + 200] = np.abs(Delta(rho, pB[i0:i0 + 200], qB[i0:i0 + 200]))
rh = rho[None, :] * hB[:, None]
closed = np.exp(mB / 2)[:, None] * 2 * hB[:, None] * np.abs(np.sinh(rh) / rh)
err4_direct = float(np.max(np.abs(closed - absD) / absD))   # bruit d'annulation de la différence e^{rb}-e^{ra}
import mpmath as mp
mp.mp.dps = 40
rs4 = np.random.default_rng(4); err4 = 0.0
for _ in range(300):
    i, j = int(rs4.integers(len(pB))), int(rs4.integers(5000))
    r_ = mp.mpf(1) / 2 + 1j * mp.mpf(float(Tz[j])); a_, b_ = mp.mpf(float(aB[i])), mp.mpf(float(bB[i]))  # mêmes abscisses flottantes : on teste la formule, pas log
    ex = abs((mp.e ** (r_ * b_) - mp.e ** (r_ * a_)) / r_)
    err4 = max(err4, float(abs(ex - closed[i, j]) / (np.exp(mB[i] / 2) * 2 * hB[i])))
P(f"formule fermée vs mpmath (40 chiffres, 300 entrées) : erreur max relative à l'échelle e^{{m/2}} 2h du filtre (mêmes abscisses a,b en double) {err4:.2e} ; différence directe en double vs formule fermée : {err4_direct:.1e} (annulation numérique de la différence)")
cut = np.pi / hB
mask = Tz[None, :] < cut[:, None]
frac = (absD * mask).sum(1) / absD.sum(1)
low = Tz[None, :] < (0.1 / hB)[:, None]
flat = absD / ((qB - pB) * pB ** -0.5)[:, None]
flat_med = float(np.median(flat[low])); flat_rng = (float(np.percentile(flat[low], 5)), float(np.percentile(flat[low], 95)))
nz_below = mask.sum(1)
P(f"coupure pi/h (~2 pi p/g) : médiane {np.median(cut):.0f}, min {cut.min():.0f}, max {cut.max():.0f} ; zéros sous la coupure : médiane {np.median(nz_below):.0f}")
P(f"fraction de sum_j|Delta_j| venant de T_j<pi/h : médiane {np.median(frac):.3f}, quartiles {np.percentile(frac,25):.3f}/{np.percentile(frac,75):.3f}, min {frac.min():.3f}")
P(f"poids plat T<0.1/h : |Delta|/(g p^-1/2) médian {flat_med:.4f} (5-95 % : {flat_rng[0]:.3f}-{flat_rng[1]:.3f})")
fr_bins = {}
for lo, hi in ((2, 100), (100, 1000), (1000, 10000)):
    s = (pB >= lo) & (pB < hi); fr_bins[f"{lo}-{hi}"] = float(np.median(frac[s])) if s.any() else None
P("fraction médiane par tranche de p : " + str(fr_bins))
METR["T4"] = dict(closed_form_err=err4, direct_difference_err=err4_direct, frac_median=float(np.median(frac)), frac_min=float(frac.min()),
                  flat_ratio_median=flat_med, cutoff_median=float(np.median(cut)), frac_by_p=fr_bins)
csvw("t4_fraction_sous_coupure.csv", ["p", "q", "pi_sur_h", "n_zeros_sous_coupure", "fraction"],
     [[pB[i], qB[i], cut[i], int(nz_below[i]), frac[i]] for i in range(len(pB))])
status("T4", "PASS" if err4 < 1e-12 else "FAIL", f"formule fermée exacte vs mpmath ({err4:.1e}) ; fraction de sum|Delta| sous T<pi/h : médiane {np.median(frac):.3f} "
       f"(MESURE) ; poids ~ g p^-1/2 (rapport médian {flat_med:.3f}) sous 0.1/h")

# fig1
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), gridspec_kw={"width_ratios": [1.6, 1]})
ext = ax[0].pcolormesh(Tz, np.log10(pB), np.log10(absD), shading="auto", cmap="viridis", rasterized=True)
pp = np.logspace(np.log10(2), 4, 200)
ax[0].scatter(np.minimum(cut, Tz[-1] * 2), np.log10(pB), s=2, color="white", lw=0, label=r"coupure $T=\pi/h_n$ (par écart)")
ax[0].plot(2 * np.pi * pp / np.log(pp), np.log10(pp), color=ORANGE, lw=1.1, ls="--", label=r"$2\pi p/\log p$")
ax[0].set_xlim(0, Tz[-1]); ax[0].set_xlabel("ordonnée du zéro $T_j$"); ax[0].set_ylabel(r"$\log_{10} p_n$ (écart $[p_n,p_{n+1}]$)")
ax[0].set_title(r"$\log_{10}|\Delta_{\rho_j,n}|$ brut (aucune normalisation)")
cb = fig.colorbar(ext, ax=ax[0], pad=0.01); cb.set_label(r"$\log_{10}|\Delta|$"); ax[0].legend(loc="lower right", facecolor="black", framealpha=0.7, labelcolor="white")
ax[1].scatter(pB, frac, s=3, color=BLUE, alpha=0.5, label="écarts $p<10^4$")
ax[1].set_xscale("log"); ax[1].set_xlabel("$p_n$"); ax[1].set_ylabel(r"part de $\sum_j|\Delta_j|$ avec $T_j<\pi/h_n$")
ax[1].set_title("part du filtre sous la coupure"); ax[1].legend()
savefig(fig, "fig1_filtre_sinc")

# ============================================================ T5a battements vs superposition linéaire
P("\n## T5a battements : intensité |sum_j Delta_j|^2 = diagonale + termes croisés (N=300, p<2000)")
N5 = 300
D5 = Delta(rho[:N5], pA, qA)
Sc = D5.sum(1); S5 = 2 * Sc.real
diag = (np.abs(D5) ** 2).sum(1); inten = np.abs(Sc) ** 2; cross = inten - diag
def corr(x, y):
    return float(stats.pearsonr(x, y)[0]), float(stats.spearmanr(x, y)[0])
cs_ = {k: corr(v, CA) for k, v in dict(S_N_lineaire=S5, croise=cross, diagonale=diag, intensite=inten).items()}
for k, (pr, sr) in cs_.items():
    P(f"corr(C_n, {k}) : Pearson {pr:+.3f}, Spearman {sr:+.3f}")
# régression linéaire de C sur S: pente
slope, icpt, r, *_ = stats.linregress(S5, CA)
P(f"régression C_n = a S_N + b : a={slope:.3f}, b={icpt:.3f}, R^2={r*r:.3f}")
r2_cross = stats.linregress(cross, CA)[2] ** 2
P(f"R^2 de C_n sur le terme croisé : {r2_cross:.3f}")
METR["T5a"] = dict(corr=cs_, slope=float(slope), R2_S=float(r * r), R2_cross=float(r2_cross))
ok5a = abs(cs_["S_N_lineaire"][0]) > 0.9 and abs(cs_["croise"][0]) < abs(cs_["S_N_lineaire"][0])
status("T5a", "PASS" if ok5a else "FAIL", f"C_n est linéaire en S_N (Pearson {cs_['S_N_lineaire'][0]:+.3f}, R^2={r*r:.3f}) ; croisé : {cs_['croise'][0]:+.3f}, "
       f"diagonale : {cs_['diagonale'][0]:+.3f} ; critère : |corr(S)|>0.9 et |corr(croisé)|<|corr(S)|")

# ============================================================ T5b contacts
P("\n## T5b contacts C_k(j)=exp((theta_j+k pi)/T_j), theta=arctan(2T) (N=1000, p<2000)")
N5b = 1000
Tj = Tz[:N5b]; th = np.arctan(2 * Tj)
aA, bA = np.log(pA)[:, None], np.log(qA)[:, None]
kmin = np.ceil((Tj[None, :] * aA - th[None, :]) / np.pi)
tk = (th[None, :] + kmin * np.pi) / Tj[None, :]
has = tk < bA
M5 = 2 * Delta(rho[:N5b], pA, qA).real
S_has = (M5 * has).sum(1); S_no = (M5 * ~has).sum(1); S_all = M5.sum(1)
share_zeros = float(has.mean())
share_amp = float(np.mean(np.abs(S_has) / (np.abs(S_has) + np.abs(S_no) + 1e-300)))
# part de sum|M| portée par les zéros avec contact
share_L1 = float(np.mean((np.abs(M5) * has).sum(1) / np.abs(M5).sum(1)))
sg = lambda x: float(np.mean(np.sign(x) == np.sign(CA)))
rg = np.random.default_rng(5)
null_corr, null_sign, null_err = [], [], []
for _ in range(50):
    R = np.zeros_like(has)
    for i in range(nA):
        R[i, rg.choice(N5b, int(has[i].sum()), replace=False)] = True
    Sr = (M5 * R).sum(1)
    null_corr.append(np.corrcoef(Sr, CA)[0, 1]); null_sign.append(sg(Sr)); null_err.append(np.median(np.abs(Sr - CA)))
c_has, c_no = np.corrcoef(S_has, CA)[0, 1], np.corrcoef(S_no, CA)[0, 1]
P(f"fraction (gap,zéro) avec contact dans l'écart : {share_zeros:.3f} ; part de sum|2Re Delta| sur ces zéros : {share_L1:.3f} (si aucun lien : ~{share_zeros:.3f})")
P(f"corr(C_n, S_contact) = {c_has:+.3f} ; corr(C_n, S_sans) = {c_no:+.3f} ; corr(C_n, S_total) = {np.corrcoef(S_all,CA)[0,1]:+.3f}")
P(f"accord de signe avec C_n : contact {sg(S_has):.3f}, sans {sg(S_no):.3f}, total {sg(S_all):.3f}")
P(f"médiane |S-C| : contact {np.median(np.abs(S_has-CA)):.3f}, sans {np.median(np.abs(S_no-CA)):.3f}, total {np.median(np.abs(S_all-CA)):.3f}")
P(f"hasard (sous-ensembles aléatoires de même taille, 50 tirages) : corr {np.mean(null_corr):+.3f}±{np.std(null_corr):.3f}, signe {np.mean(null_sign):.3f}, med|S-C| {np.mean(null_err):.3f}")
METR["T5b"] = dict(share_zeros=share_zeros, share_L1=share_L1, corr_has=float(c_has), corr_no=float(c_no),
                   sign_has=sg(S_has), sign_no=sg(S_no), sign_all=sg(S_all),
                   med_err_has=float(np.median(np.abs(S_has - CA))), med_err_no=float(np.median(np.abs(S_no - CA))),
                   null_corr=float(np.mean(null_corr)), null_sign=float(np.mean(null_sign)))
specific = (c_has - np.mean(null_corr)) > 3 * np.std(null_corr) and c_has > 0.9
status("T5b", "MESURE", f"contacts dans l'écart : corr(C, S_contact)={c_has:+.3f} contre hasard {np.mean(null_corr):+.3f}±{np.std(null_corr):.3f} ; "
       f"signe {sg(S_has):.2f} (hasard {np.mean(null_sign):.2f}) ; la somme complète est nécessaire (corr {np.corrcoef(S_all,CA)[0,1]:+.3f}) ; "
       f"contact porte C spécifiquement : {'OUI' if specific else 'NON'}")

# fig5
fig, ax = plt.subplots(1, 3, figsize=(12, 3.8))
ax[0].scatter(S5, CA, s=6, color=BLUE, label="$S_{300}(n)$ (linéaire)")
lim = [min(CA.min(), S5.min()), max(CA.max(), S5.max())]; ax[0].plot(lim, lim, color=GRAY, lw=0.7, label="$S=C$")
ax[0].set_xlabel(r"$S_N(n)=\sum_{j\leq N}2\mathrm{Re}\,\Delta_{\rho_j,n}$"); ax[0].set_ylabel("$C_n$ (explicite)"); ax[0].set_title("superposition linéaire"); ax[0].legend()
ax[1].scatter(cross, CA, s=6, color=ORANGE, label="terme croisé $|S|^2-\\sum|\\Delta|^2$")
ax[1].set_xscale("symlog", linthresh=10); ax[1].set_xlabel("terme croisé (battements, symlog)"); ax[1].set_ylabel("$C_n$"); ax[1].set_title(f"battements : Pearson {cs_['croise'][0]:+.2f}"); ax[1].legend()
ax[2].scatter(S_has, CA, s=6, color=TEAL, label="zéros avec contact")
ax[2].scatter(S_no, CA, s=6, color=PURPLE, alpha=0.6, label="zéros sans contact")
ax[2].set_xlabel("somme partielle ($N=1000$)"); ax[2].set_ylabel("$C_n$"); ax[2].set_title("contacts"); ax[2].legend()
savefig(fig, "fig5_mecanisme")

# ============================================================ T5c synchronisation distributionnelle
P("\n## T5c synchronisation distributionnelle : F_X(t)=e^{t/2} sum_j 2cos(T_j t) e^{-T_j^2/2X^2}")
tt_lo, tt_hi = 0.5, np.log(200)
pw = [n for n in range(2, 260) if Lam[n] > 0]
logpw = np.log(pw); lampw = Lam[pw]
res5c = {}; keep = {}
for X in (300, 800, 1500):
    dt = 1 / (8 * X)
    t = np.arange(tt_lo, tt_hi, dt)
    wts = np.exp(-Tz ** 2 / (2 * X * X))
    F = np.empty_like(t)
    for i0 in range(0, len(t), 4000):
        F[i0:i0 + 4000] = (np.cos(np.outer(t[i0:i0 + 4000], Tz)) @ (2 * wts))
    F *= np.exp(t / 2)
    G = lambda u: X / np.sqrt(2 * np.pi) * np.exp(-X * X * u * u / 2)
    smooth = np.exp(t) * np.exp(1 / (8 * X * X)) - 1 / (np.exp(2 * t) - 1)
    spikes = np.zeros_like(t)
    for n, ln, la in zip(pw, logpw, lampw):
        s = np.abs(t - ln) < 8 / X
        spikes[s] += la * np.exp((t[s] - ln) / 2) * G(t[s] - ln)   # e^{t/2} * Lam n^{-1/2} G(t - log n)
    R = smooth - spikes
    resid = F - R
    far = np.ones_like(t, bool)
    for ln in logpw: far &= np.abs(t - ln) > 6 / X
    rel_far = float(np.sqrt(np.mean(resid[far] ** 2)) / np.sqrt(np.mean(F[far] ** 2))) if far.any() else None
    rel_all = float(np.sqrt(np.mean(resid ** 2) / np.mean(F ** 2)))
    # pics
    off, ratio, ratio_pred, iso = [], [], [], []
    for n, ln, la in zip(pw, logpw, lampw):
        if ln < tt_lo + 3 / X or ln > tt_hi - 3 / X: continue
        s = np.abs(t - ln) < 1.5 / X
        k = np.argmin(F[s]); tk_ = t[s][k]
        off.append((tk_ - ln) * X)
        ip = np.argmin(np.abs(t - ln))
        ratio_pred.append(-(F[ip] - smooth[ip]) / R_sp if (R_sp := -(R[ip] - smooth[ip])) != 0 else np.nan)
        isolated = np.min(np.abs(logpw[logpw != ln] - ln)) > 6 / X
        iso.append(isolated)
        ratio.append(-(F[ip] - smooth[ip]) / (la * X / np.sqrt(2 * np.pi)))
    off, ratio, ratio_pred, iso = map(np.array, (off, ratio, ratio_pred, iso))
    res5c[X] = dict(n_spikes=int(len(off)), n_isolated=int(iso.sum()), med_abs_offset_in_1_over_X=float(np.median(np.abs(off))),
                    med_ratio_full=float(np.median(ratio_pred)), min_ratio_full=float(np.nanmin(ratio_pred)), max_ratio_full=float(np.nanmax(ratio_pred)),
                    med_ratio_isolated_vs_LamX=float(np.median(ratio[iso])) if iso.any() else None,
                    rel_resid_far=rel_far, rel_resid_all=rel_all,
                    smooth_part_mean_F_over_expt=float(np.mean(F[far] / np.exp(t[far])))) 
    P(f"X={X}: grille {len(t)} points ; {len(off)} puissances de premiers (log n dans la fenêtre, {int(iso.sum())} isolées) ; "
      f"décalage médian du minimum {res5c[X]['med_abs_offset_in_1_over_X']:.3f}/X ; hauteur mesurée/hauteur prédite (RHS complet) médiane {res5c[X]['med_ratio_full']:.3f} "
      f"[{res5c[X]['min_ratio_full']:.3f},{res5c[X]['max_ratio_full']:.3f}] ; hauteur isolée/(Lambda X/sqrt(2 pi)) médiane {res5c[X]['med_ratio_isolated_vs_LamX']} ; "
      f"résidu RMS rel. hors pics {rel_far:.4f}, total {rel_all:.4f} ; <F/e^t> hors pics {res5c[X]['smooth_part_mean_F_over_expt']:.4f}")
    keep[X] = (t, F, R, smooth, ratio_pred, lampw, logpw)
METR["T5c"] = {str(k): v for k, v in res5c.items()}
ok5c = all(v["med_abs_offset_in_1_over_X"] < 0.5 for v in res5c.values()) and all(abs(v["med_ratio_full"] - 1) < 0.1 for v in res5c.values())
status("T5c", "PASS" if ok5c else "FAIL", "positions des pics à log p^k (décalage médian "
       + ", ".join(f"{res5c[X]['med_abs_offset_in_1_over_X']:.2f}/X" for X in res5c) + ") ; hauteurs mesurées/prédites médianes "
       + ", ".join(f"{res5c[X]['med_ratio_full']:.3f}" for X in res5c) + " (X=300,800,1500) ; zéros tronqués à 5000 (T<=5447) ; critère décalage<0.5/X et |rapport-1|<10 %")

fig = plt.figure(figsize=(12, 8)); gs = fig.add_gridspec(2, 3, height_ratios=[1, 1.1], hspace=0.35)
t, F, R, smooth, rp, lp, lg = keep[800]
a0 = fig.add_subplot(gs[0, :])
a0.plot(t, F, color=BLUE, lw=0.6, label=r"somme brute $F_X(t)$, $X=800$")
a0.plot(t, smooth, color=GRAY, lw=1, ls="--", label=r"fond lisse $e^{t}$ (positif)")
a0.vlines(lg[(lg > tt_lo) & (lg < tt_hi)], -1, 0, color=ORANGE, lw=0.6)
a0.plot([], [], color=ORANGE, label=r"$\log p^k$")
a0.set_ylim(-60, 220); a0.set_xlabel(r"$t=\log x$"); a0.set_ylabel(r"$\sum_\rho e^{\rho t}$ lissé"); a0.legend(loc="upper left", ncol=3)
a0.set_title("synchronisation : biais positif $e^t$, pointes négatives en $\\log p^k$")
for j, (X, zl) in enumerate(((300, (2.55, 3.05)), (800, (2.55, 3.05)), (1500, (2.55, 3.05)))):
    ax = fig.add_subplot(gs[1, j]); tX, FX, RX, sX, *_ = keep[X]
    s = (tX > zl[0]) & (tX < zl[1])
    ax.plot(tX[s], FX[s], color=BLUE, lw=0.7, label="somme sur 5000 zéros"); ax.plot(tX[s], RX[s], color=ORANGE, lw=0.7, ls="--", label="côté premiers")
    ax.vlines([l for l in lg if zl[0] < l < zl[1]], FX[s].min(), FX[s].min() * 0.9, color=TEAL, lw=1)
    ax.set_title(f"$X={X}$ (zoom)"); ax.set_xlabel("$t$"); 
    if j == 0:
        ax.set_ylabel("valeur brute"); hh = ax.get_legend_handles_labels()
fig.legend(*hh, loc="lower center", ncol=2, bbox_to_anchor=(0.5, -0.02))
savefig(fig, "fig3_synchronisation_distributionnelle")

# ============================================================ T5d Landau
P("\n## T5d biais de Landau : L_X(x)=sum_{T_j<=X} cos(T_j log x)  contre  -(X/2pi) Lambda(x)/sqrt(x)")
Xgrid = np.linspace(500, 5447, 60); idxX = np.searchsorted(Tz, Xgrid, side="right")
def Lslope(x):
    cs = np.cumsum(np.cos(Tz * np.log(x)))
    L = cs[idxX - 1]
    sl, ic = np.polyfit(Xgrid, L, 1)
    return sl, L
pwl = [n for n in range(2, 201) if Lam[n] > 0]
rows5d = []; pr_ratio = []
for x in pwl:
    sl, L = Lslope(x); pred = -Lam[x] / (2 * np.pi * np.sqrt(x))
    rows5d.append(["puissance_de_premier", x, Lam[x], sl, pred, sl / pred, 0.0]); pr_ratio.append(sl / pred)
mid = []; mid_u = []; mid_x = []
PW = np.array([n for n in range(2, LIM) if Lam[n] > 0]); LPW = np.log(PW)
for p, q in zip(*gaps(1000)):
    x = (p + q) / 2
    if x == int(x) and Lam[int(x)] > 0: continue
    sl, L = Lslope(x); lam_hat = -2 * np.pi * np.sqrt(x) * sl
    u = float(np.min(np.abs(np.log(x) - LPW)))
    mid.append(lam_hat); mid_u.append(u); mid_x.append(x); rows5d.append(["milieu_d_ecart", x, 0.0, sl, 0.0, lam_hat, u])
mid = np.array(mid); mid_u = np.array(mid_u); mid_x = np.array(mid_x); pr_ratio = np.array(pr_ratio)
lam_hat_pr = np.array([-2 * np.pi * np.sqrt(r[1]) * r[3] for r in rows5d if r[0] == "puissance_de_premier"])
lam_true = np.array([r[2] for r in rows5d if r[0] == "puissance_de_premier"])
P(f"{len(pwl)} puissances de premiers : pente mesurée/prédite médiane {np.median(pr_ratio):.4f}, min {pr_ratio.min():.3f}, max {pr_ratio.max():.3f}")
P(f"Lambda estimé (= -2 pi sqrt(x) pente) vs Lambda : erreur abs médiane {np.median(np.abs(lam_hat_pr-lam_true)):.4f}, max {np.abs(lam_hat_pr-lam_true).max():.4f}")
P(f"{len(mid)} milieux d'écart (non puissances de premiers) : Lambda estimé médiane {np.median(mid):+.4f}, |.| médiane {np.median(np.abs(mid)):.4f}, max |.| {np.abs(mid).max():.4f} (Lambda minimal des puissances de premiers : {np.log(2):.3f})")
res_ = mid_u >= 2 * np.pi / 500
P(f"milieux résolus (distance logarithmique au plus proche p^k >= 2pi/500 = {2*np.pi/500:.4f}) : {int(res_.sum())} ; |Lambda estimé| médian {np.median(np.abs(mid[res_])):.4f}, max {np.abs(mid[res_]).max():.4f}")
P(f"milieux non résolus (queue du noyau de Dirichlet d'un p^k voisin, sin(X u)/u, d'amplitude ~Lambda/(2 pi sqrt(x) u) sur la plage X finie) : {int((~res_).sum())} ; max |Lambda estimé| {np.abs(mid[~res_]).max():.3f}")
csvw("t5d_landau.csv", ["type", "x", "Lambda", "pente", "pente_predite", "rapport_ou_Lambda_estime", "dist_log_puissance_voisine"], rows5d)
METR["T5d"] = dict(ratio_med=float(np.median(pr_ratio)), ratio_min=float(pr_ratio.min()), ratio_max=float(pr_ratio.max()),
                   lam_err_med=float(np.median(np.abs(lam_hat_pr - lam_true))), mid_abs_med=float(np.median(np.abs(mid))), mid_abs_max_all=float(np.abs(mid).max()), mid_abs_max_resolved=float(np.abs(mid[res_]).max()), n_resolved=int(res_.sum()), n_unresolved=int((~res_).sum()))
ok5d = abs(np.median(pr_ratio) - 1) < 0.05 and np.abs(mid[res_]).max() < 0.5 * np.log(2)
status("T5d", "PASS" if ok5d else "FAIL", f"pente/prédiction médiane {np.median(pr_ratio):.3f} sur {len(pwl)} puissances de premiers ; milieux résolus ({int(res_.sum())}) : |Lambda estimé| max {np.abs(mid[res_]).max():.3f} ; non résolus ({int((~res_).sum())}) : max {np.abs(mid[~res_]).max():.2f} (queue du noyau d'un p^k voisin) "
       f"(critère : médiane à 5 % et max résolus < ln2/2)")
fig, ax = plt.subplots(1, 2, figsize=(11, 4))
for x, c in ((2, BLUE), (3, ORANGE), (5, TEAL), (7, PURPLE)):
    sl, L = Lslope(x); ax[0].plot(Xgrid, L, color=c, label=f"$x={x}$"); ax[0].plot(Xgrid, -Lam[x] / (2 * np.pi * np.sqrt(x)) * Xgrid, color=c, ls=":", lw=0.9)
smid = mid_x[res_][0]
sl, L = Lslope(smid); ax[0].plot(Xgrid, L, color=GRAY, label=f"milieu d'écart $x={smid:g}$")
ax[0].set_xlabel("$X$"); ax[0].set_ylabel(r"$L_X(x)=\sum_{T_j\leq X}\cos(T_j\log x)$"); ax[0].set_title("pointillés : $-X\\Lambda(x)/(2\\pi\\sqrt{x})$"); ax[0].legend()
xs_pr = np.array([r[1] for r in rows5d if r[0] == "puissance_de_premier"]); 
ax[1].scatter(lam_true, lam_hat_pr, s=14, color=BLUE, label="puissances de premiers")
ax[1].scatter(np.zeros_like(mid[res_]), mid[res_], s=10, color=ORANGE, alpha=0.6, label="milieux résolus ($\\Lambda=0$)")
ax[1].scatter(np.zeros_like(mid[~res_]) + 0.15, mid[~res_], s=10, color=PURPLE, alpha=0.6, marker="x", label="milieux non résolus (voisin $p^k$)")
ax[1].plot([0, 6], [0, 6], color=GRAY, lw=0.7)
ax[1].set_xlabel(r"$\Lambda(x)$"); ax[1].set_ylabel(r"$-2\pi\sqrt{x}\times$ pente ajustée en $X$"); ax[1].set_title("biais linéaire en $X$"); ax[1].legend()
savefig(fig, "fig4_biais_landau")

# ============================================================ T6 monde témoin
P("\n## T6 monde témoin W_delta = zeta(s-delta) zeta(s+delta) : zéros rho_j +- delta, poids Lambda(n)(n^d+n^-d)")
def law_W(d, pg, qg):
    wW = Lam * (nn.astype(float) ** d + np.where(nn > 0, nn.astype(float), 1) ** -d); wW[0] = 0
    psiW0 = np.cumsum(wW) - wW / 2
    bg = lambda x: x ** (1 + d) / (1 + d) + x ** (1 - d) / (1 - d)
    ks = np.arange(1, 41)
    triv = lambda x: sum(x ** (d - 2 * k) / (d - 2 * k) + x ** (-d - 2 * k) / (-d - 2 * k) for k in ks)
    ip, iq = pg.astype(int), qg.astype(int)
    return (bg(qg) - bg(pg)) - (psiW0[iq] - psiW0[ip]) - (triv(qg) - triv(pg))
t6 = {}; Cd_store = {}; S6_store = {}
for d in (0.1, 0.25):
    Cd = law_W(d, pA, qA)
    M6 = 2 * (Delta(rho + d, pA, qA) + Delta(rho - d, pA, qA)).real
    PS6 = partial_sums(M6, NS)
    Cd_store[d] = Cd; S6_store[d] = PS6
    P(f"\ndelta={d} : C_n^delta médian {np.median(Cd):.3f} ; N | variante | med|S-C| | med rel | p90 rel")
    for N in NS:
        for vi, v in enumerate(("brut", "Cesàro")):
            st = errstats(PS6[N][vi], Cd); t6[f"{d}|{N}|{v}"] = st
            P(f"{N} | {v} | {st['med_abs']:.4f} | {st['med_rel']:.4f} | {st['p90_rel']:.4f}")
    # amplitudes non communes
    wm = np.exp(d * (np.log(pA) + np.log(qA)) / 2) + np.exp(-d * (np.log(pA) + np.log(qA)) / 2)
    ratio_loc = float(np.median(np.abs(Cd / (wm * CA) - 1))); t6[f"{d}|C_ratio_to_zeta_times_local_weight"] = ratio_loc
    P(f"C^d_n / (C_n (m^d + m^-d)), m = milieu géométrique : écart médian à 1 = {ratio_loc:.2e} (le poids varie peu sur un écart : même erreur relative que zeta, à O(d g/p))")
    P(f"amplitudes : |x^(rho_j+d-1)|=x^(d-1/2), |x^(rho_j-d-1)|=x^(-d-1/2) ; rapport à x=1000 : {1000**(2*d):.2f}")
METR["T6"] = t6
ok6 = all(t6[f"{d}|5000|Cesàro"]["med_rel"] < 0.05 and t6[f"{d}|5000|Cesàro"]["med_abs"] < t6[f"{d}|10|Cesàro"]["med_abs"] for d in (0.1, 0.25))
status("T6", "PASS" if ok6 else "FAIL", "loi par écart dans W_delta (cible propre) : relatif médian N=5000 Cesàro " +
       ", ".join(f"d={d}: {t6[f'{d}|5000|Cesàro']['med_rel']:.4f}" for d in (0.1, 0.25)) + " ; mondes hors ligne, poids Lambda(n)(n^d+n^-d)")
csvw("t6_monde_temoin.csv", ["delta", "p", "q", "C_delta", "S5000_brut", "S5000_ces"],
     [[d, pA[i], qA[i], Cd_store[d][i], S6_store[d][5000][0][i], S6_store[d][5000][1][i]] for d in (0.1, 0.25) for i in range(nA)])

# ============================================================ T7 diagnostic ouvert
P("\n## T7 (DIAGNOSTIC, hypothétique, PAS de vrais zéros) : zéro 1 remplacé par la paire 1/2 +- d + iT_1")
M7 = 2 * Delta(rho, pA, qA).real
S_true = M7.sum(1)
D1 = Delta(rho[:1], pA, qA)[:, 0]
t7 = {}
defB = {}
for d in (0.05, 0.1, 0.2):
    Dp, Dm = Delta(rho[:1] + d, pA, qA)[:, 0], Delta(rho[:1] - d, pA, qA)[:, 0]
    DA = 2 * (Dp + Dm - D1).real            # insertion : une paire de poids 1 remplace un zéro (compte +1)
    DB = 2 * (0.5 * Dp + 0.5 * Dm - D1).real  # déformation à compte conservé
    defB[d] = DB
    t7[f"d={d}"] = dict(med_defect_insert=float(np.median(np.abs(DA))), med_defect_deform=float(np.median(np.abs(DB))),
                        deform_over_d2=float(np.median(np.abs(DB)) / d ** 2), med_C=float(np.median(np.abs(CA))))
    P(f"d={d} : défaut d'insertion (poids 1+1 remplace 1) médian |D| = {np.median(np.abs(DA)):.4f} ; défaut de déformation (1/2+1/2) médian = {np.median(np.abs(DB)):.5f} "
      f"= {np.median(np.abs(DB))/d**2:.4f} d^2 ; |C_n| médian {np.median(np.abs(CA)):.3f}")
G_list = [5, 10, 20, 40]; K_list = [5, 10, 20, 40, 80, 160]
i0 = 25
fit_rows = []
for d in (0.05, 0.1, 0.2):
    DB = defB[d]
    for G in G_list:
        fit = np.arange(i0, i0 + G); out = np.setdiff1d(np.arange(nA), fit)
        for K in K_list:
            Mk = M7[:, 1:K + 1]
            c, *_ = np.linalg.lstsq(Mk[fit], -DB[fit], rcond=1e-13)
            r_in = np.linalg.norm(DB[fit] + Mk[fit] @ c) / np.linalg.norm(DB[fit])
            r_out = np.linalg.norm(DB[out] + Mk[out] @ c) / np.linalg.norm(DB[out])
            fit_rows.append([d, G, K, r_in, r_out, float(np.abs(c).max())])
csvw("t7_ajustement.csv", ["d", "G_ecarts_ajustes", "K_coefficients", "residu_rel_dans", "residu_rel_hors", "max_abs_coeff"], fit_rows)
for r in fit_rows:
    if r[0] == 0.1: P(f"d=0.1 G={r[1]:>2} K={r[2]:>3} : résidu relatif dans les écarts ajustés {r[3]:.2e} ; hors {r[4]:.3f} ; max|c_j| {r[5]:.2f}")
exact = [r for r in fit_rows if r[2] >= r[1]]
under = [r for r in fit_rows if r[2] < r[1]]
METR["T7"] = dict(defect=t7, max_resid_in_when_K_ge_G=float(max(r[3] for r in exact)), min_resid_out_when_K_ge_G=float(min(r[4] for r in exact)),
                  med_resid_out_when_K_ge_G=float(np.median([r[4] for r in exact])),
                  med_resid_in_when_K_lt_G=float(np.median([r[3] for r in under])))
status("T7", "DIAGNOSTIC", f"K>=G : résidu dans les écarts ajustés <= {METR['T7']['max_resid_in_when_K_ge_G']:.1e} (ajustement exact) ; "
       f"hors des écarts ajustés : résidu relatif médian {METR['T7']['med_resid_out_when_K_ge_G']:.2f}, min {METR['T7']['min_resid_out_when_K_ge_G']:.2f} (échec du transport) ; "
       f"K<G : résidu médian {METR['T7']['med_resid_in_when_K_lt_G']:.2f} ; hypothétique, pas de vrais zéros")

# fig6
fig, ax = plt.subplots(1, 3, figsize=(13, 3.8))
for lab, vals, c in (("$\\zeta$", [t2[f"p<2000|{N}|Cesàro"]["med_rel"] for N in NS], BLUE),
                     ("$W_{0{,}1}$", [t6[f"0.1|{N}|Cesàro"]["med_rel"] for N in NS], ORANGE),
                     ("$W_{0{,}25}$", [t6[f"0.25|{N}|Cesàro"]["med_rel"] for N in NS], TEAL)):
    ax[0].loglog(NS, vals, "o-", color=c, label=lab, ms=4)
ax[0].set_xlabel("$N$ zéros"); ax[0].set_ylabel("erreur relative médiane $|S_N-C_n|/|C_n|$"); ax[0].set_title("loi par écart (Cesàro), cible propre"); ax[0].legend()
for d, c in ((0.05, BLUE), (0.1, ORANGE), (0.2, TEAL)):
    ax[1].plot(np.arange(nA)[:120], defB[d][:120], color=c, lw=0.8, label=f"$d={d}$")
ax[1].set_xlabel("indice d'écart $n$"); ax[1].set_ylabel("défaut de déformation (brut)"); ax[1].set_title("T7 : paire $\\frac{1}{2}\\pm d+iT_1$ (hypothétique)"); ax[1].legend()
for G, c in ((10, BLUE), (20, ORANGE), (40, TEAL)):
    rr = [r for r in fit_rows if r[0] == 0.1 and r[1] == G]
    ax[2].semilogy([r[2] for r in rr], [max(r[3], 1e-16) for r in rr], "o-", color=c, ms=4, label=f"dans, $G={G}$")
    ax[2].semilogy([r[2] for r in rr], [r[4] for r in rr], "s--", color=c, ms=4, mfc="none")
ax[2].set_xscale("log"); ax[2].set_xlabel("$K$ coefficients libres"); ax[2].set_ylabel("résidu relatif"); ax[2].set_title("plein : écarts ajustés ; vide : hors"); ax[2].legend()
savefig(fig, "fig6_monde_temoin_et_paire")

# ============================================================ figs 2 et 7
fig, ax = plt.subplots(1, 3, figsize=(13, 3.8))
sel = np.arange(0, 40)
ax[0].plot(sel, CA[sel], "k-", lw=1.2, label="$C_n$ (premiers)")
for N, c in ((10, ORANGE), (100, TEAL), (5000, BLUE)):
    ax[0].plot(sel, PSB[N][0][sel], color=c, lw=0.9, ls="--" if N != 5000 else "-", label=f"$S_{{{N}}}$")
ax[0].set_xlabel("indice d'écart $n$ ($p_n<%d$)" % pA[sel[-1]]); ax[0].set_ylabel("valeur brute"); ax[0].set_title("loi par écart"); ax[0].set_ylim(-4.5, 9); ax[0].legend(ncol=2, fontsize=7, loc="upper left")
ax[1].scatter(CA, PSB[5000][1][:nA], s=5, color=BLUE, label="$p<2000$, Cesàro $N=5000$")
lim = [CA.min(), CA.max()]; ax[1].plot(lim, lim, color=GRAY, lw=0.7, label="$S=C$"); ax[1].set_xlabel("$C_n$"); ax[1].set_ylabel("$S_{5000}$"); ax[1].legend()
for lab, sl, c in (("$p<2000$", "p<2000", BLUE), ("$p<10^4$", "p<1e4", ORANGE)):
    ax[2].loglog(NS, [t2[f"{sl}|{N}|brut"]["med_abs"] for N in NS], "o-", color=c, ms=4, label=lab + " brut")
    ax[2].loglog(NS, [t2[f"{sl}|{N}|Cesàro"]["med_abs"] for N in NS], "s--", color=c, ms=4, mfc="none", label=lab + " Cesàro")
ax[2].set_xlabel("$N$ zéros"); ax[2].set_ylabel("médiane de $|S_N-C_n|$"); ax[2].set_title("convergence"); ax[2].legend()
savefig(fig, "fig2_loi_par_ecart")

fig, ax = plt.subplots(1, 3, figsize=(13, 3.8))
ax[0].plot(p3, CJ, "k-", lw=1.2, label="$C^J_n$")
for N, c in ((10, ORANGE), (100, TEAL), (5000, BLUE)):
    ax[0].plot(p3, PS3[N][0], color=c, lw=0.9, ls="--" if N != 5000 else "-", label=f"$S^J_{{{N}}}$")
ax[0].set_xlabel("$p_n$"); ax[0].set_ylabel("valeur brute (canal $J$)"); ax[0].set_title("loi par écart, canal $J$"); ax[0].set_ylim(-1, 2.3); ax[0].legend(ncol=4, fontsize=7, loc="upper left")
ax[1].scatter(CJ, PS3[5000][1], s=8, color=BLUE, label="Cesàro $N=5000$"); lim = [CJ.min(), CJ.max()]; ax[1].plot(lim, lim, color=GRAY, lw=0.7, label="$S=C$")
ax[1].set_xlabel("$C^J_n$"); ax[1].set_ylabel("$S^J_{5000}$"); ax[1].legend()
ax[2].loglog(NS, [t3[f"{N}|brut"]["med_abs"] for N in NS], "o-", color=BLUE, ms=4, label="brut")
ax[2].loglog(NS, [t3[f"{N}|Cesàro"]["med_abs"] for N in NS], "s--", color=ORANGE, ms=4, label="Cesàro")
ax[2].set_xlabel("$N$ zéros"); ax[2].set_ylabel("médiane de $|S^J_N-C^J_n|$"); ax[2].set_title("convergence"); ax[2].legend()
savefig(fig, "fig7_canal_J")

# ============================================================ sorties
tt = time.time() - T0
P(f"\n## Résumé\nTemps total : {tt:.1f} s")
cnt = {}
for _, st, _ in STATUS: cnt[st] = cnt.get(st, 0) + 1
P("Décompte des statuts : " + ", ".join(f"{k}={v}" for k, v in cnt.items()))
for tname, st, txt in STATUS: P(f"- {tname} [{st}] {txt}")
METR["statuts"] = {t: s for t, s, _ in STATUS}; METR["decompte"] = cnt; METR["secondes"] = tt
METR["textes"] = {t: x for t, _, x in STATUS}
with open("e243_metrics.json", "w") as f: json.dump(METR, f, indent=1, ensure_ascii=False)
with open("e243_output.md", "w") as f: f.write("\n".join(LOG) + "\n")
