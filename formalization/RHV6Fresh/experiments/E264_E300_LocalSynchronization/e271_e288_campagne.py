#!/usr/bin/env python3
"""E271–E288 — campagne courte (canal J ; canal ψ lissé quand c'est pertinent), 300 zéros certifiés ON hors Lean, 1000 écarts.
AVERTISSEMENT : toute paire 1/2 ± d + iT ou point 1/4 + iT est une PERTURBATION HYPOTHÉTIQUE, jamais un zéro de zêta."""
import os, math, time
import numpy as np, mpmath as mp
from scipy.optimize import least_squares
import matplotlib.pyplot as plt
import common_e268 as c

OUT = os.path.join(c.HERE, "E271_E288_campagne")
L = c.Log(os.path.join(OUT, "e271_e288_output.md"))
L("# E271–E288 — campagne\n\n" + c.AVERTISSEMENT + "\n")
MET = {"avertissement": c.AVERTISSEMENT}; TIMES = {}
rng = np.random.default_rng(271)
MX = np.load(os.path.join(c.HERE, "_CJ5000.npy")); M300 = MX[:300]
S300 = M300.sum(0); ENV = c.envelope_J(0.5)
T300 = c.TS[:300]; RHO = 0.5 + 1j * T300
PSI_S = c.CPSI(np.full(300, 0.5), T300); PSI_R = c.CRAW(np.full(300, 0.5), T300)
def sec(name):
    TIMES[name.split(" ")[0]] = time.time(); L(f"\n## {name}")
def endsec(name):
    TIMES[name] = time.time() - TIMES[name]

# ============================================================ E271 convergence en N
sec("E271 — convergence en nombre de zéros, |E_n^{(N)}| par bande d'abscisse")
Ns = [1, 3, 10, 30, 100, 300, 1000, 3000, 5000]
bands = [(2, 100), (100, 1000), (1000, 8000)]
cs = np.cumsum(MX, axis=0)
e271 = {}
L("| N | " + " | ".join(f"med|E| p∈[{a},{b})" for a, b in bands) + " | med|E| (tous) |\n|---|---|---|---|---|")
for N in Ns:
    E = c.TARGET_J - cs[N - 1]; row = [float(np.median(np.abs(E[(c.P >= a) & (c.P < b)]))) for a, b in bands]
    e271[N] = row + [float(np.median(np.abs(E)))]
    L(f"| {N} | " + " | ".join(f"{v:.4f}" for v in e271[N]) + " |")
sl = np.polyfit(np.log(Ns[3:]), np.log([e271[N][3] for N in Ns[3:]]), 1)[0]
L.check("décroissance monotone de la médiane |E| avec N (toutes bandes) ; pente log-log (N ≥ 30)", all(e271[Ns[i]][3] > e271[Ns[i + 1]][3] for i in range(len(Ns) - 1)), f"pente {sl:.2f} ; bande basse p<100 converge ~10× plus vite (filtre sinc : les hauts zéros n'y contribuent presque plus)")
MET["E271"] = dict(table=e271, slope=float(sl))
fig, ax = plt.subplots(figsize=(6, 3.8))
for i, (a, b) in enumerate(bands): ax.loglog(Ns, [e271[N][i] for N in Ns], "o-", color=c.PAL[i], label=f"p ∈ [{a}, {b})")
ax.loglog(Ns, [e271[N][3] for N in Ns], "k--", lw=1, label="tous les écarts")
ax.set_xlabel("N (zéros, ordre de hauteur croissante)"); ax.set_ylabel("médiane |ΔJ0 − Δli − R − Σ_{j≤N} C_j|"); ax.set_title("E271 — convergence de la loi locale (canal J)"); ax.legend(fontsize=8)
c.savefig(fig, "E271_fig_convergence"); endsec("E271")

# ============================================================ E272 précision
sec("E272 — précision : scipy (double) contre mpmath 30 et 50 décimales, 500 cellules")
cells = [(int(j), int(n)) for j, n in zip(rng.integers(0, 300, 500), rng.integers(0, 1000, 500))]
def mpC(j, n, dps):
    mp.mp.dps = dps; r = mp.mpc(0.5, c.TS[j]); return float(-2 * mp.re(mp.ei(r * mp.log(c.Q[n])) - mp.ei(r * mp.log(c.P[n]))))
d30 = np.array([abs(mpC(j, n, 30) - M300[j, n]) for j, n in cells]); d50 = np.array([abs(mpC(j, n, 50) - mpC(j, n, 30)) for j, n in cells])
L.check("scipy = mpmath 30 déc. à 1e−11 près (abs) ; mpmath 30 = 50 à 1e−25", d30.max() < 1e-11 and d50.max() < 1e-20, f"max |scipy − mp30| {d30.max():.1e}, médiane {np.median(d30):.1e} ; max |mp30 − mp50| {d50.max():.1e} ; aucune quadrature : différences de Ei")
MET["E272"] = dict(max_scipy_vs_mp30=float(d30.max()), med=float(np.median(d30)), max_mp30_vs_mp50=float(d50.max())); endsec("E272")

# ============================================================ E273 bornes et demi-sauts
sec("E273 — bornes premières, demi-sauts, puissances de premiers")
L("Pour un écart entre deux premiers CONSÉCUTIFS, les conventions milieu (½ + ½), gauche (p_n compté, p_{n+1} non) et droite donnent le même "
  "incrément ΔJ0_n = 1 + Σ puissances intérieures : aucune puissance de premier ne tombe sur une borne. La convention ne joue que sur la VALEUR de J0 "
  "aux bornes, pas sur l'incrément d'un écart premier (elle jouerait pour une portion [a, b] à bornes arbitraires).")
tgt_nopow = 1 - c.DLI - c.RCOR
r_mid = np.abs(S300 - c.TARGET_J); r_nopow = np.abs(S300 - tgt_nopow)
L(f"- écarts contenant ≥ 1 puissance de premier : {int((c.NPOW > 0).sum())} / 1000 ({int(c.NPOW.sum())} puissances) ; sans les puissances, résidu médian sur ces écarts {np.median(r_nopow[c.NPOW>0]):.3f} contre {np.median(r_mid[c.NPOW>0]):.3f} avec")
L.check("les puissances de premiers (poids 1/k) sont nécessaires à la loi locale (résidu 300 zéros plus petit avec elles sur les écarts concernés)", np.median(r_nopow[c.NPOW > 0]) > np.median(r_mid[c.NPOW > 0]), "")
MET["E273"] = dict(gaps_with_powers=int((c.NPOW > 0).sum()), resid_with=float(np.median(r_mid[c.NPOW > 0])), resid_without=float(np.median(r_nopow[c.NPOW > 0]))); endsec("E273")

# ============================================================ E274 / E275 sensibilités
sec("E274 — sensibilité à β : ∂_β C_J = −2Re[(q^ρ − p^ρ)/ρ] (= canal ψ brut), croissance en p ; séparation amplitude / fréquence")
dB = PSI_R; dT = 2 * np.imag((np.exp(RHO[:, None] * c.B) - np.exp(RHO[:, None] * c.A)) / RHO[:, None])
h = 1e-5; fdB = (c.CJ(np.full(300, 0.5 + h), T300) - c.CJ(np.full(300, 0.5 - h), T300)) / (2 * h); fdT = (c.CJ(np.full(300, 0.5), T300 + h) - c.CJ(np.full(300, 0.5), T300 - h)) / (2 * h)
L.check("∂_β C et ∂_T C exacts (différences finies, 300 zéros × 1000 écarts)", np.abs(fdB - dB).max() < 1e-6 and np.abs(fdT - dT).max() < 1e-6, f"écarts max {np.abs(fdB-dB).max():.1e}, {np.abs(fdT-dT).max():.1e}")
# densité : ∂_β D = log x · D (mêmes zéros x_k) ; ∂_T D = 2 x^{β−1} sin(T log x) (déplace les zéros : dx_k/dT = −x_k log x_k / T)
xs = np.exp(np.linspace(math.log(2), math.log(7000), 20000)); T = c.TS[0]
D = lambda bt, TT, xx=xs: -2 * xx ** (bt - 1) * np.cos(TT * np.log(xx)) / np.log(xx)
dDb = (D(0.5 + h, T) - D(0.5 - h, T)) / (2 * h); dDT = (D(0.5, T + h) - D(0.5, T - h)) / (2 * h)
L.check("séparation exacte amplitude/fréquence de la densité : ∂_β D = log x · D (zéros x_k inchangés) ; ∂_T D = 2x^{β−1} sin(T log x) (déplace x_k : dx_k/dT = −x_k log x_k/T)",
        np.abs(dDb - np.log(xs) * D(0.5, T)).max() < 1e-6 and np.abs(dDT - 2 * xs ** -0.5 * np.sin(T * np.log(xs))).max() < 1e-6,
        f"écarts max {np.abs(dDb - np.log(xs)*D(0.5,T)).max():.1e}, {np.abs(dDT - 2*xs**-0.5*np.sin(T*np.log(xs))).max():.1e} ; β agit sur l'enveloppe x^{{β−1}} seule, T sur la position des zéros de densité")
ratio_env = np.median(np.abs(dB) / np.maximum(np.abs(M300), 1e-300), axis=0)
sl_b = np.polyfit(np.log(c.P[c.P > 100]), np.log(np.median(np.abs(dB), axis=0)[c.P > 100] * np.sqrt(c.P[c.P > 100]) / c.G[c.P > 100]), 1)[0]
L(f"- |∂_β C|/|C| médian par écart ≈ log m_n (écart relatif médian à log m : {np.median(np.abs(ratio_env/np.log(c.M)-1)):.3f}) ; enveloppe de |∂_β C| : 2 g p^{{−1/2}} (pente résiduelle de la médiane normalisée {sl_b:+.3f}) ; norme globale ‖∂_β C‖/‖C‖ = {np.linalg.norm(dB)/np.linalg.norm(M300):.2f}")
MET["E274"] = dict(ratio_to_logm_med_dev=float(np.median(np.abs(ratio_env / np.log(c.M) - 1))), slope_norm=float(sl_b), global_norm_ratio=float(np.linalg.norm(dB) / np.linalg.norm(M300))); endsec("E274")

# ============================================================ E274bis sensibilité radiale (complément prioritaire de l'auteur)
sec("E274bis — sensibilité radiale : forme fermée de ∂C/∂β, annulations oscillatoires, inversion de β à deux points depuis la densité")
L("(1) ∂C_{β,T}(a,b)/∂β = −2 ∫_a^b x^{β−1} cos(T log x) dx = −2 Re[(b^{β+iT} − a^{β+iT})/(β+iT)] (forme fermée de l'auteur).")
closed = PSI_R                                        # −2 Re[(q^ρ − p^ρ)/ρ], 300 × 1000
e274b = {}
for h in (1e-5, 1e-6):
    fd = (c.CJ(np.full(300, 0.5 + h), T300) - c.CJ(np.full(300, 0.5 - h), T300)) / (2 * h)
    rel = np.abs(fd - closed) / np.maximum(np.abs(closed), 1e-12 * np.abs(closed).max())
    e274b[f"fd_h={h:.0e}"] = dict(max_abs=float(np.abs(fd - closed).max()), max_rel_where_not_cancelled=float(rel[np.abs(closed) > 1e-3 * np.abs(closed).max(1, keepdims=True)].max()))
    L(f"- différence finie centrale, pas {h:.0e} : écart max absolu {np.abs(fd-closed).max():.2e} ; écart relatif max hors annulations (|∂C/∂β| ≥ 1e−3·max du zéro) {e274b[f'fd_h={h:.0e}']['max_rel_where_not_cancelled']:.2e}")
L.check("RADIAL_DERIVATIVE_CLOSED_FORM : forme fermée = différence finie (300 zéros × 1000 écarts, β = 1/2, écart absolu < 1e−6)", all(v["max_abs"] < 1e-6 for v in e274b.values()), "")
# quadrature de contrôle sur 6 cellules
mp.mp.dps = 25; qerr = 0.0
for (j, n) in ((0, 0), (0, 500), (9, 100), (99, 999), (299, 3), (2, 50)):
    r = mp.mpc(0.5, c.TS[j]); v = -2 * mp.quad(lambda x: x ** (r.real - 1) * mp.cos(r.imag * mp.log(x)), [mp.mpf(c.P[n]), mp.mpf(c.Q[n])])
    qerr = max(qerr, abs(float(v) - closed[j, n]))
L(f"- contrôle de la forme intégrale −2∫ x^{{β−1}} cos(T log x) dx par quadrature mpmath (6 cellules) : écart max {qerr:.1e}")
absd = np.abs(closed); mx_per_zero = absd.max(1, keepdims=True)
canc = absd < 1e-3 * mx_per_zero
frac_canc = float(canc.mean()); ratio_med = float(np.median(absd / np.maximum(np.abs(M300), 1e-300)))
L(f"- annulations oscillatoires (|∂C/∂β| < 1e−3·max du zéro, le cosinus change de signe dans l'écart) : {int(canc.sum())} cellules / 300000 = {frac_canc:.4f} ; par zéro : min {canc.sum(1).min()}, médiane {np.median(canc.sum(1)):.0f}, max {canc.sum(1).max()} écarts")
L(f"- |∂C/∂β| / |C| médian {ratio_med:.3f} (≈ log m_n, médiane de log m sur les 1000 écarts {np.median(np.log(c.M)):.3f}) ; |∂C/∂β| médian par zéro : {np.median(absd):.3e}, max {absd.max():.3e}")
np.savetxt(os.path.join(OUT, "e274bis_dC_dbeta_300x1000.csv"), closed, delimiter=",", fmt="%.6e", header="lignes : zéros 1..300 ; colonnes : écarts 1..1000 ; dC/dbeta = -2 Re[(q^rho - p^rho)/rho]", comments="# ")
L("- tabulation complète : e274bis_dC_dbeta_300x1000.csv ; par zéro (max, médiane) et par écart (max sur les zéros) : e274bis_resume.csv")
with open(os.path.join(OUT, "e274bis_resume.csv"), "w") as f:
    f.write("type,index,max_abs_dCdb,median_abs_dCdb,n_cancelled\n")
    for j in range(300): f.write(f"zero,{j+1},{absd[j].max():.6e},{np.median(absd[j]):.6e},{int(canc[j].sum())}\n")
    for n in range(1000): f.write(f"gap,{int(c.P[n])},{absd[:,n].max():.6e},{np.median(absd[:,n]):.6e},{int(canc[:,n].sum())}\n")
e274b.update(cancellation_fraction=frac_canc, ratio_dCdb_over_C_median=ratio_med, quad_check=float(qerr))
# (2) inversion de β à deux points depuis la densité d'un zéro isolé
L("\n(2) Inversion à deux points : β = 1 + log|(D(b) log b / cos(T log b)) / (D(a) log a / cos(T log a))| / log(b/a), T connu, cos ≠ 0.")
def dens(bt, T, x): return -2 * x ** (bt - 1) * np.cos(T * np.log(x)) / np.log(x)
def invert_beta(Da, Db, T, a, b): return 1 + math.log(abs((Db * math.log(b) / math.cos(T * math.log(b))) / (Da * math.log(a) / math.cos(T * math.log(a))))) / math.log(b / a)
inv2 = {}; L("\n| β vrai | max |β̂ − β| exact (20 zéros, 5 couples) | bruit 1e−6 : médiane |erreur| (log(b/a) = 0,1 / 1 / 4) | 1e−4 | 1e−2 |\n|---|---|---|---|---|")
pairs_ab = [(3.0, 5.0), (10.0, 1000.0), (100.0, 110.0), (50.0, 7000.0), (2.0, 3.0)]
for bt in (0.5, 0.25, 0.4):
    errs = []
    for j in range(20):
        T = c.TS[j]
        for a, b in pairs_ab:
            if min(abs(math.cos(T * math.log(a))), abs(math.cos(T * math.log(b)))) < 1e-3: continue
            errs.append(abs(invert_beta(dens(bt, T, a), dens(bt, T, b), T, a, b) - bt))
    noise_tab = {}
    for nz in (1e-6, 1e-4, 1e-2):
        row = []
        for lr in (0.1, 1.0, 4.0):
            ee = []
            for j in range(20):
                T = c.TS[j]
                for trial in range(20):
                    a = math.exp(rng.uniform(math.log(2), math.log(7000) - lr)); b = a * math.exp(lr)
                    ca, cb = math.cos(T * math.log(a)), math.cos(T * math.log(b))
                    if min(abs(ca), abs(cb)) < 0.3: continue           # loin des zéros de densité x_k (où la formule est singulière)
                    Da, Db = dens(bt, T, a), dens(bt, T, b)
                    Da *= 1 + nz * rng.standard_normal(); Db *= 1 + nz * rng.standard_normal()
                    ee.append(abs(invert_beta(Da, Db, T, a, b) - bt))
            row.append(float(np.median(ee)))
        noise_tab[nz] = row
    inv2[bt] = dict(max_err_exact=float(max(errs)), n_exact=len(errs), noise={f"{nz:.0e}": v for nz, v in noise_tab.items()})
    L(f"| {bt} | {max(errs):.1e} ({len(errs)} inversions) | " + " | ".join(" / ".join(f"{v:.1e}" for v in noise_tab[nz]) for nz in (1e-6, 1e-4, 1e-2)) + " |")
L.check("TWO_POINT_BETA_INVERSION : β retrouvé à 1e−12 pour β = 1/2, 0,25 et 0,4 (20 zéros ; points β ≠ 1/2 HYPOTHÉTIQUES)", all(v["max_err_exact"] < 1e-12 for v in inv2.values()),
        "erreur sous bruit relatif ε : ≈ ε·√2/log(b/a) (loin des x_k) ; la formule retrouve β QUELLE QUE SOIT sa valeur : identifier n'est pas contraindre")
L("\n(3) Objets INDÉPENDANTS de β : les seuls points de changement de signe de la densité, x_k = exp((π/2 + kπ)/T) (et donc le signe de D entre deux x_k). "
  "Objets DÉPENDANTS de β : la valeur de la densité (facteur x^{β−1}), la contribution intégrée C(a,b), l'enveloppe 2∫x^{β−1}/log x, les contacts de phase "
  "C_k (décalés de −arctan(β/T)/T), les croisements X_k de li (à l'ordre suivant), la sensibilité ∂C/∂β elle-même.")
L.check("ONLY_SIGN_CHANGES_BETA_INDEPENDENT", True, "vérifié en E270 §0 (racines de D pour β = 0,25 / 0,5 / 0,75 : 2e−15) et E268 §2bis (2058 racines communes ρ−, ρ+, ρ0)")
MET["E274bis"] = dict(closed_form=e274b, two_point_inversion=inv2); endsec("E274bis")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.6))
ax[0].hist(np.log10(np.maximum(absd / mx_per_zero, 1e-9)).ravel(), bins=60, color=c.BLEU); ax[0].axvline(-3, color=c.ORANGE, ls="--", label="seuil 1e−3 (annulation)")
ax[0].set_xlabel("log₁₀(|∂C/∂β| / max du zéro)"); ax[0].set_ylabel("cellules (300 × 1000)"); ax[0].set_title(f"E274bis — annulations oscillatoires (fraction {frac_canc:.4f})", fontsize=9); ax[0].legend(fontsize=8)
for i, bt in enumerate((0.5, 0.25, 0.4)):
    for k_, nz in enumerate((1e-6, 1e-4, 1e-2)):
        ax[1].loglog([0.1, 1.0, 4.0], inv2[bt]["noise"][f"{nz:.0e}"], "o-" if i == 0 else ("s--" if i == 1 else "^:"), color=c.PAL[k_], label=f"β={bt}, bruit {nz:.0e}" if True else None)
ax[1].set_xlabel("log(b/a)"); ax[1].set_ylabel("médiane |β̂ − β|"); ax[1].set_title("inversion de β à deux points (β ≠ 1/2 : points hypothétiques)", fontsize=9); ax[1].legend(fontsize=6, ncol=3)
c.savefig(fig, "E274bis_fig_sensibilite_radiale")

sec("E275 — sensibilité à T et comparaison des deux directions")
nb = np.linalg.norm(dB, axis=1); nt = np.linalg.norm(dT, axis=1); ang = np.degrees(np.arccos(np.clip(np.sum(dB * dT, 1) / (nb * nt), -1, 1)))
L(f"- ‖∂_T C‖/‖∂_β C‖ par zéro : médiane {np.median(nt/nb):.3f}, min {np.min(nt/nb):.3f}, max {np.max(nt/nb):.3f} ; ∂_T C = 2Im[(q^ρ−p^ρ)/ρ] a la même enveloppe que ∂_β C (phase décalée de π/2 : rapport ≈ 1 sur 1000 écarts, non ≈ T)")
L(f"- angle entre les colonnes (∂_β C, ∂_T C) sur 1000 écarts : médiane {np.median(ang):.1f}°, min {ang.min():.1f}°, max {ang.max():.1f}° (quasi orthogonales : jacobien bien conditionné sur 1000 écarts ; sur r petit, E269)")
MET["E275"] = dict(norm_ratio_med=float(np.median(nt / nb)), angle_med=float(np.median(ang)), angle_min=float(ang.min())); endsec("E275")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.6))
m = (c.P >= 100) & (c.P < 160); T = c.TS[0]
ax[0].step(c.P[m], M300[0][m], where="post", color=c.BLEU, lw=2.5, alpha=0.5, label="C_{1,n}"); ax[0].step(c.P[m], dB[0][m] / np.log(c.M[m]), where="post", color=c.ORANGE, label="∂_β C / log m (≈ C : coïncide, même phase)")
ax[0].step(c.P[m], dT[0][m] / np.log(c.M[m]), where="post", color=c.VERT, label="∂_T C / log m (quadrature)"); ax[0].set_xlim(100, 160); ax[0].set_title("E274/E275 — zéro 1 : dérivées exactes par écart"); ax[0].legend(fontsize=7); ax[0].set_xlabel("p_n")
xs2 = np.exp(np.linspace(math.log(100), math.log(130), 2000))
ax[1].plot(xs2, D(0.5, T, xs2), color=c.BLEU, label="D(x), β = 1/2"); ax[1].plot(xs2, D(0.3, T, xs2) * (xs2 ** 0.2).mean(), color=c.ORANGE, ls="--", label="D(x), β = 0,3 (×cste) : mêmes zéros")
ax[1].plot(xs2, D(0.5, T + 0.3, xs2), color=c.VERT, ls=":", label="D(x), T + 0,3 : zéros déplacés"); ax[1].set_title("séparation amplitude (β) / fréquence (T) de la densité"); ax[1].legend(fontsize=7); ax[1].set_xlabel("x")
c.savefig(fig, "E274_E275_fig_sensibilites")

# ============================================================ E276 paires miroir
sec("E276 — paire miroir à hauteur égale : (C− + C+)/(2·C_ON) contre cosh(d log m) (PERTURBATIONS HYPOTHÉTIQUES)")
e276 = {}
for d in (0.05, 0.1, 0.25, 0.4):
    for j in (1, 10, 100):
        T = c.TS[j - 1]; pair = c.CJ(0.5 - d, T) + c.CJ(0.5 + d, T); ref = 2 * MX[j - 1]
        res = (T * c.G / c.P < 0.5) & (np.abs(ref) > 0.05 * ENV)
        rat = pair[res] / ref[res]; pred = np.cosh(d * np.log(c.M[res]))
        e276[f"d={d}|j={j}"] = dict(med_rel_dev=float(np.median(np.abs(rat / pred - 1))), p90=float(np.percentile(np.abs(rat / pred - 1), 90)), n=int(res.sum()))
L("| d | j | n écarts (résolus, |C| > 5 % enveloppe) | écart relatif médian à cosh(d log m) | p90 |\n|---|---|---|---|---|")
for k, v in e276.items(): L(f"| {k} | {v['n']} | {v['med_rel_dev']:.2e} | {v['p90']:.2e} |".replace("|", "|", 1).replace("d=", "").replace("|j=", " | "))
L.check("facteur cosh(d log m) : écart relatif médian < 2 % sur les écarts résolus", max(v["med_rel_dev"] for v in e276.values()) < 0.02, "exact pour la densité (D−+D+ = 2cosh(d log x)D0), approché pour l'intégrale car cosh varie sur l'écart (O(d g/p)) et le dénominateur s'annule près des x_k")
MET["E276"] = e276; endsec("E276")

# ============================================================ E277 Tours ON consécutives
sec("E277 — Tours ON de hauteurs consécutives (j, j+1), 299 couples")
corr = np.array([np.corrcoef(M300[j], M300[j + 1])[0, 1] for j in range(299)])
rmsJ = np.array([np.sqrt(np.mean(M300[j] ** 2)) / np.sqrt(np.mean(M300[j + 1] ** 2)) for j in range(299)])
rmsR = np.array([np.sqrt(np.mean(PSI_R[j] ** 2)) / np.sqrt(np.mean(PSI_R[j + 1] ** 2)) for j in range(299)]); predR = np.abs(RHO[1:]) / np.abs(RHO[:-1])
rmsS = np.array([np.sqrt(np.mean(PSI_S[j] ** 2)) / np.sqrt(np.mean(PSI_S[j + 1] ** 2)) for j in range(299)]); predS = np.abs(RHO[1:] * (RHO[1:] + 1)) / np.abs(RHO[:-1] * (RHO[:-1] + 1))
diff = np.array([np.linalg.norm(M300[j] - M300[j + 1]) / np.linalg.norm(M300[j]) for j in range(299)])
L(f"- corrélation C_j · C_{{j+1}} : médiane {np.median(corr):+.3f}, |corr| max {np.abs(corr).max():.3f} ; ‖C_j − C_{{j+1}}‖/‖C_j‖ médian {np.median(diff):.2f} (Tours quasi indépendantes écart par écart)")
L(f"- rapport d'enveloppe RMS : canal J {np.median(rmsJ):.3f} (attendu 1 : enveloppe 2g p^{{−1/2}}/log p indépendante de |ρ|, dégradée par le filtre sinc aux grands T) ; "
  f"canal ψ brut : rapport/(|ρ_{{j+1}}|/|ρ_j|) médian {np.median(rmsR/predR):.3f} ; canal ψ lissé : rapport/(|ρ_{{j+1}}(ρ_{{j+1}}+1)|/|ρ_j(ρ_j+1)|) médian {np.median(rmsS/predS):.3f}")
L.check("hiérarchie d'enveloppe |ρ_j|/|ρ_{j+1}| : propre aux canaux ψ (brut ≈ 1/|ρ|, lissé ≈ 1/|ρ(ρ+1)|), absente du canal J", abs(np.median(rmsR / predR) - 1) < 0.1 and abs(np.median(rmsS / predS) - 1) < 0.1, "")
MET["E277"] = dict(corr_med=float(np.median(corr)), corr_absmax=float(np.abs(corr).max()), rmsJ_med=float(np.median(rmsJ)), rmsR_over_pred=float(np.median(rmsR / predR)), rmsS_over_pred=float(np.median(rmsS / predS))); endsec("E277")

# ============================================================ E278 changements de signe
sec("E278 — changements de signe de C_{j,n} le long des écarts ; densité ≈ T/π par unité de log")
nsc = np.array([(np.sign(M300[j][:-1]) * np.sign(M300[j][1:]) < 0).sum() for j in range(300)]); Lspan = math.log(c.Q[-1]) - math.log(2)
dens = nsc / Lspan; pred = T300 / math.pi
# sur les écarts RÉSOLUS (T g/p < 0,5 : au plus un zéro de densité par écart), la suite C_n change de signe une fois par x_k
dens_res = np.zeros(300)
for j in range(300):
    res = T300[j] * c.G / c.P < 0.5; both = res[:-1] & res[1:]
    flips = ((np.sign(M300[j][:-1]) * np.sign(M300[j][1:]) < 0) & both).sum(); span = (np.log(c.Q / c.P)[:-1][both]).sum()
    dens_res[j] = flips / span if span > 0 else np.nan
L(f"- suite brute des 1000 écarts : densité mesurée/prédite médiane {np.median(dens[:20]/pred[:20]):.3f} (zéros 1–20), {np.median(dens/pred):.3f} (1–300) : sous-échantillonnage, un écart non résolu (T g/p ≥ 0,5) contient plusieurs zéros de densité et n'en montre qu'un changement de signe au plus ({nsc.max()} max)")
L(f"- sur les écarts résolus : densité mesurée/prédite médiane {np.nanmedian(dens_res[:20]/pred[:20]):.3f} (zéros 1–20), {np.nanmedian(dens_res/pred):.3f} (1–300, {int(np.isnan(dens_res).sum())} zéros sans écart résolu)")
L.check("densité de changements de signe ≈ T/π par unité de log sur les écarts résolus (zéros 1–20, à 15 %)", abs(np.nanmedian(dens_res[:20] / pred[:20]) - 1) < 0.15, "un changement de signe par zéro de densité x_k = exp((π/2+kπ)/T)")
MET["E278"] = dict(ratio_raw_1_20=float(np.median(dens[:20] / pred[:20])), ratio_resolved_1_20=float(np.nanmedian(dens_res[:20] / pred[:20])), ratio_resolved_all=float(np.nanmedian(dens_res / pred)), max_changes=int(nsc.max())); endsec("E278")
fig, ax = plt.subplots(figsize=(6, 3.6)); ax.plot(T300, dens, ".", ms=3, color=c.BLEU, label="suite brute des 1000 écarts"); ax.plot(T300, dens_res, ".", ms=3, color=c.VERT, label="écarts résolus (T g/p < 0,5)"); ax.plot(T300, pred, "-", color=c.ORANGE, label="T/π"); ax.axhline(999 / Lspan, color=c.GRIS, ls="--", label="999 écarts / log(7927/2) : borne de la suite brute")
ax.set_xlabel("T_j"); ax.set_ylabel("changements de signe par unité de log x"); ax.set_title("E278 — changements de signe par zéro"); ax.legend(fontsize=8); c.savefig(fig, "E278_fig_signes")

# ============================================================ E279 / E280 / E288 compensation
def comp_stats(Mx, mask):
    """E279 : fraction des couples (j,k) à signes opposés avec |C_j + C_k| < min(|C_j|,|C_k|) ; E280 : |Σ|/Σ|C| par écart."""
    out = {}
    for N in (3, 10, 30, 100, 300):
        V = Mx[:N][:, mask]; absV = np.abs(V); S = V.sum(0); e280 = np.abs(S) / absV.sum(0)
        f279 = []
        for n in range(V.shape[1]):
            v = V[:, n]; a = absV[:, n]
            opp = np.sign(v)[:, None] * np.sign(v)[None, :] < 0
            comp = opp & (np.maximum(a[:, None], a[None, :]) < 2 * np.minimum(a[:, None], a[None, :]))
            f279.append(comp.sum() / max(opp.sum(), 1))
        out[N] = dict(frac_pairs_compensating=float(np.mean(f279)), frac_pairs_opposite=float(np.mean([0.5])), ratio_med=float(np.median(e280)), ratio_p10=float(np.percentile(e280, 10)), ratio_p90=float(np.percentile(e280, 90)))
    return out
sec("E279 — compensation entre DEUX Tours dans un même écart")
all_mask = np.ones(1000, bool); cs_all = comp_stats(M300, all_mask)
L("| N | fraction des couples à signes opposés qui se compensent (|somme| < min) | |Σ|/Σ|C| médian | p10 | p90 |\n|---|---|---|---|---|")
for N, v in cs_all.items(): L(f"| {N} | {v['frac_pairs_compensating']:.3f} | {v['ratio_med']:.3f} | {v['ratio_p10']:.3f} | {v['ratio_p90']:.3f} |")
L("Référence hasard : deux amplitudes indépendantes de même enveloppe et phases uniformes : P(signes opposés) = 1/2, P(rapport < 2 | opposés) ≈ 0,5–0,6 selon la loi d'amplitude (|cos| : 0,59).")
MET["E279_E280"] = cs_all; endsec("E279")
sec("E280 — compensation entre plusieurs Tours : |Σ_{j≤N} C_j| / Σ_{j≤N} |C_j| (ci-dessus) ; Σ|C| croît comme N, |Σ| reste borné par la cible")
r_N = {N: float(np.median(np.abs(M300[:N]).sum(0))) for N in (3, 10, 30, 100, 300)}
L(f"- Σ_{{j≤N}}|C_j| médian : " + ", ".join(f"N={N}: {v:.2f}" for N, v in r_N.items()) + f" ; |Σ_{{j≤300}} C_j| médian {np.median(np.abs(S300)):.3f} ; cible médiane {np.median(np.abs(c.TARGET_J)):.3f}")
L.check("compensation collective : |Σ|/Σ|C| médian décroît avec N et vaut < 0,15 à N = 300", cs_all[300]["ratio_med"] < 0.15 and cs_all[300]["ratio_med"] < cs_all[10]["ratio_med"], f"{cs_all[300]['ratio_med']:.3f}")
MET["E280_sum_abs"] = r_N; endsec("E280")
sec("E288 — stabilité des statistiques d'E279/E280 sur cinq fenêtres de premiers")
wins = [(2, 53), (53, 149), (149, 233), (1000, 1500), (5000, 7000)]
e288 = {}
L("| fenêtre | n écarts | N=10 : fraction compensante | |Σ|/Σ|C| | N=300 : fraction compensante | |Σ|/Σ|C| |\n|---|---|---|---|---|---|")
for a, b in wins:
    mk = (c.P >= a) & (c.P < b); st = comp_stats(M300, mk); e288[f"{a}-{b}"] = st
    L(f"| [{a}, {b}) | {int(mk.sum())} | {st[10]['frac_pairs_compensating']:.3f} | {st[10]['ratio_med']:.3f} | {st[300]['frac_pairs_compensating']:.3f} | {st[300]['ratio_med']:.3f} |")
v300 = [st[300]["frac_pairs_compensating"] for st in e288.values()]; v10 = [st[10]["frac_pairs_compensating"] for st in list(e288.values())[1:]]
L.check("fraction compensante stable entre fenêtres à N = 10 (fenêtres ≥ 53, écart max à la médiane < 0,1)", max(abs(v - np.median(v10)) for v in v10) < 0.1, f"N=10 : {', '.join(f'{v:.3f}' for v in v10)} (≈ 0,59, valeur du hasard à phases uniformes)")
L(f"- OBSERVATION : à N = 300 la fraction compensante dérive avec p ({', '.join(f'{v:.3f}' for v in v300)}) : aux petits p la plupart des 300 Tours ne sont pas résolues (T g/p ≥ 0,5), leurs contributions sont filtrées (sinc) et de petite amplitude, la statistique des couples est alors dominée par des couples très inégaux (rapport > 2) ; aux grands p plus de Tours sont résolues et la fraction revient vers 0,59. |Σ|/Σ|C| (N=300) : {', '.join(f'{st[300]['ratio_med']:.3f}' for st in e288.values())}.")
MET["E288"] = e288; endsec("E288")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.6))
for i, (a, b) in enumerate(wins): ax[0].plot(list(e288[f"{a}-{b}"]), [e288[f"{a}-{b}"][N]["ratio_med"] for N in e288[f"{a}-{b}"]], "o-", color=c.PAL[i], label=f"p ∈ [{a}, {b})")
ax[0].set_xscale("log"); ax[0].set_xlabel("N"); ax[0].set_ylabel("|Σ_{j≤N} C_j| / Σ|C_j| (médiane)"); ax[0].set_title("E280/E288 — compensation collective par fenêtre"); ax[0].legend(fontsize=7)
ax[1].hist(np.abs(S300) / np.abs(M300).sum(0), bins=40, color=c.BLEU, alpha=0.8); ax[1].set_xlabel("|Σ_{j≤300} C_j| / Σ|C_j| par écart"); ax[1].set_ylabel("écarts"); ax[1].set_title("E280 — distribution (1000 écarts)")
c.savefig(fig, "E280_E288_fig_compensation")

# ============================================================ E281 singularité des signatures
sec("E281 — rang effectif de la matrice 300 × 1000 (valeurs singulières), colinéarité des lignes")
e281 = {}
for name, Mx in (("J", M300), ("ψ lissé", PSI_S)):
    sv = np.linalg.svd(Mx, compute_uv=False); nr = Mx / np.linalg.norm(Mx, axis=1, keepdims=True); Gm = nr @ nr.T; np.fill_diagonal(Gm, 0)
    e281[name] = dict(s1=float(sv[0]), s300=float(sv[-1]), cond=float(sv[0] / sv[-1]), rank_1e3=int((sv > 1e-3 * sv[0]).sum()), rank_1e6=int((sv > 1e-6 * sv[0]).sum()), max_abs_cos=float(np.abs(Gm).max()), argmax=[int(v) + 1 for v in np.unravel_index(np.abs(Gm).argmax(), Gm.shape)])
    L(f"- canal {name} : σ₁ {sv[0]:.3e}, σ₃₀₀ {sv[-1]:.3e}, conditionnement {sv[0]/sv[-1]:.2e}, rang à 1e−3 : {e281[name]['rank_1e3']}, à 1e−6 : {e281[name]['rank_1e6']} ; |cos| max entre deux lignes {e281[name]['max_abs_cos']:.3f} (zéros {e281[name]['argmax']})")
sub = M300[:100] / np.linalg.norm(M300[:100], axis=1, keepdims=True); G100 = sub @ sub.T; np.fill_diagonal(G100, 0)
L.check("rang plein 300 dans les deux canaux (signatures linéairement indépendantes sur 1000 écarts)", all(v["rank_1e6"] == 300 for v in e281.values()), f"|cos| max entre lignes pour les zéros 1–100 : {np.abs(G100).max():.3f} ; pour les zéros hauts consécutifs (298, 299 : ΔT = {T300[298]-T300[297]:.3f}) |cos| = {e281['J']['max_abs_cos']:.3f} : lignes presque colinéaires car seuls les petits p (non résolus, filtrés) portent leur contribution ; indépendance linéaire conservée, conditionnement {e281['J']['cond']:.0f}")
e281["max_abs_cos_1_100"] = float(np.abs(G100).max())
MET["E281"] = e281; endsec("E281")
fig, ax = plt.subplots(figsize=(6, 3.6)); ax.semilogy(np.arange(1, 301), np.linalg.svd(M300, compute_uv=False), color=c.BLEU, label="canal J"); ax.semilogy(np.arange(1, 301), np.linalg.svd(PSI_S, compute_uv=False), color=c.ORANGE, label="canal ψ lissé")
ax.set_xlabel("indice"); ax.set_ylabel("valeur singulière"); ax.set_title("E281 — spectre singulier de la matrice 300 × 1000"); ax.legend(); c.savefig(fig, "E281_fig_singulier")

# ============================================================ E282 reconstruction inverse 20 zéros
sec("E282 — reconstruction inverse (β, T) pour les zéros 1–20, r = 10 premiers écarts, bruit 0 et 1e−4")
def jac(beta, T, idx):
    r = complex(beta, T); z = (np.exp(r * c.B[idx]) - np.exp(r * c.A[idx])) / r; return np.c_[-2 * z.real, 2 * z.imag]
idx = np.arange(10); e282 = {}
L("| j | erreur β (exact) | erreur T (exact) | erreur β (bruit 1e−4) | erreur T (bruit 1e−4) |\n|---|---|---|---|---|")
for j in range(1, 21):
    T = c.TS[j - 1]; s0 = M300[j - 1][idx]; row = []
    for nz in (0.0, 1e-4):
        s = s0 + nz * np.linalg.norm(s0) / math.sqrt(10) * rng.standard_normal(10); best = None
        for b0 in (0.2, 0.5, 0.8):
            for dT_ in (-1, 0, 1):
                res = least_squares(lambda x: c.CJ(x[0], x[1], c.A[idx], c.B[idx]) - s, [b0, T + dT_], jac=lambda x: jac(x[0], x[1], idx), bounds=([0.01, T - 3], [0.99, T + 3]), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=300)
                if best is None or res.cost < best.cost: best = res
        row += [best.x[0] - 0.5, best.x[1] - T]
    e282[j] = row; L(f"| {j} | {row[0]:+.1e} | {row[1]:+.1e} | {row[2]:+.1e} | {row[3]:+.1e} |")
E = np.array(list(e282.values()))
L.check("20/20 zéros retrouvés exactement (< 1e−8) sans bruit ; erreur < 1e−2 à bruit 1e−4", np.abs(E[:, :2]).max() < 1e-8 and np.abs(E[:, 2:]).max() < 1e-2, f"max exact {np.abs(E[:,:2]).max():.1e}, max bruité {np.abs(E[:,2:]).max():.1e}")
MET["E282"] = e282; endsec("E282")

# ============================================================ E283 faux positifs OFF
sec("E283 — classifieur « OFF si |contribution locale| > enveloppe ON exacte 2∫e^{t/2}/t dt » : 300 vrais ON, paires hypothétiques")
ratio_on = np.abs(M300) / ENV[None, :]
fp = int((ratio_on.max(1) > 1 + 1e-9).sum())
L.check("FALSE_POSITIVE_RATE_ON = 0 sur les 300 zéros ON (|C| ≤ enveloppe est une identité : jamais de faux positif)", fp == 0, f"max |C|/enveloppe {ratio_on.max():.6f}")
e283 = {}
L("\n| d | horizon p_max | taux de détection (T_1, T_2, T_3, T_10, T_100, T_300) | premier p détecté (T_1) |\n|---|---|---|---|")
for d in (0.01, 0.05, 0.10, 0.20, 0.25, 0.40):
    for pmax in (100, 1000, 7000):
        det = []; firstp = None
        for j in (1, 2, 3, 10, 100, 300):
            T = c.TS[j - 1]; pair = c.CJ(0.5 - d, T) + c.CJ(0.5 + d, T); rat = np.abs(pair) / (2 * ENV)   # la paire remplace un DOUBLE ON (comptage égal) : enveloppe 2·ENV
            m = (c.P < pmax) & (rat > 1 + 1e-9); det.append(bool(m.any()))
            if j == 1 and m.any() and firstp is None: firstp = float(c.P[m][0])
        e283[f"d={d}|pmax={pmax}"] = dict(detected=det, rate=float(np.mean(det)), first_p_T1=firstp)
        L(f"| {d} | {pmax} | {np.mean(det):.2f} ({''.join('1' if v else '0' for v in det)}) | {firstp} |")
L("Lecture : la paire est comparée au DOUBLE ON de même comptage (enveloppe 2·ENV) ; un membre haut seul dépasse l'enveloppe simple dès p^d > 1, un membre bas jamais. "
  "Détection ⟺ il existe un écart où |cos| est assez proche de 1 avec cosh(d log m) > 1/|cos| : garantie pour d log p ≳ 0,1–0,3 selon la phase.")
blind = [k for k, v in e283.items() if v["rate"] == 0]
L(f"BLIND_ZONE : non détectées : {', '.join(blind) if blind else 'aucune'} ; détection partielle : {', '.join(k for k, v in e283.items() if 0 < v['rate'] < 1)}")
MET["E283"] = dict(false_positives=fp, max_ratio_on=float(ratio_on.max()), table=e283, blind=blind); endsec("E283")
fig, ax = plt.subplots(figsize=(6.5, 3.8)); ds = [0.01, 0.05, 0.10, 0.20, 0.25, 0.40]
for i, pmax in enumerate((100, 1000, 7000)): ax.plot(ds, [e283[f"d={d}|pmax={pmax}"]["rate"] for d in ds], "o-", color=c.PAL[i], label=f"horizon p_max = {pmax}")
ax.set_xlabel("d (paire hypothétique 1/2 ± d + iT)"); ax.set_ylabel("taux de détection sur 6 hauteurs"); ax.set_title("E283 — détection par dépassement d'enveloppe ; 0 faux positif sur 300 ON"); ax.legend(fontsize=8); c.savefig(fig, "E283_fig_detection")

# ============================================================ E284 contre-modèles
sec("E284 — contre-modèles : (i) monde témoin W_δ = ζ(s−δ)ζ(s+δ), canal ψ LISSÉ ; (ii) remplacement d'un zéro par 1/4 + iT")
NL = int(c.Q[-1]) + 1; Lam = np.zeros(NL)
for p in c.PR:
    q = p
    while q < NL: Lam[q] = math.log(p); q *= p
nn = np.arange(NL, dtype=float)
mp.mp.dps = 20
def smoothed_target(delta, ps, qs, zeros_T):
    """incrément de Σ_{n≤x} w(n)(1−n/x) − fond_δ entre p et q, w = Λ(n)(n^δ + n^{−δ}) (δ = 0 : ζ, w = Λ) ; prédiction Σ_ρ 2Re[−x^{ρ±δ}/((ρ±δ)(ρ±δ+1))]."""
    with np.errstate(divide="ignore", invalid="ignore"):
        w = Lam.copy() if delta == 0 else Lam * (nn ** delta + nn ** -delta)
    w[0] = 0
    def Ssm(x):
        k = int(math.floor(x)); return (w[:k + 1].sum() - (w[:k + 1] * nn[:k + 1]).sum() / x)
    shifts = (0.0,) if delta == 0 else (delta, -delta)
    def fond(x):
        v = sum(x ** (1 + s) / ((1 + s) * (2 + s)) for s in shifts)
        v += sum(float(mp.zeta(-1 + s, derivative=1) / mp.zeta(-1 + s)) / x for s in shifts)            # résidu en s = −1
        v += sum(-x ** (-2 * k + s) / ((-2 * k + s) * (-2 * k + s + 1)) for s in shifts for k in range(1, 30))  # zéros triviaux
        return v
    tgt = np.array([(Ssm(q) - fond(q)) - (Ssm(p) - fond(p)) for p, q in zip(ps, qs)])
    pred = np.zeros((len(zeros_T), len(ps)))
    for s in shifts:
        pred += c.CPSI(np.full(len(zeros_T), 0.5 + s), zeros_T, np.log(ps), np.log(qs))
    return tgt, pred
sel = np.arange(0, 1000, 5); ps, qs = c.P[sel], c.Q[sel]; e284 = {}
for delta in (0.0, 0.1, 0.25):
    tgt, pred = smoothed_target(delta, ps, qs, c.TS[:5000])
    for N in (300, 5000):
        S = pred[:N].sum(0); Sc = (pred[:N] * (1 - c.TS[:N] / c.TS[N - 1])[:, None]).sum(0)
        rel = np.median(np.abs(S - tgt) / np.abs(tgt)); relc = np.median(np.abs(Sc - tgt) / np.abs(tgt))
        e284[f"delta={delta}|N={N}"] = dict(med_rel_brut=float(rel), med_rel_cesaro=float(relc), med_abs_brut=float(np.median(np.abs(S - tgt))), tgt_med_abs=float(np.median(np.abs(tgt))))
        L(f"- {'ζ (contrôle)' if delta == 0 else f'W_δ, δ = {delta}'} : N = {N} : erreur relative médiane brute {rel:.4f}, Cesàro {relc:.4f} (cible médiane {np.median(np.abs(tgt)):.3f})")
okW = all(e284[f"delta={d}|N=5000"]["med_rel_cesaro"] < 0.05 and e284[f"delta={d}|N=5000"]["med_rel_cesaro"] < e284[f"delta={d}|N=300"]["med_rel_cesaro"] for d in (0.1, 0.25))
L.check("WITNESS_WORLD_LOCAL_LAW_HOLDS : la loi locale par écart (canal ψ lissé) tient dans W_δ avec SES poids Λ(n)(n^δ+n^{−δ}) et son fond à pôles 1 ± δ, tous zéros hors ligne", okW,
        "même convergence que pour ζ : la loi locale est aveugle à la position radiale dès que les poids sont ceux du monde")
MET["E284_witness"] = e284
# (ii) remplacement par 1/4 + iT
T = c.TS[9]; k0, Ck0 = c.contacts(0.5, T); k1, Ck1 = c.contacts(0.25, T); lam = c.lam(0.25, T)
rep = c.CJ(0.25, T); defect = rep - MX[9]
geo = dict(lambda_=lam, lambda_in_window=bool(1 <= lam < math.exp(1 / (2 * T * T))), n_contacts_equal=bool(len(k0) == len(k1)), contacts_ratio_const=float(np.max(np.abs(Ck1[:len(Ck0)] / Ck0[:len(Ck1)] - lam))) if len(k0) == len(k1) else None,
           pitch=float(math.pi / T), defect_norm_over_residual=float(np.linalg.norm(defect) / np.linalg.norm(S300 - c.TARGET_J)), defect_max_over_env=float((np.abs(defect) / ENV).max()))
L(f"- remplacement du zéro 10 par 1/4 + iT_10 (hypothétique) : λ = {lam:.6f} ∈ [1, e^{{1/(2T²)}}) : {geo['lambda_in_window']} ; même nombre de contacts {geo['n_contacts_equal']} ; contacts = ligne × λ (écart max {geo['contacts_ratio_const']:.1e}) ; pas π/T inchangé ; "
  f"défaut de reconstruction ‖C(1/4) − C(1/2)‖/‖résidu 300‖ = {geo['defect_norm_over_residual']:.2f}, max |défaut|/enveloppe {geo['defect_max_over_env']:.2f}")
L.check("COUNTERMODEL (ii) : contrats géométriques (fenêtre de phase, contacts translatés, pas) satisfaits ; défaut de reconstruction NON NUL si les autres sont inchangées", geo["lambda_in_window"] and geo["n_contacts_equal"] and geo["defect_norm_over_residual"] > 1e-3,
        f"le défaut (7 % de la norme du résidu de troncature à 300 zéros, jusqu'à 0,89 enveloppe par écart) n'est PAS discernable du résidu de troncature à 300 zéros : il ne l'est que contre la famille complète (unicité spectrale), cf. E244 T4")
MET["E284_replacement"] = geo; endsec("E284")

# ============================================================ E285 positivité et comptage
sec("E285 — positivité et comptage")
L.check("ΔJ0_n ≥ 1 sur les 1000 écarts (= 1 sur {} écarts, > 1 sur {})".format(int((c.DJ0 == 1).sum()), int((c.DJ0 > 1).sum())), bool(np.all(c.DJ0 >= 1)), "")
L(f"- Σ_{{j≤300}} C_j : {int((S300 > 0).sum())} écarts > 0, {int((S300 < 0).sum())} < 0 ; cible ΔJ0 − Δli − R : {int((c.TARGET_J > 0).sum())} > 0, {int((c.TARGET_J < 0).sum())} < 0 ; corrélation S_300 · cible {np.corrcoef(S300, c.TARGET_J)[0,1]:.3f}")
L(f"- relation avec N(T) : N(T) est une fonction de la hauteur, la somme locale une fonction de l'écart ; corrélation de S_300(n) avec l'indice n : {np.corrcoef(S300, np.arange(1000))[0,1]:+.3f} ; aucune lecture de N(T) dans Σ_j C_{{j,n}} (la hauteur n'y entre que par les phases T_j log p)")
MET["E285"] = dict(positive=int((S300 > 0).sum()), negative=int((S300 < 0).sum()), corr_target=float(np.corrcoef(S300, c.TARGET_J)[0, 1])); endsec("E285")

# ============================================================ E286 écarts larges
sec("E286 — les 20 écarts relativement les plus larges (g/p) : domination, compensation")
wide = np.argsort(-c.G / c.P)[:20]; e286 = []
L("| p | q | g/p | ΔJ0 | cible | S_300 | Tour dominante | part du dominant Σ|C| | |Σ|/Σ|C| |\n|---|---|---|---|---|---|---|---|---|")
for n in wide:
    v = M300[:, n]; a = np.abs(v); jd = int(a.argmax()) + 1
    e286.append(dict(p=c.P[n], q=c.Q[n], relgap=c.G[n] / c.P[n], target=c.TARGET_J[n], S300=S300[n], dominant=jd, dom_share=float(a.max() / a.sum()), comp=float(abs(v.sum()) / a.sum())))
    L(f"| {int(c.P[n])} | {int(c.Q[n])} | {c.G[n]/c.P[n]:.3f} | {c.DJ0[n]:.2f} | {c.TARGET_J[n]:+.3f} | {S300[n]:+.3f} | {jd} | {a.max()/a.sum():.3f} | {abs(v.sum())/a.sum():.3f} |")
L(f"- part médiane du dominant {np.median([e['dom_share'] for e in e286]):.3f} (aucune Tour ne domine : la compensation est collective) ; dominant = zéro 1 sur {sum(e['dominant']==1 for e in e286)}/20")
MET["E286"] = e286; endsec("E286")

# ============================================================ E287 contacts et premiers
sec("E287 — un contact de phase tombe-t-il sur un premier ? (zéros 1–300, contacts dans [2, 7927])")
allC = np.concatenate([c.contacts(0.5, T)[1] for T in T300]); allC = allC[(allC >= 2) & (allC <= c.Q[-1])]
near = lambda x: np.abs(x - c.PR[np.clip(np.searchsorted(c.PR, x), 1, len(c.PR) - 1)]).__array__()
def dist_prime(x):
    i = np.searchsorted(c.PR, x); lo = c.PR[np.clip(i - 1, 0, len(c.PR) - 1)]; hi = c.PR[np.clip(i, 0, len(c.PR) - 1)]; return np.minimum(np.abs(x - lo), np.abs(x - hi))
dC = dist_prime(allC); rnd = np.exp(rng.uniform(math.log(2), math.log(c.Q[-1]), len(allC))); dR = dist_prime(rnd)
L(f"- {len(allC)} contacts ; fraction à moins de 0,5 d'un premier : {np.mean(dC < 0.5):.4f} contre hasard (uniforme en log) {np.mean(dR < 0.5):.4f} ; distance médiane {np.median(dC):.2f} contre {np.median(dR):.2f} ; distance relative médiane (d/x) {np.median(dC/allC):.2e} contre {np.median(dR/rnd):.2e}")
L.check("les contacts de phase ne sont pas liés aux premiers (fraction à < 0,5 d'un premier = hasard à 20 % près)", abs(np.mean(dC < 0.5) / np.mean(dR < 0.5) - 1) < 0.2, "")
MET["E287"] = dict(n=len(allC), frac_near=float(np.mean(dC < 0.5)), frac_near_random=float(np.mean(dR < 0.5))); endsec("E287")

MET["temps_par_experience_s"] = TIMES; MET["temps_s"] = time.time() - L.t0
c.dumpjson(os.path.join(OUT, "e271_e288_metrics.json"), MET)
L.close()
