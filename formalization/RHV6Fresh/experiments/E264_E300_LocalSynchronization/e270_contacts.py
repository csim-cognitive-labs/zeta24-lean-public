#!/usr/bin/env python3
"""E270 — contacts de phase et contributions locales, zéros 1–20, 1000 écarts (canal J).
Contacts C_k = exp((arctan(T/β) + kπ)/T) : x^ρ/ρ réel ; extrema de b(x) = −2Re Ei(ρ log x) en D_k : cos(T log x) = 0 ;
zéros X_k de b(x) : ni l'un ni l'autre. AVERTISSEMENT : zéros 1–20 = zéros ON certifiés hors Lean (1–3 démontrés dans Lean)."""
import os, math, time
import numpy as np
from scipy.optimize import brentq
import matplotlib.pyplot as plt
import common_e268 as c

OUT = os.path.join(c.HERE, "E270_contacts_contributions")
L = c.Log(os.path.join(OUT, "e270_output.md"))
L("# E270 — contacts et contributions (zéros 1–20, canal J)\n\n" + c.AVERTISSEMENT + "\n")
MET = {"avertissement": c.AVERTISSEMENT}
MX = np.load(os.path.join(c.HERE, "_CJ5000.npy"))
ENV = c.envelope_J(0.5)                               # 2 ∫ e^{t/2}/t dt, exacte

# ---------------------------------------------------------------- 0. formule exacte de l'auteur
L("## 0. Formule exacte de l'auteur : C(a,b) = −2 ∫_a^b t^{β−1} cos(T log t)/log t dt")
L("Densité locale D(x) = −2 x^{β−1} cos(T log x)/log x ; dC/dx = D(x) ; signe de D = −signe de cos(T log x) ; zéros de la densité "
  "x_k = exp((π/2 + kπ)/T), INDÉPENDANTS de β. Aucune oscillation harmonique à amplitude fixe n'est substituée : la densité porte l'enveloppe x^{β−1}/log x.")
import mpmath as mp
mp.mp.dps = 25
err_int = []; 
for (bt, j, n) in [(0.5, 1, 0), (0.5, 1, 5), (0.5, 1, 100), (0.5, 1, 999), (0.5, 10, 3), (0.5, 10, 300), (0.5, 100, 50), (0.5, 300, 999),
                   (0.25, 1, 0), (0.25, 1, 30), (0.25, 10, 500), (0.4, 2, 7), (0.4, 100, 900), (0.75, 1, 0), (0.75, 10, 60), (0.9, 3, 200),
                   (0.1, 1, 2), (0.6, 20, 40), (0.3, 300, 100), (0.5, 20, 999), (0.25, 300, 0), (0.75, 300, 999)]:
    Tj = c.TS[j - 1]; a_, b_ = mp.mpf(c.P[n]), mp.mpf(c.Q[n])
    exact = -2 * mp.quad(lambda t: t ** (bt - 1) * mp.cos(Tj * mp.log(t)) / mp.log(t), [a_, b_])
    viaEi = float(c.CJ(bt, Tj)[n])
    err_int.append(abs(float(exact) - viaEi))
L.check("EXACT_INTEGRAL_EQUALS_EI : −2∫_a^b t^{β−1}cos(T log t)/log t dt = −2Re[Ei(ρ log b) − Ei(ρ log a)] sur 22 cellules (β ∈ {0,1…0,9}, T_1…T_300)",
        max(err_int) < 1e-10, f"écart max {max(err_int):.2e}")
MET["exact_integral_vs_Ei_max_err"] = float(max(err_int))
# zéros de la densité indépendants de β : x_k(β) calculés par racines de D pour β ∈ {0,25 ; 0,5 ; 0,75}
T1 = c.TS[0]; xk_pred = np.exp((math.pi / 2 + np.arange(5, 40) * math.pi) / T1)
dev_beta = []
for bt in (0.25, 0.5, 0.75):
    roots = [brentq(lambda x: -2 * x ** (bt - 1) * math.cos(T1 * math.log(x)) / math.log(x), xp * math.exp(-0.3 / T1), xp * math.exp(0.3 / T1), xtol=1e-13) for xp in xk_pred]
    dev_beta.append(np.max(np.abs(np.log(np.array(roots) / xk_pred))))
L.check("DENSITY_SIGN_CHANGES_BETA_INDEPENDENT : racines de D(x) pour β = 0,25 / 0,5 / 0,75 = exp((π/2+kπ)/T) (T_1, k = 5…39)", max(dev_beta) < 1e-12, f"écart log max {max(dev_beta):.1e}")
MET["density_zeros_beta_dev_max"] = float(max(dev_beta))

rows = []
stats = {}
for j in range(1, 21):
    T = c.TS[j - 1]; rho = complex(0.5, T); argr = math.atan(2 * T)
    Cn = MX[j - 1]
    k, Ck = c.contacts(0.5, T)
    ncont = np.histogram(Ck, bins=np.r_[c.P, c.Q[-1]])[0]           # contacts par écart
    pha = np.mod(T * c.A - argr, 2 * math.pi); phb = np.mod(T * c.B - argr, 2 * math.pi)
    phm = T * np.log(c.M) - argr
    # (i) signe de C vs −cos(phase au milieu)  [intégrande −2 Re e^{ρt}/t = −2 e^{t/2} cos(Tt)/t : le signe exact est celui de −cos(T log m), SANS arg ρ]
    sgn_ok_argrho = np.mean(np.sign(Cn) == np.sign(-np.cos(phm)))
    sgn_ok_plain = np.mean(np.sign(Cn) == np.sign(-np.cos(T * np.log(c.M))))
    resolved = T * c.G / c.P < 0.5
    sgn_ok_plain_res = np.mean((np.sign(Cn) == np.sign(-np.cos(T * np.log(c.M))))[resolved])
    # (ii) approximation du point milieu : deux variantes
    approx_J = -2 * c.G * c.P ** -0.5 * np.cos(T * c.A) / np.log(c.P)                      # densité e^{ρt}/t au bord gauche
    approx_mid = -2 * c.G * c.M ** -0.5 * np.cos(T * np.log(c.M)) / np.log(c.M)            # au milieu géométrique
    approx_rho = -2 * c.G * c.P ** -0.5 * np.real(np.exp(1j * T * c.A) / rho) / np.log(c.P)  # variante avec 1/ρ (énoncé de mission)
    relJ = np.abs(approx_J - Cn) / np.maximum(np.abs(Cn), 1e-300); relM = np.abs(approx_mid - Cn) / np.maximum(np.abs(Cn), 1e-300)
    relR = np.abs(approx_rho - Cn) / np.maximum(np.abs(Cn), 1e-300)
    # amplitude normalisée : |C| p^{1/2} log p / g ∈ [0, 2] (enveloppe exacte) ; variante de la mission avec |ρ|
    amp = np.abs(Cn) * c.P ** 0.5 * np.log(c.P) / c.G; amp_rho = amp * abs(rho)
    env_ratio = np.abs(Cn) / ENV
    # (iii) zéros X_k de b(x) = −2 Re Ei(ρ log x) contre contacts C_k et extrema D_k
    u = np.linspace(math.log(2), math.log(c.Q[-1]), 40000); bu = -2 * np.real(c.ei(rho * u))
    sc = np.nonzero(np.sign(bu[:-1]) * np.sign(bu[1:]) < 0)[0]
    Xk = np.array([math.exp(brentq(lambda t: -2 * float(np.real(c.ei(np.array([rho * t]))[0])), u[i], u[i + 1], xtol=1e-14)) for i in sc])
    # contact le plus proche en log
    lc = np.log(Ck); lx = np.log(Xk)
    # décalage par rapport au contact PRÉCÉDENT (les zéros de b tombent entre deux contacts)
    lc_all = (math.atan(2 * T) + np.arange(-5, len(k) + 5 + k[0]) * math.pi) / T
    near = np.array([lc_all[lc_all <= v + 1e-12].max() for v in lx]); off = lx - near
    off_pred_extremum = math.atan(0.5 / T) / T          # log(x_k/C_k) : x_k = zéros de la densité = extrema de b, Lean extremum_contact_offset
    off_pred_crossing = math.pi / (2 * T)               # ordre dominant Ei(z) ~ e^z/z : zéro de cos(T log x − arg ρ)
    # trois familles DISTINCTES : x_k (zéros de la densité, β-indépendants), C_k (contacts de phase), X_k (racines de la contribution cumulée b)
    kk = np.arange(math.ceil((T * math.log(2) - math.pi / 2) / math.pi), math.floor((T * math.log(c.Q[-1]) - math.pi / 2) / math.pi) + 1)
    xk = np.exp((math.pi / 2 + kk * math.pi) / T)
    lxk = np.log(xk)
    # C_k relatif au x_k précédent : identité log(C_k/x_k) = (arctan(T/β) − π/2)/T = −arctan(β/T)/T
    ck_rel = np.array([lc_ - lxk[lxk <= lc_ + 1e-12].max() for lc_ in lc if lxk[lxk <= lc_ + 1e-12].size])
    id_Ck_xk = float(np.max(np.abs(ck_rel - (math.pi - math.atan(0.5 / T)) / T)))   # C_k est à (π − arctan(β/T))/T après le x_{k} précédent, soit −arctan(β/T)/T avant le suivant
    Xk_rel = np.array([v - lxk[lxk <= v + 1e-12].max() for v in lx if lxk[lxk <= v + 1e-12].size])
    fam = dict(n_xk=len(xk), n_Ck=len(Ck), n_Xk=len(Xk), log_Ck_over_xk_identity_max_dev=id_Ck_xk, log_Ck_over_xk=-math.atan(0.5 / T) / T,
               log_Xk_over_xk_median=float(np.median(Xk_rel)), log_Xk_over_xk_std=float(np.std(Xk_rel)),
               min_pairwise_sep_xk_Ck=float(np.min(np.abs(lxk[:, None] - lc[None, :]))), min_pairwise_sep_xk_Xk=float(np.min(np.abs(lxk[:, None] - lx[None, :]))),
               min_pairwise_sep_Ck_Xk=float(np.min(np.abs(lc[:, None] - lx[None, :]))))
    stats[j] = dict(T=T, n_contacts=len(k), gaps_with_contact=int((ncont > 0).sum()), gaps_with_two_contacts=int((ncont > 1).sum()),
                    sign_match_plain=float(sgn_ok_plain), sign_match_plain_resolved=float(sgn_ok_plain_res), sign_match_argrho=float(sgn_ok_argrho),
                    midpoint_relerr_median_resolved=float(np.median(relM[resolved])), leftpoint_relerr_median_resolved=float(np.median(relJ[resolved])),
                    rho_variant_relerr_median=float(np.median(relR[resolved])), amp_max=float(amp.max()), amp_rho_max=float(amp_rho.max()),
                    env_ratio_max=float(env_ratio.max()), env_ratio_median=float(np.median(env_ratio)),
                    n_crossings=len(Xk), offset_median=float(np.median(off)), offset_std=float(np.std(off)),
                    offset_pred_extremum=off_pred_extremum, offset_pred_crossing=off_pred_crossing, resolved_fraction=float(resolved.mean()), families=fam)
    rows.append([j, T, len(k), int((ncont > 0).sum()), int((ncont > 1).sum()), sgn_ok_plain, sgn_ok_plain_res, np.median(relM[resolved]), np.median(relR[resolved]), amp.max(), env_ratio.max(), len(Xk), np.median(off), off_pred_crossing, off_pred_extremum])
    if j in (1, 2, 10):
        np.savetxt(os.path.join(OUT, f"contrib_zero{j}.csv"), np.c_[c.P, c.Q, c.G, Cn, ncont, pha, phb, amp, env_ratio, approx_mid, relM], delimiter=",",
                   header="p,q,g,C_J,n_contacts_in_gap,phase_a,phase_b,amp_norm,env_ratio,approx_midpoint,relerr_midpoint", comments="")
MET["zeros"] = stats
L("| j | T_j | contacts dans [2, 7927] | écarts avec ≥1 contact | écarts avec ≥2 | signe = −cos(T log m) (tous) | (résolus T·g/p<0,5) | err. rel. médiane point milieu (résolus) | variante 1/ρ | max |C|√p log p/g | max |C|/enveloppe | zéros X_k de b | médiane log(X_k/C_k) | π/(2T) | arctan(1/(2T))/T |")
L("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    L("| " + " | ".join(f"{v:.4g}" if isinstance(v, float) else str(v) for v in r) + " |")
L("\n### Trois familles de points distinctes (par zéro) : x_k zéros de la densité (β-indépendants), C_k contacts de phase, X_k croisements de li\n")
L("| j | #x_k | #C_k | #X_k | log(C_k/x_k) identité −arctan(β/T)/T : écart max | valeur −arctan(1/(2T))/T | log(X_k/x_k) médiane | σ | séparation log min x_k–C_k | x_k–X_k | C_k–X_k |")
L("|---|---|---|---|---|---|---|---|---|---|---|")
for j, s_ in stats.items():
    f = s_["families"]
    L(f"| {j} | {f['n_xk']} | {f['n_Ck']} | {f['n_Xk']} | {f['log_Ck_over_xk_identity_max_dev']:.1e} | {f['log_Ck_over_xk']:+.3e} | {f['log_Xk_over_xk_median']:+.4f} | {f['log_Xk_over_xk_std']:.1e} | {f['min_pairwise_sep_xk_Ck']:.2e} | {f['min_pairwise_sep_xk_Xk']:.2e} | {f['min_pairwise_sep_Ck_Xk']:.2e} |")
F = np.array([[s_["families"]["log_Ck_over_xk_identity_max_dev"], s_["families"]["min_pairwise_sep_xk_Ck"], s_["families"]["min_pairwise_sep_xk_Xk"], s_["families"]["min_pairwise_sep_Ck_Xk"], s_["families"]["log_Xk_over_xk_median"]] for s_ in stats.values()])
L.check("identité log(C_k/x_k) = (arctan(T/β) − π/2)/T = −arctan(β/T)/T (vérifiée, β = 1/2)", F[:, 0].max() < 1e-9, f"écart max {F[:,0].max():.1e}")
L.check("THREE_POINT_FAMILIES_DISTINCT : x_k, C_k, X_k deux à deux disjoints (séparation log > 0 pour les 20 zéros)", F[:, 1:4].min() > 1e-6,
        f"séparation minimale x_k–C_k {F[:,1].min():.1e} (= arctan(β/T)/T), x_k–X_k {F[:,2].min():.1e}, C_k–X_k {F[:,3].min():.1e} ; X_k ≈ x_k (log(X_k/x_k) médian {np.median(np.abs(F[:,4])):.1e}, à O(1/(T log x)) : le croisement de li est proche du zéro de densité, pas du contact)")
MET["three_families"] = {j: s_["families"] for j, s_ in stats.items()}
A = np.array([[s["sign_match_plain_resolved"], s["midpoint_relerr_median_resolved"], s["rho_variant_relerr_median"], s["env_ratio_max"], s["amp_max"], s["amp_rho_max"],
               s["offset_median"], s["offset_pred_crossing"], s["offset_pred_extremum"], s["offset_std"]] for s in stats.values()])
L.check("(i) relation de signe : sign C_{j,n} = sign(−cos(T_j log m_n)) sur les écarts résolus (≥ 99 %)", A[:, 0].min() > 0.99,
        f"min {A[:,0].min():.4f} ; la phase correcte est T log m SANS arg ρ (l'intégrande du canal J est −2e^{{t/2}}cos(Tt)/t) ; avec arg ρ : {min(s['sign_match_argrho'] for s in stats.values()):.3f}")
L.check("(ii) approximation du point milieu −2 g m^{−1/2} cos(T log m)/log m : erreur relative médiane < 5 % (écarts résolus)", A[:, 1].max() < 0.05,
        f"max des médianes {A[:,1].max():.3f} ; variante avec 1/ρ (énoncé de mission) : {A[:,2].min():.2f}–{A[:,2].max():.2f} (fausse : le facteur 1/ρ appartient au canal ψ brut, pas au canal J)")
L.check("enveloppe exacte |C_{j,n}| ≤ 2∫_a^b e^{t/2}/t dt (identité démontrable) et |C|√p log p/g ≤ 2", A[:, 3].max() <= 1 + 1e-12 and A[:, 4].max() <= 2 + 1e-9,
        f"max |C|/enveloppe {A[:,3].max():.6f} ; max |C|√p log p/g {A[:,4].max():.4f} ; la normalisation avec |ρ| de l'énoncé atteint {A[:,5].max():.1f} (non bornée par 2 : mauvais canal)")
L.check("CONTACT_NE_LI_CROSSING : log(X_k/C_k) ≠ 0 ; ≈ π/(2T) (ordre dominant), ≠ arctan(1/(2T))/T (décalage des extrema)",
        np.all(np.abs(A[:, 6] - A[:, 7]) < 0.25 * A[:, 7]) and np.all(A[:, 6] > 2 * A[:, 8]),
        f"|médiane − π/(2T)|/(π/(2T)) max {np.max(np.abs(A[:,6]-A[:,7])/A[:,7]):.3f} ; médiane/décalage-extremum min {np.min(A[:,6]/A[:,8]):.1f} ; dispersion σ max {A[:,9].max():.2e}")
MET["verdicts"] = dict(sign_relation_min=float(A[:, 0].min()), midpoint_relerr_max=float(A[:, 1].max()), env_ratio_max=float(A[:, 3].max()), crossing_offset_rel_dev_max=float(np.max(np.abs(A[:, 6] - A[:, 7]) / A[:, 7])))
L("\nConclusion : IDENTITÉS EXACTES (démontrables) : enveloppe |C_{j,n}| ≤ 2∫ e^{βt}/t dt (égalité impossible : cos non constant) ; au contact C_k, x^ρ/ρ est réel "
  "(définition) ; extremum de b en D_k avec log(D_k/C_k) = arctan(β/T)/T (Lean `extremum_contact_offset`). APPROCHÉES : relation de signe au milieu (ordre 1 en "
  "T·g/p, exacte seulement si la phase ne traverse pas π/2 + kπ dans l'écart, soit hors des écarts contenant un extremum D_k) ; point milieu à O((T g/p)²) ; "
  "zéros X_k de b décalés de ≈ π/(2T) des contacts avec corrections O(1/(T log x)). Relation EXACTE à retenir : dC/dx = D(x) = −2x^{β−1}cos(T log x)/log x, "
  "signe de D = −signe cos(T log x), zéros de la densité x_k = exp((π/2+kπ)/T) indépendants de β ; les contacts de phase C_k en sont décalés de −arctan(β/T)/T "
  "(la Tour x^ρ/ρ est réelle en C_k ; la densité s'annule en x_k) ; les croisements X_k de li sont proches de x_k, distincts des deux.")

# figure : zéro 1 et zéro 10, contributions / enveloppe / contacts sur une bande
fig, axes = plt.subplots(2, 1, figsize=(11, 6.5))
for ax, j, (lo, hi) in zip(axes, (1, 10), ((30, 200), (60, 200))):
    T = c.TS[j - 1]; m = (c.P >= lo) & (c.P < hi)
    ax.step(c.P[m], MX[j - 1][m], where="post", color=c.BLEU, lw=1.3, label="C_{j,n} (canal J)")
    ax.step(c.P[m], ENV[m], where="post", color=c.GRIS, lw=0.9, ls="--", label="± enveloppe 2∫e^{t/2}/t")
    ax.step(c.P[m], -ENV[m], where="post", color=c.GRIS, lw=0.9, ls="--")
    ax.step(c.P[m], (-2 * c.G * c.M ** -0.5 * np.cos(T * np.log(c.M)) / np.log(c.M))[m], where="post", color=c.ORANGE, lw=0.9, label="point milieu −2g m^{−1/2}cos(T log m)/log m")
    k, Ck = c.contacts(0.5, T, lo, hi); ax.vlines(Ck, -ENV[m].max(), ENV[m].max(), color=c.VERT, lw=0.7, alpha=0.7, label="contacts de phase C_k")
    kk = np.arange(math.ceil((T * math.log(lo) - math.pi / 2) / math.pi), math.floor((T * math.log(hi) - math.pi / 2) / math.pi) + 1)
    ax.vlines(np.exp((math.pi / 2 + kk * math.pi) / T), -ENV[m].max(), ENV[m].max(), color=c.ORANGE, lw=1.0, alpha=0.9, ls=":", label="zéros de la densité x_k")
    u = np.linspace(math.log(lo), math.log(hi), 4000); bu = -2 * np.real(c.ei(complex(0.5, T) * u))
    ax2 = ax.twinx(); ax2.plot(np.exp(u), bu, color=c.ROSE, lw=0.8, alpha=0.8, label="b(x) = −2Re Ei(ρ log x)"); ax2.set_ylabel("b(x)", color=c.ROSE); ax2.grid(False)
    ax.set_xlim(lo, hi); ax.set_title(f"zéro {j}, T = {T:.3f} : contribution par écart, enveloppe, point milieu, contacts (verts) et champ b(x) (rose)")
    ax.set_ylabel("contribution locale"); ax.legend(loc="upper right", fontsize=7); ax2.legend(loc="lower right", fontsize=7)
axes[1].set_xlabel("x / p_n")
c.savefig(fig, "E270_fig_contacts_contributions")
fig, ax = plt.subplots(1, 2, figsize=(11, 3.8))
js = list(stats)
ax[0].plot(js, [stats[j]["offset_median"] for j in js], "o", color=c.BLEU, label="médiane log(X_k/C_k) mesurée")
ax[0].plot(js, [stats[j]["offset_pred_crossing"] for j in js], "-", color=c.ORANGE, label="π/(2T) (ordre dominant)")
ax[0].plot(js, [stats[j]["offset_pred_extremum"] for j in js], "--", color=c.VERT, label="arctan(1/(2T))/T (décalage des extrema D_k, Lean)")
ax[0].set_yscale("log"); ax[0].set_xlabel("zéro j"); ax[0].set_ylabel("décalage logarithmique"); ax[0].set_title("(iii) zéros de b(x) ≠ contacts de phase"); ax[0].legend(fontsize=7)
T = c.TS[0]; resolved = T * c.G / c.P < 0.5
relM = np.abs(-2 * c.G * c.M ** -0.5 * np.cos(T * np.log(c.M)) / np.log(c.M) - MX[0]) / np.abs(MX[0])
ax[1].loglog(c.G / c.P, relM, ".", ms=3, color=c.BLEU, alpha=0.5, label="erreur relative du point milieu (zéro 1)")
gg = np.logspace(-4, 0, 50); ax[1].loglog(gg, (T * gg) ** 2 / 24, "-", color=c.ORANGE, label="(T g/p)²/24 (ordre 2)")
ax[1].set_xlabel("largeur relative g_n/p_n"); ax[1].set_ylabel("erreur relative"); ax[1].set_ylim(1e-8, 1e2); ax[1].set_title("(ii) approximation du point milieu"); ax[1].legend(fontsize=8)
c.savefig(fig, "E270_fig_decalages")
MET["temps_s"] = time.time() - L.t0
c.dumpjson(os.path.join(OUT, "e270_metrics.json"), MET)
L.close()
