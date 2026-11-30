#!/usr/bin/env python3
"""E330 / E331, complément prioritaire (auteur, 2026-10-17) : espace commun u = log x, canal exact J, N = 3 et N = 10.

Ce script ne remplace pas E330/E331 ; il ajoute :
  I.   vérification exacte des identités 1–4 (|Q|^2 = N + 2Σ_{i<j}cos((T_i−T_j)u) ; Re Q = |Q| cos arg Q ;
       dS/dx = −2 Re Q(log x)/(√x log x) ; S(b) − S(a) = −2∫_a^b Re Q(log t)/(√t log t) dt), méthode Ei et
       méthode intégrale séparées ;
  II.  comparaison INTÉGRÉE PAR FENÊTRES avec les premiers : mêmes bornes (milieux d'écarts), même fond F, variation
       exigée ΔC = Δ(J0 − F) contre variation produite ΔS_N ; jamais de dérivée de J0 ;
  III. comparaison des FRÉQUENCES par un lissage explicite et identique des deux côtés : fenêtre de Hann H sur un
       intervalle de u, transformée X(T) = ∫ H(u) e^{−iTu} dμ(u) avec
         côté premiers  dμ_P = −(u/2) e^{−u/2} (dJ0 − dF)  (intégrale de Stieltjes : somme sur les sauts p^m + fond),
         côté zéros     dμ_N = −(u/2) e^{−u/2} dS_N = Re Q_N(u) du   (identité 3).
       Un mode unité cos(T_j u) donne |X(T_j)| ≈ ∫H/2 ; amplitude lue a(T) = |X(T)|/(∫H/2), phase lue arg X(T).
  IV.  tableau commun N = 3 / N = 10.
Aucun zéro fabriqué. Les fréquences utilisées sont celles des zéros connus sur la ligne : rien ici ne conclut à une
impossibilité OFF. Le contrôle « 5000 zéros publiés » donne la fuite spectrale attendue sous le même noyau.
"""
import json, math, sys, time
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "E330_ThreeZeroResultant"))
from resultant_common import (zeros, sieve, counts, Fbg, b_ei, S_ei, b_ei_mp, Q, S_resultant, ODLYZKO, to_json)

INK, MUTED, GRID = "#1f2328", "#6e7781", "#d0d7de"
C3, C10, CP = "#1764b0", "#dc791b", "#8256c9"
LOG = []
def log(*a):
    s = " ".join(map(str, a)); print(s, flush=True); LOG.append(s)

t0 = time.time()
OUT = {}
TT = {3: zeros(3), 10: zeros(10)}

# ============================================================ I. identités
I = {}
for N, T in TT.items():
    u = np.linspace(math.log(2), math.log(1e5), 400001)
    q = Q(T, u)
    cross = np.zeros_like(u)
    for i in range(N):
        for j in range(i + 1, N):
            cross += 2 * np.cos((T[i] - T[j]) * u)
    e1 = np.max(np.abs(np.abs(q) ** 2 - (N + cross)))
    e2 = np.max(np.abs(q.real - np.abs(q) * np.cos(np.angle(q))))
    xs = np.exp(np.linspace(math.log(2.5), math.log(9e4), 300)); h = 1e-6 * xs
    d_num = (S_ei(T, xs + h) - S_ei(T, xs - h)) / (2 * h)
    # dérivée analytique de Ei (indépendante de la formule) : d/dx Ei(ρ log x) = e^{ρ log x}/(ρ log x)·ρ/x
    rho = 0.5 + 1j * T; L = np.log(xs)
    d_ei = np.sum(-2 * np.real(np.exp(np.outer(L, rho)) / (np.outer(L, rho)) * rho[None, :] / xs[:, None]), 1)
    d_q = -2 * np.real(Q(T, L)) / (np.sqrt(xs) * L)
    S0 = sum(b_ei_mp(T, 2.0))
    xe = np.exp(np.linspace(math.log(2), math.log(1e5), 4000))
    m1, m2 = S_ei(T, xe), S_resultant(T, xe, 2.0, S0)
    I[N] = dict(id1_normSq_cross_max_err=float(e1), id2_amp_phase_max_err=float(e2),
                id3_ei_derivative_vs_resultant_max_rel=float(np.max(np.abs(d_ei - d_q) / np.max(np.abs(d_q)))),
                id3_finite_difference_vs_resultant_max_abs=float(np.max(np.abs(d_num - d_q))),
                id4_window_difference_max_err_x_le_1e5=float(np.max(np.abs(np.diff(m1) - np.diff(m2)))),
                id4_cumulative_max_err=float(np.max(np.abs(m1 - m2))))
    log(f"[I N={N}] (1) |Q|² = N + 2Σcos : {e1:.1e} ; (2) Re Q = |Q|cos arg Q : {e2:.1e} ; (3) Ei' analytique contre "
        f"résultante (relatif) {I[N]['id3_ei_derivative_vs_resultant_max_rel']:.1e}, différences finies {I[N]['id3_finite_difference_vs_resultant_max_abs']:.1e} ; "
        f"(4) différences de fenêtre Ei contre intégrale {I[N]['id4_window_difference_max_err_x_le_1e5']:.1e} (cumulé {I[N]['id4_cumulative_max_err']:.1e})")
OUT["identities"] = I

# ============================================================ II. fenêtres communes (milieux d'écarts, x ≤ 1e5)
X = 1e5
P = sieve(int(2 * X)); PX = P[P <= X]
mids = 0.5 * (PX[:-1] + PX[1:])                         # bornes communes : aucun saut n'est sur une borne
_, J0m = counts(P, mids); Fm = Fbg(mids); Cm = J0m - Fm
um = np.log(mids)
B = {N: b_ei(T, mids) for N, T in TT.items()}           # contributions individuelles (méthode 1)
S = {N: B[N].sum(0) for N in TT}
S0 = {N: sum(b_ei_mp(T, mids[0])) for N, T in TT.items()}
Sint = {N: S_resultant(TT[N], mids, mids[0], S0[N]) for N in TT}   # méthode 2, mêmes bornes
OUT["window_bounds"] = dict(rule="milieux m_n = (p_n + p_{n+1})/2", n_bounds=int(len(mids)), x_first=float(mids[0]), x_last=float(mids[-1]))

def window_stats(N, idx):
    """idx : indices des bornes ; fenêtre k = [mids[idx[k]], mids[idx[k+1]]]."""
    T = TT[N]
    dC = np.diff(Cm[idx]); dS = np.diff(S[N][idx]); dSi = np.diff(Sint[N][idx]); dE = dC - dS
    dSj = np.diff(B[N][:, idx], axis=1)
    comp = np.sum(np.abs(dSj), 0) / np.maximum(np.abs(dS), 1e-300)
    ua, ub = um[idx[:-1]], um[idx[1:]]
    # moyennes exactes sur la fenêtre en u (formes fermées) : <|Q|²> = N + <croisés>
    cr = np.zeros(len(ua))
    for i in range(N):
        for j in range(i + 1, N):
            w = T[i] - T[j]; cr += 2 * (np.sin(w * ub) - np.sin(w * ua)) / (w * (ub - ua))
    # vitesse de phase moyenne ΔΦ/Δu (phase déroulée sur grille fine)
    uu = np.linspace(ua.min(), ub.max(), 200001); Ph = np.unwrap(np.angle(Q(T, uu)))
    vphi = (np.interp(ub, uu, Ph) - np.interp(ua, uu, Ph)) / (ub - ua)
    expl = 1 - np.sum((dC - dS) ** 2) / np.sum((dC - dC.mean()) ** 2)
    return dict(n_windows=int(len(dC)), corr_dS_dC=float(np.corrcoef(dS, dC)[0, 1]),
                sign_agreement=float(np.mean(np.sign(dS) == np.sign(dC))), explained_share=float(expl),
                rms_demand_dC=float(np.sqrt(np.mean(dC ** 2))), rms_produced_dS=float(np.sqrt(np.mean(dS ** 2))),
                rms_error_dE=float(np.sqrt(np.mean(dE ** 2))),
                method2_minus_method1_max=float(np.max(np.abs(dSi - dS))),
                median_compensation_ratio=float(np.median(comp)),
                mean_cross_term=float(np.mean(cr)), mean_A2=float(N + np.mean(cr)),
                mean_phase_velocity=float(np.mean(vphi)), mean_T=float(T.mean())), dC, dS
FAM = {}
n = len(mids)
FAM["ecart"] = np.arange(n)
for g in (12, 24, 36):
    FAM[f"fenetre_{g}"] = np.arange(0, n, g)
dec = [int(np.argmin(np.abs(mids - 10.0 ** k))) for k in (1, 2, 3, 4)] + [n - 1]
FAM["decade"] = np.array([0] + dec)
WIN = {}
DC = {}
for N in TT:
    WIN[N] = {}
    for f, idx in FAM.items():
        st, dC, dS = window_stats(N, idx); WIN[N][f] = st; DC[(N, f)] = (dC, dS)
        log(f"[II N={N} {f:11s}] {st['n_windows']:5d} fenêtres : corr ΔS/ΔC {st['corr_dS_dC']:.3f} signes {st['sign_agreement']:.3f} "
            f"part {st['explained_share']:+.3f} ; RMS exigé {st['rms_demand_dC']:.3f} produit {st['rms_produced_dS']:.3f} erreur {st['rms_error_dE']:.3f} ; "
            f"compensation Σ|ΔS_j|/|ΔS| médiane {st['median_compensation_ratio']:.2f} ; <croisés> {st['mean_cross_term']:+.4f} ; "
            f"vitesse de phase {st['mean_phase_velocity']:.3f} (T̄ {st['mean_T']:.3f}) ; méthode 2 − 1 {st['method2_minus_method1_max']:.1e}")
OUT["windows"] = WIN
dW = {N: dict(zip(["x_lo", "x_hi"], [mids[FAM['decade'][:-1]].tolist(), mids[FAM['decade'][1:]].tolist()]),
              dC=DC[(N, 'decade')][0].tolist(), dS=DC[(N, 'decade')][1].tolist()) for N in TT}
OUT["decade_windows"] = dW

# ============================================================ III. fréquences par lissage explicite identique
XS = 1e6
P6 = sieve(int(XS))
pp, lw = [], []                                         # sauts p^m : position u = m log p, poids de dμ_P = −½ log p · p^{−m/2}
for p in P6:
    z = int(p)
    while z <= XS:
        pp.append(math.log(z)); lw.append(-0.5 * math.log(p) / math.sqrt(z)); z *= int(p)
pp, lw = np.array(pp), np.array(lw)

def hann_hat(w, a, b):
    """∫_a^b H(u) e^{−iwu} du, H = ½(1 − cos(2π(u − a)/L)) : forme fermée."""
    L = b - a; k = 2 * math.pi / L
    def g(v):
        v = np.asarray(v, float); out = np.empty(v.shape, complex); sm = np.abs(v) < 1e-9
        out[sm] = L; vv = v[~sm]; out[~sm] = (1 - np.exp(-1j * vv * L)) / (1j * vv); return out
    return np.exp(-1j * w * a) * 0.5 * (g(w) - 0.5 * g(w - k) - 0.5 * g(w + k))

def X_primes(Tg, a, b):
    m = (pp >= a) & (pp <= b); uj, wj = pp[m], lw[m]
    H = 0.5 * (1 - np.cos(2 * math.pi * (uj - a) / (b - a)))
    out = np.zeros(len(Tg), complex)
    for i in range(0, len(Tg), 200):
        out[i:i + 200] = (H[None, :] * wj[None, :] * np.exp(-1j * np.outer(Tg[i:i + 200], uj))).sum(1)
    # fond : +½ e^{u/2}(1 − e^{−u}/(e^{2u} − 1)) du, quadrature fine (régulière)
    ug = np.linspace(a, b, 400001); Hg = 0.5 * (1 - np.cos(2 * math.pi * (ug - a) / (b - a)))
    bg = 0.5 * np.exp(ug / 2) * (1 - np.exp(-ug) / np.expm1(2 * ug)) * Hg
    wq = np.full(len(ug), ug[1] - ug[0]); wq[0] = wq[-1] = 0.5 * wq[0]
    for i in range(0, len(Tg), 50):
        out[i:i + 50] += (np.exp(-1j * np.outer(Tg[i:i + 50], ug)) * (bg * wq)[None, :]).sum(1)
    return out

def X_zeros(Tg, Tz, a, b):
    """∫ H e^{−iTu} Σ cos(T_j u) du = Σ_j ½[Ĥ(T − T_j) + Ĥ(T + T_j)]."""
    out = np.zeros(len(Tg), complex)
    for t in Tz:
        out += 0.5 * (hann_hat(Tg - t, a, b) + hann_hat(Tg + t, a, b))
    return out

Tg = np.round(np.arange(8.0, 56.0, 0.005), 6)
SPEC = {}
WS = {"entiere": (math.log(2), math.log(XS)), "basse": (math.log(2), math.log(1e3)), "haute": (math.log(1e3), math.log(XS))}
for wn, (a, b) in WS.items():
    half = (b - a) / 4                                   # ∫H/2
    XP = X_primes(Tg, a, b)
    X3, X10, X5000 = (X_zeros(Tg, TT[3], a, b), X_zeros(Tg, TT[10], a, b), X_zeros(Tg, ODLYZKO, a, b))
    # pics du côté premiers (premiers seuls) : maxima locaux de |X_P| au-dessus de 0,5 en amplitude lue
    aP = np.abs(XP) / half
    pk = np.flatnonzero((aP[1:-1] > aP[:-2]) & (aP[1:-1] >= aP[2:]) & (aP[1:-1] > 0.5)) + 1
    SPEC[wn] = dict(a=a, b=b, half=half, aP=aP, a3=np.abs(X3) / half, a10=np.abs(X10) / half, a5000=np.abs(X5000) / half,
                    XP=XP, X5000=X5000, peaks=Tg[pk], resolution=4 * math.pi / (b - a))
    log(f"[III {wn}] u ∈ [{a:.3f}, {b:.3f}], résolution Hann ≈ {4*math.pi/(b-a):.2f} ; pics lus sur les premiers seuls "
        f"(amplitude > 0,5) : {np.round(Tg[pk], 3).tolist()}")
    log(f"[III {wn}] RMS sur T ∈ [8, 56] de |X_P − X_5000|/(∫H/2) = {np.sqrt(np.mean(np.abs(XP - X5000) ** 2)) / half:.4f} ; "
        f"|X_P − X_10| : {np.sqrt(np.mean(np.abs(XP - X_zeros(Tg, TT[10], a, b)) ** 2)) / half:.4f} ; "
        f"|X_P − X_3| : {np.sqrt(np.mean(np.abs(XP - X3) ** 2)) / half:.4f}")
MODES = []
for j, t in enumerate(TT[10]):
    k = int(np.argmin(np.abs(Tg - round(t, 3))))
    tj = Tg[k]
    row = dict(j=j + 1, T=float(t))
    for wn in WS:
        sp = SPEC[wn]
        XPj = X_primes(np.array([t]), sp["a"], sp["b"])[0]
        X5j = X_zeros(np.array([t]), ODLYZKO, sp["a"], sp["b"])[0]
        X10j = X_zeros(np.array([t]), TT[10], sp["a"], sp["b"])[0]
        X3j = X_zeros(np.array([t]), TT[3], sp["a"], sp["b"])[0]
        row[f"aP_{wn}"] = float(abs(XPj) / sp["half"]); row[f"phaseP_{wn}"] = float(np.angle(XPj))
        row[f"a5000_{wn}"] = float(abs(X5j) / sp["half"]); row[f"phase5000_{wn}"] = float(np.angle(X5j))
        row[f"a10_{wn}"] = float(abs(X10j) / sp["half"]); row[f"a3_{wn}"] = float(abs(X3j) / sp["half"]) if j < 3 else None
        pk = sp["peaks"]; row[f"nearest_prime_peak_{wn}"] = float(pk[np.argmin(np.abs(pk - t))]) if len(pk) else None
    ub, uh = np.mean(WS["basse"]), np.mean(WS["haute"])
    row["beta_hat_minus_half_primes"] = math.log(row["aP_haute"] / row["aP_basse"]) / (uh - ub)
    row["beta_hat_minus_half_control5000"] = math.log(row["a5000_haute"] / row["a5000_basse"]) / (uh - ub)
    MODES.append(row)
    log(f"[III mode {j+1:2d}] T = {t:.6f} : amplitude lue sur les premiers {row['aP_entiere']:.3f} (contrôle 5000 zéros {row['a5000_entiere']:.3f}), "
        f"phase {row['phaseP_entiere']:+.3f} (contrôle {row['phase5000_entiere']:+.3f}) ; basse/haute {row['aP_basse']:.3f}/{row['aP_haute']:.3f} ; "
        f"(β̂ − 1/2) premiers {row['beta_hat_minus_half_primes']:+.4f}, contrôle {row['beta_hat_minus_half_control5000']:+.4f} ; pic le plus proche {row['nearest_prime_peak_entiere']}")
OUT["spectral"] = {wn: dict(u_window=[sp["a"], sp["b"]], resolution=sp["resolution"], prime_peaks=sp["peaks"].tolist(),
                            rms_P_minus_5000=float(np.sqrt(np.mean(np.abs(sp["XP"] - sp["X5000"]) ** 2)) / sp["half"]))
                   for wn, sp in SPEC.items()}
OUT["modes"] = MODES

# ============================================================ IV. tableau commun
rows = []
for N in (3, 10):
    T = TT[N]; w = WIN[N]
    for f in FAM:
        rows.append(dict(N=N, famille=f, frequences_propres=" ".join(f"{t:.4f}" for t in T),
                         amplitude_moyenne_A2=w[f]["mean_A2"], compensation_interfrequences_croises=w[f]["mean_cross_term"],
                         vitesse_de_phase=w[f]["mean_phase_velocity"], compensation_sum_abs_sur_abs=w[f]["median_compensation_ratio"],
                         variation_exigee_RMS=w[f]["rms_demand_dC"], variation_produite_RMS=w[f]["rms_produced_dS"],
                         erreur_RMS=w[f]["rms_error_dE"], correlation=w[f]["corr_dS_dC"], signes=w[f]["sign_agreement"],
                         part_expliquee=w[f]["explained_share"]))
with open(HERE / "E330_E331_tableau_commun_fenetres.csv", "w") as fh:
    fh.write(",".join(rows[0].keys()) + "\n")
    for r in rows:
        fh.write(",".join(f"{v:.6g}" if isinstance(v, float) else str(v) for v in r.values()) + "\n")
with open(HERE / "E330_E331_tableau_commun_modes.csv", "w") as fh:
    keys = list(MODES[0].keys()); fh.write(",".join(keys) + "\n")
    for r in MODES:
        fh.write(",".join("" if r[k] is None else (f"{r[k]:.6g}" if isinstance(r[k], float) else str(r[k])) for k in keys) + "\n")
OUT["table_windows"] = rows

# ============================================================ figure
fig, ax = plt.subplots(4, 1, figsize=(12, 15))
for a_ in ax:
    a_.grid(True, color=GRID, lw=0.6)
    for s_ in ("top", "right"): a_.spines[s_].set_visible(False)
sp = SPEC["entiere"]
ax[0].plot(Tg, sp["aP"], color=CP, lw=1.0, label="premiers seuls : |X_P(T)|/(∫H/2)")
ax[0].plot(Tg, sp["a5000"], color=MUTED, lw=0.8, ls="--", label="contrôle 5000 zéros publiés, même noyau")
ax[0].plot(Tg, sp["a10"], color=C10, lw=0.9, label="N = 10")
ax[0].plot(Tg, sp["a3"], color=C3, lw=0.9, label="N = 3")
for t in TT[10]: ax[0].axvline(t, color=GRID, lw=0.8, zorder=0)
ax[0].set_xlabel("T"); ax[0].set_ylabel("amplitude lue"); ax[0].legend(fontsize=8, frameon=False, loc="upper right")
ax[0].set_title("Fréquences, lissage explicite identique (Hann sur u ∈ [log 2, log 10⁶]) : premiers, N = 3, N = 10, contrôle", fontsize=10, loc="left")
j = np.arange(1, 11)
ax[1].plot(j, [m["aP_basse"] for m in MODES], "o-", color=CP, ms=4, label="premiers, fenêtre basse [2, 10³]")
ax[1].plot(j, [m["aP_haute"] for m in MODES], "s-", color=CP, ms=4, alpha=0.6, label="premiers, fenêtre haute [10³, 10⁶]")
ax[1].plot(j, [m["a5000_basse"] for m in MODES], "o--", color=MUTED, ms=3, label="contrôle 5000, basse")
ax[1].plot(j, [m["a5000_haute"] for m in MODES], "s--", color=MUTED, ms=3, label="contrôle 5000, haute")
ax[1].axhline(1, color=INK, lw=0.6)
ax[1].set_xlabel("rang j du zéro"); ax[1].set_ylabel("amplitude lue en T_j"); ax[1].legend(fontsize=8, frameon=False, ncol=2)
ax[1].set_title("Amplitude de chaque fréquence lue sur les premiers, deux fenêtres ; mode unité = 1 (fuite spectrale : voir le contrôle)", fontsize=10, loc="left")
for N, c in ((3, C3), (10, C10)):
    dC, dS = DC[(N, "fenetre_24")]
    ax[2].plot(dC, dS, "o", ms=2.5, color=c, label=f"N = {N} : corr {WIN[N]['fenetre_24']['corr_dS_dC']:.2f}")
lim = np.max(np.abs(DC[(3, 'fenetre_24')][0])); ax[2].plot([-lim, lim], [-lim, lim], color=MUTED, lw=0.7)
ax[2].set_xlabel("variation exigée par les premiers ΔC = Δ(J0 − F), fenêtres de 24 écarts, x ≤ 10⁵")
ax[2].set_ylabel("variation produite ΔS_N"); ax[2].legend(fontsize=8, frameon=False)
ax[2].set_title("Comparaison intégrée par fenêtres, mêmes bornes (milieux d'écarts), même fond F", fontsize=10, loc="left")
fams = list(FAM)
for N, c, off in ((3, C3, -0.18), (10, C10, 0.18)):
    ax[3].bar(np.arange(len(fams)) + off, [WIN[N][f]["corr_dS_dC"] for f in fams], width=0.34, color=c, label=f"N = {N}")
ax[3].set_xticks(range(len(fams))); ax[3].set_xticklabels(fams); ax[3].set_ylabel("corrélation ΔS_N / ΔC")
ax[3].legend(fontsize=8, frameon=False)
ax[3].set_title("Corrélation exigé / produit selon la taille des fenêtres (x ≤ 10⁵)", fontsize=10, loc="left")
fig.tight_layout()
for e in ("png", "svg"): fig.savefig(HERE / ("E330_E331_espace_commun." + e), dpi=130)
plt.close(fig)

OUT["seconds"] = time.time() - t0
(HERE / "E330_E331_espace_commun.json").write_text(json.dumps(to_json(OUT), indent=1, ensure_ascii=False))
(HERE / "E330_E331_espace_commun_journal.txt").write_text("\n".join(LOG) + "\n")
log(f"durée {OUT['seconds']:.0f} s")
