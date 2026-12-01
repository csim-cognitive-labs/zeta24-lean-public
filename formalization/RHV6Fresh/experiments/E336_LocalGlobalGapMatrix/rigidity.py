"""E336 - P4 : rigidite depuis les transitions.

(1) Ajustements locaux independants sur des fenetres successives contre un ajustement conjoint ou chaque
    mode garde les memes (T, d, m, psi) intrinseques (mode Re(m e^{i psi} e^{(d + iT)u}), u absolu) sur tout
    l'horizon ; prediction de la fenetre k+1 avec les parametres de k, sans reajustement.
(2) Contraintes de transition : un mode a parametres fixes verifie l'additivite des fenetres par construction
    (telescopage) ; rang des contraintes de transition au-dela du telescopage ; jacobienne des sommes par ecart.
(3) Prediction des corrections par ecart D_n (canal J) avec les modes fixes.
La rigidite universelle n'est jamais posee comme hypothese : on mesure seulement.
"""
import numpy as np
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e336 import (log, check, save_checks, save_csv, save_json, reference_modes, e334_modes, sub, atoms,
                         GaussWindow, local_transform, mode_model, find_peaks, fit_modes, b_matrix, Ei_c, C_field,
                         FIG)

WINX = [(1e1, 1e4), (1e2, 1e5), (1e3, 1e6), (1e4, 1e7)]
THR, TAU_LO, TAU_HI = 0.5, 1.0, 60.0
REF = reference_modes(5000)
REFT = REF["T"]
M34 = e334_modes()
SUM = {}

# ---------------------------------------------------------------------------
# (1) fenetres successives
# ---------------------------------------------------------------------------
Ws, Ns, taus_l = [], [], []
for xa, xb in WINX:
    W = GaussWindow.on_interval(np.log(xa), np.log(xb), 5.0)
    fwhm = 2.3548 / W.s
    tt = np.arange(TAU_LO, TAU_HI + 2 * fwhm, (1 / W.s) / 20)
    Ws.append(W)
    taus_l.append(tt)
    Ns.append(local_transform(W, tt))
FWHM = 2.3548 / Ws[0].s
pk = find_peaks(taus_l[0], Ns[0], THR)
K = len(pk)
log(f"P4 : {K} modes detectes dans la fenetre 1 (seuil {THR}) : {np.round(pk, 2)} ; FWHM {FWHM:.2f}")

x_ind = []
for k in range(len(WINX)):
    x0 = x_ind[-1] if x_ind else None
    x_ind.append(fit_modes(Ws[k], taus_l[k], Ns[k], pk, x0=x0, Tbox=FWHM))


def rel(k, x):
    return np.linalg.norm(Ns[k] - mode_model(Ws[k], taus_l[k], x)) / np.linalg.norm(Ns[k])


lo = np.tile([-np.inf, -0.5, -5.0, -np.inf], K)
hi = np.tile([np.inf, 0.5, 5.0, np.inf], K)
lo[0::4], hi[0::4] = pk - FWHM, pk + FWHM


def res_joint(x):
    out = []
    for k in range(len(WINX)):
        r = (Ns[k] - mode_model(Ws[k], taus_l[k], x)) / np.linalg.norm(Ns[k])
        out += [r.real, r.imag]
    return np.concatenate(out)


x0 = np.clip(np.mean(np.array(x_ind), axis=0), lo + 1e-9, hi - 1e-9)
x_joint = least_squares(res_joint, x0, bounds=(lo, hi), x_scale="jac", max_nfev=600).x

rows = []
r_ind = [rel(k, x_ind[k]) for k in range(len(WINX))]
r_joint = [rel(k, x_joint) for k in range(len(WINX))]
r_pred = [np.nan] + [rel(k + 1, x_ind[k]) for k in range(len(WINX) - 1)]
for k in range(len(WINX)):
    rows.append((f"{WINX[k][0]:g}-{WINX[k][1]:g}", r_ind[k], r_joint[k], r_pred[k]))
save_csv("P4_window_residuals.csv", ["fenetre_x", "residu_independant", "residu_conjoint",
                                     "residu_prediction_depuis_k_moins_1"], rows)
for r in rows:
    log(f"  {r[0]} : independant {r[1]:.3f}, conjoint {r[2]:.3f}, prediction {r[3]:.3f}")
check("P4c", all(r_joint[k] <= 2 * r_ind[k] for k in range(len(WINX))),
      "conjoint <= 2 x independant : " + ", ".join(f"{a:.3f}/{b:.3f}" for a, b in zip(r_joint, r_ind)))
check("P4d", all(r_pred[k] <= 2 * r_ind[k] for k in range(1, len(WINX))),
      "prediction k -> k+1 <= 2 x independant(k+1) : " + ", ".join(f"{r_pred[k]:.3f}/{r_ind[k]:.3f}" for k in range(1, len(WINX))))

# dispersion des parametres par mode ; classes a priori (reference declaree) dans la fenetre 1
prow = []
disp_ident = []
for j in range(K):
    P = np.array([x[4 * j:4 * j + 4] for x in x_ind])
    Tn = REFT[np.argmin(np.abs(REFT - pk[j]))]
    sep = np.min(np.abs(REFT[np.abs(REFT - Tn) > 1e-9] - Tn))
    cls = "identifiable" if sep >= FWHM else "fusionnee"
    if cls == "identifiable":
        disp_ident.append(np.ptp(P[:, 0]))
    prow.append((j + 1, pk[j], Tn, cls, np.ptp(P[:, 0]), np.ptp(P[:, 1]), np.ptp(P[:, 2]),
                 np.ptp(np.unwrap(P[:, 3])), x_joint[4 * j], x_joint[4 * j + 1], x_joint[4 * j + 2], x_joint[4 * j + 3])
                + tuple(P[:, 0]) + tuple(P[:, 1]))
save_csv("P4_parameter_dispersion.csv", ["mode", "tau_detecte_f1", "T_reference_proche", "classe_a_priori",
                                         "etendue_T", "etendue_d", "etendue_logm", "etendue_psi", "T_conjoint",
                                         "d_conjoint", "logm_conjoint", "psi_conjoint"]
         + [f"T_f{k + 1}" for k in range(len(WINX))] + [f"d_f{k + 1}" for k in range(len(WINX))], prow)
band_rows = []
for j in range(K):
    for k in range(len(WINX)):
        bd = np.abs(taus_l[k] - x_joint[4 * j]) < FWHM / 2
        nb = np.linalg.norm(Ns[k][bd])
        if nb == 0:
            continue
        ri = np.linalg.norm((Ns[k] - mode_model(Ws[k], taus_l[k], x_ind[k]))[bd]) / nb
        rj = np.linalg.norm((Ns[k] - mode_model(Ws[k], taus_l[k], x_joint))[bd]) / nb
        rp = (np.linalg.norm((Ns[k] - mode_model(Ws[k], taus_l[k], x_ind[k - 1]))[bd]) / nb) if k > 0 else np.nan
        band_rows.append((j + 1, pk[j], prow[j][3], k + 1, ri, rj, rp))
save_csv("P4_band_residuals_aposteriori.csv", ["mode", "tau_detecte_f1", "classe_a_priori", "fenetre", "residu_bande_indep",
                                               "residu_bande_conjoint", "residu_bande_prediction"], band_rows)
br = np.array([(r_[4], r_[5], r_[6]) for r_ in band_rows if r_[2] == "identifiable" and r_[3] > 1])
bf = np.array([(r_[4], r_[5], r_[6]) for r_ in band_rows if r_[2] != "identifiable" and r_[3] > 1])
SUM["band_aposteriori"] = {"identifiable_median_indep_joint_pred": np.median(br, axis=0).tolist(),
                           "fused_median_indep_joint_pred": np.median(bf, axis=0).tolist()}
check("P4f", np.median(br[:, 2]) <= 2 * max(np.median(br[:, 0]), 1e-3),
      f"bande |tau - T| < FWHM/2 des modes identifiables : mediane indep {np.median(br[:, 0]):.2e}, conjoint "
      f"{np.median(br[:, 1]):.2e}, prediction {np.median(br[:, 2]):.2e} ; fusionnes : indep {np.median(bf[:, 0]):.2e}, "
      f"conjoint {np.median(bf[:, 1]):.2e}, prediction {np.median(bf[:, 2]):.2e}", apost=True)
check("P4e", len(disp_ident) > 0 and max(disp_ident) <= FWHM / 10,
      f"etendue de T entre fenetres, modes identifiables ({len(disp_ident)}) : max "
      f"{max(disp_ident) if disp_ident else np.nan:.3e} (FWHM/10 = {FWHM / 10:.3f})")
SUM["windows"] = [f"{a:g}-{b:g}" for a, b in WINX]
SUM["K"] = K
SUM["residuals"] = {"independant": r_ind, "conjoint": r_joint, "prediction": r_pred}
SUM["dispersion_T_identifiable"] = disp_ident

# ---------------------------------------------------------------------------
# (2) contraintes de transition
# ---------------------------------------------------------------------------
log("P4 : contraintes de transition")
pr = atoms(1e7)[0].astype(float)
Pg = pr[(pr >= 1e3) & (pr <= 1e5)]
M = 50
Pm = Pg[:M + 1]
x_modes = {"label": "conjoint", "T": x_joint[0::4], "beta": 0.5 + x_joint[1::4], "m": np.exp(x_joint[2::4]),
           "psi": x_joint[3::4]}
B = np.vstack([b_matrix(x_modes, Pm), b_matrix(sub(REF, 100), Pm), b_matrix(M34, Pm)])
d_el = np.diff(B, axis=1)
err_add = 0.0
rows_union = []
for L in [2, 3, 5, 10]:
    for a in range(M - L + 1):
        union = B[:, a + L] - B[:, a]
        err_add = max(err_add, float(np.max(np.abs(d_el[:, a:a + L].sum(1) - union))))
        rows_union.append([1.0 if a <= i < a + L else 0.0 for i in range(M)])
E = np.eye(M)
U = np.array(rows_union)
rk_E = np.linalg.matrix_rank(E)
rk_EU = np.linalg.matrix_rank(np.vstack([E, U]))
check("P4a", err_add <= 1e-12, f"additivite des fenetres pour des modes a parametres fixes ({B.shape[0]} colonnes, "
      f"unions de 2,3,5,10 ecarts) : ecart max {err_add:.1e} (telescopage)")
check("P4b", rk_EU - rk_E == 0, f"rang(elementaires) = {rk_E}, rang(elementaires + {len(U)} unions) = {rk_EU} : "
      f"surcroit {rk_EU - rk_E}")

# jacobienne des sommes par ecart (gaps p in [1e3, 1e5]) par rapport a (T, beta, log m, psi) des K modes conjoints
Pj = Pg
L_ = np.log(Pj)
J = []
for j in range(K):
    rho = x_modes["beta"][j] + 1j * x_modes["T"][j]
    c = x_modes["m"][j] * np.exp(1j * x_modes["psi"][j])
    Ei = Ei_c(rho * L_)
    dEi = np.exp(rho * L_) / rho          # d/drho Ei(rho L) = e^{rho L}/rho
    cols = [-2 * (1j * c * dEi).real,      # d/dT
            -2 * (c * dEi).real,           # d/dbeta
            -2 * (c * Ei).real,            # d/dlog m
            -2 * (1j * c * Ei).real]       # d/dpsi
    J += [np.diff(cc) for cc in cols]
J = np.array(J).T                          # (n_ecarts, 4K)
sv = np.linalg.svd(J / np.linalg.norm(J, axis=0), compute_uv=False)
rk = int(np.sum(sv > sv[0] * 1e-10))
Ju = np.cumsum(J, axis=0)[1:] - 0        # sommes partielles = unions [p_0, p_k] : combinaisons des lignes
rkU = np.linalg.matrix_rank(np.vstack([J, Ju[::50]]) / np.linalg.norm(J, axis=0), tol=sv[0] * 1e-10)
save_csv("P4_jacobian_singular_values.csv", ["k", "valeur_singuliere_normalisee"], list(enumerate(sv)))
SUM["jacobian"] = {"n_gaps": J.shape[0], "n_params": J.shape[1], "rank": rk, "rank_with_unions": int(rkU),
                   "cond": float(sv[0] / sv[-1])}
log(f"  jacobienne {J.shape} : rang {rk}/{J.shape[1]}, avec unions {rkU}, conditionnement {sv[0] / sv[-1]:.2e}")

# ---------------------------------------------------------------------------
# (3) prediction des D_n (canal J) par modes fixes
# ---------------------------------------------------------------------------
log("P4 : prediction des D_n par modes fixes")
dn_rows = []
for a, b in [(1e3, 1e4), (1e4, 1e5)]:
    Pz = pr[(pr >= a) & (pr <= b)]
    D = np.diff(C_field(Pz))
    rmsD = np.sqrt(np.mean(D ** 2))
    sets = [(f"independant_f{k + 1}", {"label": "f", "T": x[0::4], "beta": 0.5 + x[1::4], "m": np.exp(x[2::4]),
                                       "psi": x[3::4]}) for k, x in enumerate(x_ind)]
    sets += [("conjoint", x_modes), ("E334_106", M34)]
    for lab, mo in sets:
        S = np.diff(b_matrix(mo, Pz), axis=1).sum(0)
        dn_rows.append((f"{a:g}-{b:g}", lab, len(mo["T"]), rmsD, np.sqrt(np.mean((D - S) ** 2)) / rmsD,
                        np.corrcoef(D, S)[0, 1]))
    Bref = b_matrix(REF, Pz)
    Sc = np.cumsum(np.diff(Bref, axis=1), axis=0)
    for N in [10, 100, 1000, 5000]:
        dn_rows.append((f"{a:g}-{b:g}", "reference", N, rmsD, np.sqrt(np.mean((D - Sc[N - 1]) ** 2)) / rmsD,
                        np.corrcoef(D, Sc[N - 1])[0, 1]))
save_csv("P4_Dn_prediction.csv", ["plage_p", "jeu", "n_modes", "rms_D", "rms_R_sur_rms_D", "corr_D_S"], dn_rows)
for r in dn_rows:
    log(f"  {r[0]} {r[1]:>15} ({r[2]:>4} modes) : rms R/rms D = {r[4]:.3f}, corr = {r[5]:.3f}")
SUM["Dn_prediction"] = [dict(zip(["plage", "jeu", "n", "rmsD", "ratio", "corr"], r)) for r in dn_rows]

# figure
fig, axs = plt.subplots(2, 2, figsize=(13, 9))
for k in range(len(WINX)):
    axs[0, 0].plot(taus_l[k], np.abs(Ns[k]) + 1.2 * k, "k", lw=0.8)
    axs[0, 0].plot(taus_l[k], np.abs(mode_model(Ws[k], taus_l[k], x_joint)) + 1.2 * k, "r--", lw=0.8)
    if k > 0:
        axs[0, 0].plot(taus_l[k], np.abs(mode_model(Ws[k], taus_l[k], x_ind[k - 1])) + 1.2 * k, "b:", lw=0.8)
axs[0, 0].set_title("|N_k| (noir), conjoint (rouge), prediction depuis k-1 (bleu) ; decalage 1.2 par fenetre", fontsize=8)
axs[0, 0].set_xlabel("tau")
for j in range(K):
    Tk = [x[4 * j] for x in x_ind]
    axs[0, 1].plot(range(1, len(WINX) + 1), np.array(Tk) - x_joint[4 * j], "o-", ms=3,
                   label=f"{pk[j]:.1f} ({prow[j][3][:5]})")
axs[0, 1].axhline(FWHM / 10, color="0.6", ls=":")
axs[0, 1].axhline(-FWHM / 10, color="0.6", ls=":")
axs[0, 1].set_title("T independant - T conjoint par fenetre (pointilles : FWHM/10)", fontsize=8)
axs[0, 1].legend(fontsize=6, ncol=2)
xk = np.arange(len(WINX))
axs[1, 0].bar(xk - 0.25, r_ind, 0.25, label="independant")
axs[1, 0].bar(xk, r_joint, 0.25, label="conjoint")
axs[1, 0].bar(xk + 0.25, np.nan_to_num(r_pred), 0.25, label="prediction k-1 -> k")
axs[1, 0].set_xticks(xk, SUM["windows"], fontsize=7)
axs[1, 0].set_ylabel("residu relatif")
axs[1, 0].legend(fontsize=7)
axs[1, 1].semilogy(sv, "o-", ms=3)
axs[1, 1].set_title(f"valeurs singulieres de la jacobienne par ecart ({J.shape[0]} ecarts, {J.shape[1]} parametres)",
                    fontsize=8)
fig.tight_layout()
fig.savefig(f"{FIG}/fig_P4_rigidite.png", dpi=130)
plt.close(fig)

save_json("P4_summary.json", SUM)
save_checks("checks_rigidity.json")
log("P4 termine")
