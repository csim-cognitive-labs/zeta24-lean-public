"""E336 - P3 : identifiabilite a priori puis reconstruction locale depuis les atomes exacts.

Transformee locale (atomes exacts, aucun echantillonnage par ecart) :
  N(tau) = -[ sum_{n in fenetre} Lambda(n) n^{-1/2} phi(log n) e^{-i tau log n} - int b phi e^{-i tau u} du ] / int phi
Modele d'un mode Re(c e^{(d + iT)u}) : c Gt(d + i(T - tau))/norm + conj(c) Gt(d - i(T + tau))/norm (deux images).

La classification a priori utilise les hauteurs publiees (REFERENCE), declarees comme telles,
et une classification sans reference par plages de tau (espacement moyen 2 pi / log(tau / 2 pi)).
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e336 import (log, check, save_checks, save_csv, save_json, reference_modes, atoms, GaussWindow,
                         local_transform, mode_model, find_peaks, fit_modes, FIG)

TAU_LO, TAU_HI, THR = 1.0, 60.0, 0.5
WINDOWS = [(2, 13), (2, 1e2), (10, 1e3), (1e2, 1e4), (1e3, 1e5), (1e4, 1e6), (1e5, 1e7), (2, 1e7)]
REFT = reference_modes(5000)["T"]
REFT_LOC = REFT[REFT <= 200]
_, nA, lpA, _ = atoms(1e7)
uA = np.log(nA)
pr = atoms(1e7)[0].astype(float)


def window_params(xa, xb):
    U0, U1 = np.log(xa), np.log(xb)
    L = U1 - U0
    W = GaussWindow.on_interval(U0, U1, 5.0)
    s_tau = 1.0 / W.s
    fwhm = 2.3548 * s_tau
    ev = uA[(uA >= U0) & (uA <= U1)]
    du = np.diff(ev)
    prw = np.log(pr[(pr >= xa) & (pr <= xb)])
    dgap = np.diff(prw)
    return W, dict(x_a=xa, x_b=xb, U0=U0, U1=U1, L=L, rayleigh=2 * np.pi / L, sigma_tau=s_tau, fwhm=fwhm,
                   n_events=len(ev), density_per_u=len(ev) / L, density_center=np.exp((U0 + U1) / 2) / ((U0 + U1) / 2),
                   du_min=float(du.min()) if len(du) else np.nan, du_med=float(np.median(du)) if len(du) else np.nan,
                   du_max_gap=float(dgap.max()) if len(dgap) else np.nan,
                   alias_med=np.pi / np.median(dgap) if len(dgap) else np.nan,
                   alias_worst=np.pi / dgap.max() if len(dgap) else np.nan,
                   tau_crit_mean_spacing=2 * np.pi * np.exp(2 * np.pi / fwhm))


def classify(W, prm, Tlist):
    """Classes a priori (REFERENCE declaree) : hors resolution / fusionnee / identifiable, + SNR attendu."""
    fwhm = prm["fwhm"]
    out = []
    for T in Tlist:
        others = REFT_LOC[np.abs(REFT_LOC - T) > 1e-9]
        sep = np.min(np.abs(others - T))
        if T < fwhm:
            c = "hors resolution"
        elif sep < fwhm:
            c = "fusionnee"
        else:
            c = "identifiable"
        x = np.concatenate([[t, 0, 0, 0] for t in others])
        bg = abs(mode_model(W, np.array([T]), x)[0])
        out.append((T, sep, c, 1.0 / max(bg, 1e-16)))
    return out


SUM = {"windows": []}
win_rows, cls_rows, rec_rows, apost_rows = [], [], [], []
pool = {"ident": [0, 0], "fused": [0, 0], "hors": [0, 0], "spur": [0, 0]}
fig, axs = plt.subplots(len(WINDOWS), 1, figsize=(11, 2.0 * len(WINDOWS)), sharex=True)
for iw, (xa, xb) in enumerate(WINDOWS):
    W, prm = window_params(xa, xb)
    taus = np.arange(TAU_LO, TAU_HI + 2 * prm["fwhm"], prm["sigma_tau"] / 20)
    N = local_transform(W, taus)
    inr = taus <= TAU_HI
    Tin = REFT[(REFT >= TAU_LO) & (REFT <= TAU_HI)]
    cl = classify(W, prm, Tin)
    for T, sep, c, snr in cl:
        cls_rows.append((f"{xa:g}-{xb:g}", T, sep, prm["fwhm"], c, snr))
    # reconstruction locale : nombre de modes = nombre de pics detectes (seuil predeclare), aucun ajout
    pk = find_peaks(taus, N, THR)
    x = fit_modes(W, taus, N, pk, Tbox=prm["fwhm"])
    That = x[0::4] if len(x) else np.array([])
    dhat = x[1::4] if len(x) else np.array([])
    resid = np.linalg.norm((N - mode_model(W, taus, x))[inr]) / np.linalg.norm(N[inr])
    keep = That <= TAU_HI + prm["fwhm"] / 2
    That, dhat = That[keep], dhat[keep]
    tol = prm["fwhm"] / 10
    nb = int(np.sum(np.abs(dhat) > 0.45))
    n_id = n_id_ok = 0
    for T, sep, c, snr in cl:
        dist = np.min(np.abs(That - T)) if len(That) else np.inf
        hit = dist < tol
        if c == "identifiable":
            pool["ident"][0] += 1
            pool["ident"][1] += hit
        if c == "hors resolution":
            pool["hors"][0] += 1
            pool["hors"][1] += hit
        rec_rows.append((f"{xa:g}-{xb:g}", T, c, dist, hit))
    # groupes fusionnes : composantes connexes (separation < FWHM) parmi les classes fusionnees
    fused = sorted([T for T, s, c, _ in cl if c == "fusionnee"])
    groups, cur = [], []
    for T in fused:
        if cur and T - cur[-1] >= prm["fwhm"]:
            groups.append(cur)
            cur = []
        cur.append(T)
    if cur:
        groups.append(cur)
    for gp in groups:
        allg = [t for t in REFT_LOC if min(gp) - prm["fwhm"] < t < max(gp) + prm["fwhm"]]
        npk = int(np.sum((That > min(allg) - prm["fwhm"] / 2) & (That < max(allg) + prm["fwhm"] / 2)))
        pool["fused"][0] += 1
        pool["fused"][1] += npk <= len(allg) - 1
    for gp in groups:
        allg = sorted(t for t in REFT_LOC if min(gp) - prm["fwhm"] < t < max(gp) + prm["fwhm"])
        npk = int(np.sum((That > min(allg) - prm["fwhm"] / 2) & (That < max(allg) + prm["fwhm"] / 2)))
        n2s = 1 + int(np.sum(np.diff(allg) > 2 * prm["sigma_tau"]))
        apost_rows.append((f"{xa:g}-{xb:g}", " ".join(f"{t:.3f}" for t in allg), len(allg), npk, n2s,
                           min(np.diff(allg)) if len(allg) > 1 else np.nan, 2 * prm["sigma_tau"], prm["fwhm"]))
    spur = [t for t in That if np.min(np.abs(REFT_LOC - t)) > prm["fwhm"] / 2]
    pool["spur"][0] += len(That)
    pool["spur"][1] += len(spur)
    counts = {c: sum(1 for r in cl if r[2] == c) for c in ["identifiable", "fusionnee", "hors resolution"]}
    win_rows.append((f"{xa:g}-{xb:g}", prm["U0"], prm["U1"], prm["L"], prm["rayleigh"], prm["sigma_tau"], prm["fwhm"],
                     prm["n_events"], prm["density_per_u"], prm["du_min"], prm["du_med"], prm["du_max_gap"],
                     prm["alias_med"], prm["alias_worst"], prm["tau_crit_mean_spacing"], counts["identifiable"],
                     counts["fusionnee"], counts["hors resolution"], len(That), len(spur), resid))
    SUM["windows"].append({**prm, "classes": counts, "peaks": That.tolist(), "d_hat": dhat.tolist(),
                           "spurious": spur, "resid_rel": resid, "n_dhat_at_bound": nb, "n_fused_groups": len(groups)})
    log(f"[{xa:g},{xb:g}] L={prm['L']:.2f} FWHM={prm['fwhm']:.2f} : classes {counts} ; {len(That)} pics ; "
        f"residu relatif {resid:.2e} ; |d_hat| a la borne 0.5 : {nb}/{len(That)}")
    ax = axs[iw]
    ax.plot(taus, np.abs(N), "k", lw=0.8, label="|N(tau)| (premiers)")
    ax.plot(taus, np.abs(mode_model(W, taus, x)), "r--", lw=0.8, label=f"{len(That)} modes ajustes")
    colors = {"identifiable": "#2a2", "fusionnee": "#e80", "hors resolution": "#c33"}
    for T, s, c, _ in cl:
        ax.axvline(T, color=colors[c], lw=0.8, alpha=0.7)
    ax.set_ylabel(f"[{xa:g},{xb:g}]\nFWHM {prm['fwhm']:.1f}", fontsize=7)
    ax.set_xlim(TAU_LO, TAU_HI)
axs[0].legend(fontsize=6, loc="upper right")
axs[0].set_title("Identifiabilite : verts identifiable, orange fusionnee, rouge hors resolution (classes a priori, reference)",
                 fontsize=8)
axs[-1].set_xlabel("tau")
fig.tight_layout()
fig.savefig(f"{FIG}/fig_P3_identifiabilite.png", dpi=130)
plt.close(fig)

save_csv("P3_windows.csv", ["fenetre_x", "U0", "U1", "L", "rayleigh_2pi_L", "sigma_tau", "FWHM_tau", "n_evenements",
                            "densite_par_u", "du_min_evenements", "du_med_evenements", "du_max_ecart_premier",
                            "pi_sur_du_med_ecarts", "pi_sur_du_max_ecarts", "tau_crit_espacement_moyen",
                            "n_identifiable", "n_fusionnee", "n_hors_resolution", "n_pics", "n_parasites",
                            "residu_relatif"], win_rows)
save_csv("P3_classification.csv", ["fenetre_x", "T_reference", "separation_voisin", "FWHM", "classe", "SNR_attendu"],
         cls_rows)
save_csv("P3_reconstruction_vs_classes.csv", ["fenetre_x", "T_reference", "classe", "distance_pic_le_plus_proche",
                                              "retrouve_a_FWHM_sur_10"], rec_rows)

save_csv("P3_fused_groups_aposteriori.csv", ["fenetre_x", "membres_reference", "n_membres", "n_pics_detectes",
                                              "n_attendu_separation_2sigma", "separation_min", "2sigma_tau", "FWHM"], apost_rows)
ap = np.array([(r[3], r[4]) for r in apost_rows])
SUM["aposteriori_2sigma_peaks_equal_expected"] = float(np.mean(ap[:, 0] == ap[:, 1])) if len(ap) else None
fi = pool["ident"][1] / max(pool["ident"][0], 1)
ff = pool["fused"][1] / max(pool["fused"][0], 1)
fh = pool["hors"][1] / max(pool["hors"][0], 1)
fs = pool["spur"][1] / max(pool["spur"][0], 1)
check("P3a", fi >= 0.9, f"identifiables retrouvees a FWHM/10 : {pool['ident'][1]}/{pool['ident'][0]} ({fi:.0%})")
check("P3b", ff >= 0.8, f"groupes fusionnes avec moins de pics que de membres : {pool['fused'][1]}/{pool['fused'][0]} ({ff:.0%})")
check("P3c", fh <= 0.1, f"hors resolution attribuees a tort : {pool['hors'][1]}/{pool['hors'][0]} ({fh:.0%})"
      + (" ; critere VIDE : aucune frequence tau <= 60 n'est sous la FWHM dans ces fenetres" if pool['hors'][0] == 0 else ""))
check("P3d", fs <= 0.1, f"pics parasites : {pool['spur'][1]}/{pool['spur'][0]} ({fs:.0%})")
SUM["pool"] = pool

# ---------------------------------------------------------------------------
# Repliement des donnees par ecart (methode C d'E334) : borne pi/Delta u par plage de p
# ---------------------------------------------------------------------------
al_rows = []
for a, b in [(11, 100), (100, 1e3), (1e3, 1e4), (1e4, 1e5), (1e5, 1e6)]:
    pp = np.log(pr[(pr >= a) & (pr <= b)])
    dg = np.diff(pp)
    al_rows.append((a, b, len(dg), np.pi / np.median(dg), np.pi / np.percentile(dg, 90), np.pi / dg.max(),
                    float(np.mean(np.pi / dg < 120)), float(np.mean(np.pi / dg < 60))))
save_csv("P3_aliasing_gap_data.csv", ["p_a", "p_b", "n_ecarts", "pi_sur_du_median", "pi_sur_du_p90", "pi_sur_du_max",
                                      "fraction_ecarts_repliant_tau_120", "fraction_ecarts_repliant_tau_60"], al_rows)

# ---------------------------------------------------------------------------
# Classification a priori des sous-fenetres de Hann d'E334 (methode C v2)
# ---------------------------------------------------------------------------
L = (np.log(1e6) - np.log(1e3)) / 3
uu = np.linspace(0, L, 4001)
hann = np.sin(np.pi * uu / L) ** 2
tt = np.linspace(0, 6 * np.pi / L, 3001)
Hf = np.abs(np.trapezoid(hann[None, :] * np.exp(-1j * tt[:, None] * uu[None, :]), uu, axis=1))
fwhm_h = 2 * tt[np.argmax(Hf < Hf[0] / 2)]
e334C = np.loadtxt("../E334_InversePrimeSpectralReconstruction/results/C_v2_modes.csv", delimiter=",", skiprows=1)
hrows = []
for row in e334C:
    tau = row[1]
    k = np.argmin(np.abs(REFT - tau))
    T = REFT[k]
    sep = np.min(np.abs(np.delete(REFT, k) - T))
    hrows.append((int(row[0]), tau, T, sep, fwhm_h, "fusionnee" if sep < fwhm_h else "identifiable"))
save_csv("P3_E334_C_subwindow_classification.csv", ["mode_E334_C", "tau_E334", "T_reference_proche",
                                                    "separation_voisin", "FWHM_Hann_sous_fenetre", "classe_a_priori"], hrows)
SUM["E334_C_subwindow_hann_fwhm"] = fwhm_h
SUM["E334_C_subwindow_fused"] = int(sum(1 for r in hrows if r[5] == "fusionnee"))
log(f"sous-fenetres de Hann d'E334 (L={L:.2f}) : FWHM {fwhm_h:.2f}, {SUM['E334_C_subwindow_fused']}/10 modes fusionnes a priori")

save_json("P3_summary.json", SUM)
save_checks("checks_local.json")
log("P3 termine")
