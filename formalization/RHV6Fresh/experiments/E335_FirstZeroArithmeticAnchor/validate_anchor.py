"""E335 - validation SEPAREE, executee apres la reconstruction.

Seul module (avec hypothetical_rupture.py, execute ensuite) a lire les hauteurs publiees
(experiments/data/odlyzko_zeros1_first5000.txt) et les certificats E176 / E185.
Il ne modifie aucune grandeur reconstruite : il compare.
"""
import csv
import json
import os

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e335 import b_mode, sieve_primes, prime_power_atoms, J0_at, F_increment

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
DATA = os.path.join(HERE, "..", "data")
E185_T1, E185_RAD = 14.13472514173469, 5.52e-15      # experiments/e185_anchor_certification_output.md


def zsum_diff(rhos, a, b):
    """Somme des contributions -2 Re Ei(rho log x) entre a et b, par blocs."""
    out = np.zeros(len(a))
    for i in range(0, len(rhos), 500):
        r = rhos[i:i + 500][:, None]
        out += (b_mode(r, b[None, :]) - b_mode(r, a[None, :])).sum(axis=0)
    return out


def run():
    checks = []

    def check(cid, ok, detail):
        checks.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
        print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)

    Tz = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))
    e176 = list(csv.DictReader(open(os.path.join(DATA, "e176_first_three_zeros_certificate.csv"))))
    e176_T = [float(r["root_ball"].strip("[]").split("+/-")[0]) for r in e176]
    e176_rad = [float(r["root_ball"].strip("[]").split("+/-")[1]) for r in e176]
    S = json.load(open(os.path.join(RES, "reconstruction_summary.json")))
    REG = np.load(os.path.join(RES, "recovered_modes.npz"))
    modes = S["modes_1_4"]
    T1, uT = S["A"]["T1_hat"], S["A"]["uncertainty_T1_variants"]
    out = {}

    # E185 / premier zero
    dE = T1 - E185_T1
    check("V1", abs(dE) < 1e-6, f"T1 - T1(E185) = {dE:.2e}")
    check("V2", abs(dE) <= 3 * uT + E185_RAD, f"|T1 - T1(E185)| = {abs(dE):.2e} <= 3 x u_T ({uT:.1e}) + 5.52e-15")
    check("V3", abs(dE) <= E185_RAD, f"T1 dans l'intervalle certifie E185 strict (rayon 5.52e-15) : ecart {abs(dE):.2e} "
          "(attendu ECHEC : une mesure n'atteint pas le niveau du certificat)")
    check("V4", abs(T1 - Tz[0]) < 1e-6, f"T1 - premiere hauteur publiee = {T1 - Tz[0]:.2e}")
    comps = np.array(S["A"]["components_ref"])
    below = [c[0] for c in comps if 8 < c[0] < T1 - 1e-9]
    check("V5", not below and abs(comps[1][0] - Tz[1]) < 1e-6,
          f"aucune composante entre 8 et T1 ({below}) ; T2 - 2e hauteur publiee = {comps[1][0] - Tz[1]:.2e}")
    hz5 = S["B"]["horizons"]["5"]
    if hz5 is not None:
        T1h = S["B"]["table"]["5"][str(hz5)]["T1"]
        check("V6", abs(T1h - E185_T1) < 0.5, f"a l'horizon X={hz5} : T1 = {T1h:.4f} (ecart {T1h - E185_T1:.2e})")
    else:
        check("V6", False, "aucun horizon d'identifiabilite pour la source 5")
    out["B_error_vs_E185"] = {s: {X: S["B"]["table"][s][X]["T1"] - E185_T1 for X in S["B"]["table"][s]}
                              for s in ["1", "2", "3", "5"]}

    # trois arrivees et E176
    devs = [modes[j]["T"] - e176_T[j] for j in range(3)]
    inside = all(float(e176[j]["cut_low"]) < modes[j]["T"] < float(e176[j]["cut_high"]) for j in range(3))
    check("W1", all(abs(v) < 1e-6 for v in devs) and inside,
          "T_j - T_j(E176) : " + ", ".join(f"{v:.2e}" for v in devs) + f" ; dans les coupures E176 : {inside}")
    extra = [c[0] for c in comps if 8 < c[0] < 28 and min(abs(c[0] - t) for t in e176_T) > 1e-3]
    check("W2", not extra, f"composantes entre 8 et 28 hors des trois : {extra} (mesure ; certificat = comptage Lean N(28) = 3)")
    if len(modes) >= 4:
        check("W3", abs(modes[3]["T"] - Tz[3]) < 1e-6, f"T4 (arrivee suivante) - 4e hauteur publiee = {modes[3]['T'] - Tz[3]:.2e}")
    out["arrivals"] = [{"j": j + 1, "T_rec": modes[j]["T"], "T_E176": e176_T[j], "rad_E176": e176_rad[j],
                        "dev": devs[j], "beta_ia": 0.5 + modes[j]["d_ia"], "beta_iia": modes[j]["beta_iia"]}
                       for j in range(3)]

    # 30 premiers ecarts : contributions publiees, complement apres N = 1, 2, 3, 100, 5000
    P = sieve_primes(200)
    n_, lp_, _ = prime_power_atoms(200, P)
    w_ = lp_ / np.log(n_)
    pa, pb = P[:30].astype(float), P[1:31].astype(float)
    Dn = (J0_at(pb, n_, w_) - J0_at(pa, n_, w_)) - F_increment(pa, pb, 16)
    rp = 0.5 + 1j * Tz
    djp = np.array([b_mode(r, pb) - b_mode(r, pa) for r in rp[:3]])
    Rn = {N: Dn - zsum_diff(rp[:N], pa, pb) for N in (1, 2, 3, 100, 5000)}
    djr = REG["dj30"][:3]
    d_dev = float(np.max(np.abs(djr - djp)))
    check("V7", float(np.max(np.abs(djr[0, :5] - djp[0, :5]))) < 1e-6,
          f"d_1n reconstruit contre publie sur I1..I5 : max ecart {np.max(np.abs(djr[0, :5] - djp[0, :5])):.2e}")
    check("W5", d_dev < 1e-6, f"d_jn (j = 1..3, 30 ecarts) reconstruits contre publies : max ecart {d_dev:.2e}")
    check("V8", float(np.max(np.abs(Rn[5000][:5]))) < 0.05, f"|R_n| apres 5000 hauteurs publiees sur I1..I5 : "
          + ", ".join(f"{v:.4f}" for v in Rn[5000][:5]))
    check("W4", float(np.max(np.abs(Rn[5000]))) < 0.05, f"max |R_n| apres 5000 sur 30 ecarts : {np.max(np.abs(Rn[5000])):.4f}")
    rows = []
    for n in range(30):
        rows.append([n + 1, int(pa[n]), int(pb[n]), Dn[n], djp[0, n], djp[1, n], djp[2, n]]
                    + [Rn[N][n] for N in (1, 2, 3, 100, 5000)])
    with open(os.path.join(RES, "R_gaps30_published.csv"), "w") as f:
        f.write("n,p_n,p_n+1,D_n,d_1n_pub,d_2n_pub,d_3n_pub,R_N1,R_N2,R_N3,R_N100,R_N5000\n")
        for r in rows:
            f.write(",".join(f"{v:.12g}" for v in r) + "\n")
    out["rms_R_by_N_30gaps"] = {N: float(np.sqrt(np.mean(Rn[N] ** 2))) for N in Rn}
    out["R5000_I1_I5"] = Rn[5000][:5].tolist()

    # lecture conditionnelle : beta_1 par ecart si le complement (5000 publies, j >= 2) etait connu
    loc = []
    other = Dn - (Rn[5000] + djp[0])  # = somme j = 2..5000
    for n in range(30):
        b = 0.5
        for _ in range(50):
            r = b + 1j * Tz[0]
            f = b_mode(r, pb[n]) - b_mode(r, pa[n]) - (Dn[n] - other[n])
            s = -2.0 * np.real(pb[n] ** r / r - pa[n] ** r / r)
            b = b - f / s
        loc.append(b)
    out["conditional_local_beta1_30gaps"] = loc
    out["conditional_local_beta1_median_abs_dev"] = float(np.median(np.abs(np.array(loc) - 0.5)))

    # figure C : I1..I5
    S_C = S["C"]["rows"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 4.8))
    lab = [r[0] + f"\n[{r[1]},{r[2]}]" for r in S_C]
    xx = np.arange(5)
    ax[0].bar(xx - 0.27, [r[7] for r in S_C], 0.27, label="D_n exact (premiers)", color="#1f4e79")
    ax[0].bar(xx, [r[8] for r in S_C], 0.27, label="d_1n (parametres reconstruits)", color="#c0392b")
    ax[0].bar(xx + 0.27, [r[9] for r in S_C], 0.27, label="R_n1 = D_n - d_1n", color="#7f8c8d")
    ax[0].axhline(0, color="k", lw=0.5)
    ax[0].set_xticks(xx); ax[0].set_xticklabels(lab, fontsize=8); ax[0].legend(fontsize=8)
    ax[0].set_title("I1..I5 : D_n = d_1n + R_n1 (le premier mode ne reconstruit aucun ecart)")
    for N, c in zip((1, 2, 3, 100, 5000), ("#e67e22", "#f1c40f", "#27ae60", "#8e44ad", "#000000")):
        ax[1].plot(np.arange(1, 31), np.abs(Rn[N]), "o-", ms=3, color=c, label=f"|R_n| apres N={N} (publies, validation)")
    ax[1].set_yscale("log"); ax[1].set_xlabel("ecart n (p_n = 2, 3, 5, ...)"); ax[1].legend(fontsize=7)
    ax[1].set_title("complement spectral conserve a chaque etape")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "fig_C_windows_I1_I5.png"), dpi=130)
    plt.close(fig)

    with open(os.path.join(RES, "validation_summary.json"), "w") as f:
        json.dump(out, f, indent=1, default=float)
    with open(os.path.join(RES, "checks_validation.json"), "w") as f:
        json.dump(checks, f, indent=1)
    return out, checks


if __name__ == "__main__":
    run()
