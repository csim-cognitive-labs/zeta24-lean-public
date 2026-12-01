"""E334 - validation SEPAREE, executee apres la reconstruction.

Seul module autorise a lire les hauteurs publiees (Odlyzko, 5000 premieres).
Il ne modifie aucune grandeur reconstruite : il compare.
"""
import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common import GaussWindow

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
ODL = os.path.join(HERE, "..", "data", "odlyzko_zeros1_first5000.txt")


def run():
    checks = []

    def check(cid, ok, detail):
        checks.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
        print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)

    Tz = np.loadtxt(ODL)
    R = np.load(os.path.join(RES, "recovered.npz"))
    tau, d, m = R["tau"], R["d"], R["m"]
    out = {"n_reference": int(len(Tz))}

    # V0 : signe et normalisation -- N(tau) predit par la formule explicite (beta = 1/2, m = 1)
    c, s, k = R["window"]
    W = GaussWindow(c, s, k)
    taus, N = R["taus_A"], R["N_A"]
    sub = slice(None, None, 5)
    tt = taus[sub]
    pred = np.zeros(len(tt), dtype=complex)
    for T in Tz[Tz < 270]:
        pred += W.Gt(1j * (T - tt)) / W.norm()
    err = np.max(np.abs(pred - N[sub]))
    out["V0_max_abs_N_minus_prediction"] = float(err)
    check("V0", err < 1e-3, f"signe/normalisation : max|N_reconstruit - N_predit(hauteurs publiees, beta=1/2)| = {err:.2e}")

    # V1 : frequences
    rows = []
    found = {}
    for n_ in [3, 10, 100]:
        ref = Tz[:n_]
        dev = []
        for T in ref:
            j = np.argmin(np.abs(tau - T))
            dev.append(tau[j] - T if abs(tau[j] - T) < 0.5 else np.nan)
        dev = np.array(dev)
        found[n_] = {"recovered": int(np.sum(~np.isnan(dev))),
                     "max_abs_err": float(np.nanmax(np.abs(dev))) if np.any(~np.isnan(dev)) else None,
                     "median_abs_err": float(np.nanmedian(np.abs(dev))) if np.any(~np.isnan(dev)) else None,
                     "missing_heights": [float(T) for T, v in zip(ref, dev) if np.isnan(v)]}
    out["frequencies"] = found
    for j, t in enumerate(tau):
        i = np.argmin(np.abs(Tz - t))
        rows.append((j + 1, t, Tz[i], t - Tz[i], 0.5 + d[j], m[j]))
    with open(os.path.join(RES, "V_frequency_errors.csv"), "w") as f:
        f.write("j,tau_hat,nearest_published,error,beta_hat,m_hat\n")
        for r in rows:
            f.write(",".join(f"{v:.12g}" for v in r) + "\n")
    spurious = [float(r[1]) for r in rows if abs(r[3]) > 0.5]
    out["spurious_components"] = spurious
    # zeros publies dans la plage sans composante
    rng = Tz[(Tz > 8) & (Tz < tau.max())]
    miss = [float(T) for T in rng if np.min(np.abs(tau - T)) > 0.5]
    out["missing_in_range"] = miss
    out["n_published_in_range"] = int(len(rng))
    out["n_components"] = int(len(tau))
    check("V1", found[3]["recovered"] == 3 and found[10]["recovered"] == 10,
          f"3 premieres : {found[3]['recovered']}/3 (err max {found[3]['max_abs_err']:.1e}) ; "
          f"10 : {found[10]['recovered']}/10 (err max {found[10]['max_abs_err']:.1e}) ; "
          f"100 : {found[100]['recovered']}/100 (err mediane {found[100]['median_abs_err']:.1e})")
    check("V2", len(spurious) == 0, f"composantes parasites (|ecart|>0.5) : {len(spurious)} ; "
          f"hauteurs publiees manquees dans la plage : {len(miss)}/{len(rng)}")

    # V3 : beta
    good = np.array([abs(r[3]) < 0.01 for r in rows])
    bd = np.abs(d[good])
    out["beta"] = {"median_abs_beta_minus_half": float(np.median(bd)),
                   "max_abs_first10": float(np.max(np.abs(d[:10]))),
                   "max_abs_all_wellmatched": float(np.max(bd))}
    check("V3", np.max(np.abs(d[:10])) < 1e-3,
          f"beta_hat - 1/2 : 10 premieres max {np.max(np.abs(d[:10])):.1e}, mediane (bien appariees) {np.median(bd):.1e}")

    # V4 : autres methodes contre hauteurs publiees
    def mt(c_, ref, tol=0.5):
        dv = [np.min(np.abs(c_ - T)) for T in ref] if len(c_) else []
        return int(np.sum(np.array(dv) < tol)), (float(np.median(dv)) if len(dv) else None)
    out["other_methods"] = {
        "C_modes_matched_first10": mt(R["tauC"], Tz[:10], 0.05),
        "C_gamma_median_abs_minus_half": float(np.median(np.abs(R["gamC"] - 0.5))),
        "B_sigma06_peaks_matched_T_lt_118": mt(R["B_peaks_06"], Tz[Tz < 118], 0.4),
        "n_published_T_lt_118": int(np.sum(Tz < 118)),
        "X1e6_first10": mt(R["Jtaus_1e6"], Tz[:10], 0.01),
        "X1e7_first10": mt(R["Jtaus_1e7"], Tz[:10], 0.01),
        "D_beta_inversion_first10": [float(b) for b in R["beta_inv"][:10]],
        "hann_first30_median_err": float(np.median([np.min(np.abs(R["tau_hann"] - T)) for T in Tz[:30]])),
    }
    # V5 : relation T_req <-> nombre de frequences (comptage publie, validation seulement)
    res = json.load(open(os.path.join(RES, "reconstruction_summary.json")))["resolution"]["rows"]
    out["Treq_vs_published_count"] = [
        {"decade": r[0], "Treq_median": r[3], "n_published_below_Treq_median":
            int(np.sum(Tz <= r[3])) if r[3] <= Tz[-1] else f">{len(Tz)} (T_req au-dela de la liste)"}
        for r in res]

    fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
    ok = np.array([abs(r[3]) < 0.5 for r in rows])
    ax[0].semilogy([r[1] for r, o in zip(rows, ok) if o], [abs(r[3]) + 1e-16 for r, o in zip(rows, ok) if o], ".")
    ax[0].set_xlabel("tau_hat"); ax[0].set_ylabel("|tau_hat - hauteur publiee|")
    ax[0].set_title("E334 validation : frequences (X=1e8)")
    ax[1].semilogy([r[1] for r, o in zip(rows, ok) if o], [abs(r[4] - 0.5) + 1e-16 for r, o in zip(rows, ok) if o], ".")
    ax[1].set_xlabel("tau_hat"); ax[1].set_ylabel("|beta_hat - 1/2|")
    fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_V_validation.png"), dpi=130); plt.close(fig)

    with open(os.path.join(RES, "validation_summary.json"), "w") as f:
        json.dump(out, f, indent=1, default=str)
    with open(os.path.join(RES, "checks_validation.json"), "w") as f:
        json.dump(checks, f, indent=1)
    return out, checks


if __name__ == "__main__":
    run()
