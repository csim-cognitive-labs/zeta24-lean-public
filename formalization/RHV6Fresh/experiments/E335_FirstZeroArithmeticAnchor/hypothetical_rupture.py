"""E335 - rupture HYPOTHETIQUE, PARAMETRIQUE, et conservation integrale.

Execute apres la validation.  Le quadruplet rho, conj(rho), 1 - conj(rho), 1 - rho (beta = 1/2 +- d, hauteur T_off
au-dessus de 28, multiplicite m) est un objet de calcul ; il n'est jamais presente comme un zero, et aucune
conclusion sur la fonction de reference n'est tiree de ce monde fabrique.  Les premiers, leurs puissances et
leurs poids ne sont jamais modifies : seul le cote spectral est perturbe.

Cas : (a) non compense ; (b) compense par les amplitudes/phases complexes de K modes de reference, parametres
fixes sur tout l'horizon ; (c) compensation exacte sur un nombre fini de fenetres (rang, residu) ;
(d) compensation sur toutes les fenetres : rappel des theoremes compiles (aucun calcul ne peut la tester).
"""
import json
import os

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e335 import (b_mode, sieve_primes, prime_power_atoms, J0_at, F_increment, F_value, Ei_complex,
                         GaussWindow)

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
DATA = os.path.join(HERE, "..", "data")


def run():
    checks = []

    def check(cid, ok, detail):
        checks.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
        print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)

    Tz = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))
    rp = 0.5 + 1j * Tz
    XH = 1e4
    P = sieve_primes(XH)
    n_, lp_, _ = prime_power_atoms(XH, P)
    w_ = lp_ / np.log(n_)
    pa, pb = P[:-1].astype(float), P[1:].astype(float)
    G = len(pa)
    Dn = (J0_at(pb, n_, w_) - J0_at(pa, n_, w_)) - F_increment(pa, pb, 16)
    # contributions de reference par ecart (matrice locale-globale, 5000 hauteurs publiees)
    la, lb = np.log(pa), np.log(pb)
    Eij = np.zeros((len(rp), G), dtype=complex)    # Ei(rho log b) - Ei(rho log a)
    for i in range(0, len(rp), 250):
        r = rp[i:i + 250][:, None]
        Eij[i:i + 250] = Ei_complex(r * lb[None, :]) - Ei_complex(r * la[None, :])
    Sref = (-2 * np.real(Eij)).sum(axis=0)
    Rref = Dn - Sref
    out = {"n_gaps": G, "X": XH, "rms_Rref": float(np.sqrt(np.mean(Rref ** 2)))}
    print(f"reference : {G} ecarts, RMS(R_5000) = {out['rms_Rref']:.4f}", flush=True)
    win = np.arange(G) // 12

    def quad(d, T, m=1):
        """Contribution par ecart du quadruplet hypothetique (deux membres de partie imaginaire T > 0, chacun avec son
        conjugue) : m [ -2 Re Ei(rho+ log x) - 2 Re Ei(rho- log x) ] entre p_n et p_{n+1}."""
        q = np.zeros(G)
        for b in (0.5 + d, 0.5 - d):
            r = b + 1j * T
            q += m * (b_mode(r, pb) - b_mode(r, pa))
        return q

    # identites H1, H2, H3
    T29 = 29.0
    h1 = float(np.max(np.abs(quad(0.1, T29) - quad(-0.1, T29))))
    check("H1", h1 < 1e-12, f"parite en d de la contribution du quadruplet (identite : meme ensemble) : {h1:.1e}")
    q0 = quad(0.0, T29)
    rat = np.median(np.abs(quad(0.02, T29) - q0) / np.abs(quad(0.01, T29) - q0))
    check("H2", 3.9 <= rat <= 4.1, f"ecart a d = 0 d'ordre d^2 : rapport median defaut(2d)/defaut(d) = {rat:.4f}")
    q = quad(0.1, T29)
    check("H3", bool(np.all(np.abs(q) > 0)), f"insertion : defaut non nul sur chacun des {G} ecarts "
          f"(min |q_n| = {np.min(np.abs(q)):.2e}) ; identite insertTwo_not_reconstruct, pas une contradiction "
          "avec une arrivee OFF authentique")

    # (a) defaut non compense, toutes configurations
    a_rows = []
    for T in (29.0, 39.0):
        for d in (0.01, 0.1, 0.3):
            q = quad(d, T)
            wsum = np.bincount(win, q)
            a_rows.append((T, d, float(np.sqrt(np.mean(q[:5] ** 2))), float(np.sqrt(np.mean(Rref[:5] ** 2))),
                           float(np.sqrt(np.mean(q ** 2))), out["rms_Rref"], float(np.min(np.abs(wsum))),
                           float(np.max(np.abs(wsum))), float(np.max(np.abs(q))),
                           float(np.sqrt(np.mean(q ** 2)) / out["rms_Rref"])))
    with open(os.path.join(RES, "rupture_a_uncompensated.csv"), "w") as f:
        f.write("T_off,d,rms_q_I1_I5,rms_R5000_I1_I5,rms_q_all,rms_R5000_all,min_abs_window_sum,max_abs_window_sum,"
                "max_abs_q,rms_q_over_rms_R\n")
        for r in a_rows:
            f.write(",".join(f"{v:.10g}" for v in r) + "\n")
    r01 = [r for r in a_rows if r[1] == 0.1]
    check("R1", all(r[2] / r[3] > 1 and r[6] > 0 for r in r01),
          "d = 0.1 : RMS(q)/RMS(R_5000) sur I1..I5 = " + ", ".join(f"T={r[0]}: {r[2] / r[3]:.1f}" for r in r01)
          + f" ; sommes par fenetre jamais nulles (min {min(r[6] for r in r01):.2e})")
    with open(os.path.join(RES, "rupture_I1_I5.csv"), "w") as f:
        f.write("fenetre,p_n,p_n+1,D_n,R_ref_5000,q_T29_d0.01,q_T29_d0.1,q_T29_d0.3,q_T39_d0.1\n")
        for n in range(5):
            f.write(f"I{n + 1},{int(pa[n])},{int(pb[n])},{Dn[n]:.10g},{Rref[n]:.10g},{quad(.01, 29)[n]:.10g},"
                    f"{quad(.1, 29)[n]:.10g},{quad(.3, 29)[n]:.10g},{quad(.1, 39)[n]:.10g}\n")

    # (b) et (c) : compensation par les amplitudes/phases complexes des K premiers modes, fixes sur tout l'horizon
    def compensate(qv, K, F):
        fit = win < F
        A = np.hstack([-2 * np.real(Eij[:K]).T, 2 * np.imag(Eij[:K]).T])   # d/d(Re a), d/d(Im a) de -2Re(a*E)
        x, *_ = np.linalg.lstsq(A[fit], -qv[fit], rcond=None)
        rank = int(np.linalg.matrix_rank(A[fit]))
        resid = qv + A @ x
        return {"K": K, "F": F, "n_eq": int(fit.sum()), "n_unk": 2 * K, "rank": rank,
                "res_in": float(np.sqrt(np.mean(resid[fit] ** 2))),
                "res_out": float(np.sqrt(np.mean(resid[~fit] ** 2))),
                "res_out_max": float(np.max(np.abs(resid[~fit]))),
                "q_out": float(np.sqrt(np.mean(qv[~fit] ** 2))), "coef_norm": float(np.linalg.norm(x)),
                "resid": resid}

    qv = quad(0.1, 29.0)
    comp_rows = []
    for K in (20, 100):
        for F in (1, 2, 4, 8, 10, 16, 32):
            c = compensate(qv, K, F)
            comp_rows.append(c)
    with open(os.path.join(RES, "rupture_bc_compensation.csv"), "w") as f:
        f.write("K_modes,F_fenetres_ajustees,n_equations,n_inconnues,rang,rms_residu_dans,rms_residu_hors,"
                "max_residu_hors,rms_defaut_non_compense_hors,norme_coefficients\n")
        for c in comp_rows:
            f.write(f"{c['K']},{c['F']},{c['n_eq']},{c['n_unk']},{c['rank']},{c['res_in']:.6e},{c['res_out']:.6e},"
                    f"{c['res_out_max']:.6e},{c['q_out']:.6e},{c['coef_norm']:.6e}\n")
    cb = [c for c in comp_rows if c["K"] == 20 and c["F"] == 10][0]
    check("R2", cb["res_out"] > 10 * cb["res_in"],
          f"(b) K=20, 10 fenetres : residu dans {cb['res_in']:.2e}, hors {cb['res_out']:.2e} "
          f"(defaut non compense hors {cb['q_out']:.2e})")
    cc = [c for c in comp_rows if c["K"] == 100 and c["F"] == 8][0]
    check("R3", cc["rank"] == min(cc["n_eq"], cc["n_unk"]) and cc["res_in"] < 1e-10,
          f"(c) K=100, 8 fenetres : {cc['n_eq']} equations, {cc['n_unk']} inconnues, rang {cc['rank']}, "
          f"residu dans {cc['res_in']:.1e}")
    check("R4", cc["res_out"] > cc["q_out"],
          f"(c) hors des fenetres d'ajustement : residu {cc['res_out']:.2e} contre defaut non compense {cc['q_out']:.2e}")
    out["compensation"] = [{k: v for k, v in c.items() if k != "resid"} for c in comp_rows]

    # courbe C(x) et rencontres collectives (signe de C dans les ecarts ouverts)
    xg = np.exp(np.linspace(np.log(2.0), np.log(XH), 6000))
    dist = np.min(np.abs(np.log(xg)[:, None] - np.log(n_)[None, :]), axis=1)
    ok = dist > 2e-3
    xg = xg[ok]
    Cx = J0_at(xg, n_, w_) - F_value(xg)
    Sx = np.zeros(len(xg))
    for i in range(0, len(rp), 250):
        Sx += b_mode(rp[i:i + 250][:, None], xg[None, :]).sum(axis=0)
    qx = sum(b_mode(b + 29.0j, xg) for b in (0.6, 0.4))
    e_ref, e_off = float(np.max(np.abs(Sx - Cx))), float(np.max(np.abs(Sx + qx - Cx)))
    check("R5", e_off > e_ref, f"C(x) = J0 - F sur [2, 1e4] : sup |S_5000 - C| = {e_ref:.3f}, avec quadruplet "
          f"(T=29, d=0.1) non compense {e_off:.3f}")
    s_ref = float(np.mean(np.sign(Sx) == np.sign(Cx)))
    s_off = float(np.mean(np.sign(Sx + qx) == np.sign(Cx)))
    out["curve"] = {"sup_ref": e_ref, "sup_off": e_off, "sign_agree_ref": s_ref, "sign_agree_off": s_off}

    # contacts du quadruplet (aucune egalite imposee aux contacts de ligne)
    c_rows, err = [], []
    for b in (0.6, 0.4, 0.5):
        th = np.arctan2(29.0, b)
        for k in range(4):
            Ck, Ck1 = np.exp((th + k * np.pi) / 29.0), np.exp((th + (k + 1) * np.pi) / 29.0)
            Ti = np.pi / np.log(Ck1 / Ck)
            bi = Ti / np.tan(Ti * np.log(Ck))
            if b != 0.5:
                err.append(max(abs(Ti - 29.0), abs(bi - b)))
            c_rows.append((b, k, Ck, Ti, bi))
    sep = min(abs(r[2] - s[2]) for r in c_rows if r[0] != 0.5 for s in c_rows if s[0] == 0.5 and s[1] == r[1])
    check("R6", max(err) < 1e-9 and sep > 0, f"inversion restitue (1/2 +- 0.1, 29) a {max(err):.1e} ; contacts distincts "
          f"de ceux de la ligne a la meme hauteur (ecart min {sep:.2e})")
    with open(os.path.join(RES, "rupture_contacts.csv"), "w") as f:
        f.write("beta,k,C_k,T_inversion,beta_inversion\n")
        for r in c_rows:
            f.write(",".join(f"{v:.12g}" for v in r) + "\n")

    # transformee des premiers (producteur) pres de T_off : residu mesure contre la hauteur d'un membre hypothetique
    R = np.load(os.path.join(RES, "recovered_anchor.npz"))
    c, s, k = R["window_ref"]
    W = GaussWindow(c, s, k)
    taus, N = R["taus"], R["N_ref"]
    M = np.zeros(len(taus), dtype=complex)
    for (T, d, m, ps) in R["comps_ref"]:
        M += m * np.exp(1j * ps) * W.Gt(d + 1j * (T - taus)) / W.norm()
    r7 = []
    for Toff in (29.0, 39.0):
        loc = np.abs(taus - Toff) < 0.5
        res = float(np.max(np.abs(N[loc] - M[loc])))
        h = min(abs(W.Gt(dd + 0j)) / W.norm() for dd in (0.01, -0.01))
        r7.append((Toff, res, h))
    check("R7", all(r[1] < 1e-3 * r[2] for r in r7), "residu des premiers (X=1e8) pres de T_off contre hauteur d'un "
          "membre hypothetique (d = 0.01) : " + ", ".join(f"T={r[0]}: {r[1]:.1e} / {r[2]:.2f}" for r in r7)
          + " (mesure ; certificat d'absence sous 28 = comptage Lean)")
    out["transform_check"] = r7

    # figure
    fig, ax = plt.subplots(1, 3, figsize=(17, 4.6))
    nn = np.arange(1, G + 1)
    ax[0].semilogy(nn, np.abs(Rref) + 1e-16, ",", color="0.5", label="|R_5000| (reference, troncature)")
    for d, col in ((0.01, "#27ae60"), (0.1, "#e67e22"), (0.3, "#c0392b")):
        ax[0].semilogy(nn, np.abs(quad(d, 29.0)), lw=0.7, color=col, label=f"|q_n| quadruplet T=29, d={d}")
    ax[0].set_xlabel("ecart n"); ax[0].legend(fontsize=7); ax[0].set_title("(a) defaut non compense (hypothetique)")
    for c_ in comp_rows:
        if c_["K"] == 20 and c_["F"] == 10:
            ax[1].semilogy(nn, np.abs(c_["resid"]) + 1e-18, lw=0.6, color="#1f4e79", label="(b) K=20, 10 fenetres")
        if c_["K"] == 100 and c_["F"] == 8:
            ax[1].semilogy(nn, np.abs(c_["resid"]) + 1e-18, lw=0.6, color="#c0392b", label="(c) K=100, 8 fenetres")
    ax[1].axvline(96.5, color="#c0392b", ls=":", lw=0.8)
    ax[1].axvline(120.5, color="#1f4e79", ls=":", lw=0.8)
    ax[1].semilogy(nn, np.abs(qv), lw=0.5, color="0.6", label="|q_n| non compense")
    ax[1].set_xlabel("ecart n"); ax[1].legend(fontsize=7)
    ax[1].set_title("(b)/(c) compensation finie : exacte dedans, non transportee dehors")
    for K, mk in ((20, "o-"), (100, "s-")):
        cs = [c_ for c_ in comp_rows if c_["K"] == K]
        ax[2].loglog([c_["n_eq"] for c_ in cs], [c_["res_in"] + 1e-17 for c_ in cs], mk, label=f"K={K} dedans")
        ax[2].loglog([c_["n_eq"] for c_ in cs], [c_["res_out"] for c_ in cs], mk, alpha=.5, label=f"K={K} dehors")
    ax[2].set_xlabel("nombre d'equations (ecarts ajustes)"); ax[2].legend(fontsize=7)
    ax[2].set_title("residu contre taille du systeme fini")
    fig.suptitle("E335 : rupture HYPOTHETIQUE, PARAMETRIQUE (jamais un zero) ; premiers et poids inchanges")
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "fig_rupture_conservation.png"), dpi=130)
    plt.close(fig)

    with open(os.path.join(RES, "rupture_summary.json"), "w") as f:
        json.dump(out, f, indent=1, default=float)
    with open(os.path.join(RES, "checks_rupture.json"), "w") as f:
        json.dump(checks, f, indent=1)
    return out, checks


if __name__ == "__main__":
    run()
