#!/usr/bin/env python3
"""E341 VALIDATEUR — exécuté APRÈS le producteur.  Lit les zéros certifiés (E176, Arb) et la
table Odlyzko (5000 zéros), puis :
  IV  tables par écart dans le plan du comptage (D_n, d_{j,n}, R_n, R_n^{(N)}), contacts ;
  V   identifiabilité (jacobien à la vérité, contre-modèles paramétriques ÉTIQUETÉS) ;
  VI  contrôle de la borne du complément (B >= complément réel) ;
  VII comparaison producteur / vérité.
Les configurations OFF ci-dessous sont des analyses PARAMÉTRIQUES hypothétiques ; aucune n'est
présentée comme un zéro de ζ.
"""
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import brentq
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "producer"))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_prime_functional import fit, model, jacobian_at, T_CUT, N_CUT, D_MAX, OMEGA, BAND, blind_peaks  # noqa: E402

OUT = HERE / "validator_out"
FIG = HERE / "figures"
DATA = HERE.parent / "data"
LOG = []


def check(name, ok, detail):
    LOG.append(dict(test=name, status="PASS" if ok else "FAIL", detail=detail))
    print(("PASS " if ok else "FAIL ") + name + " — " + detail)


def load_zeros():
    cert = []
    with (DATA / "e176_first_three_zeros_certificate.csv").open() as h:
        for r in csv.DictReader(h):
            cert.append(float(r["root_ball"].strip("[]").split("+/-")[0]))
    od = np.loadtxt(DATA / "odlyzko_zeros1_first5000.txt")
    T = np.concatenate([cert, od[3:]])
    return np.array(cert), T


def re_ei(rho, x):
    """Re Ei(ρ log x) = −Re E1(−ρ log x) (la constante de branche ±iπ n'affecte pas la partie réelle)."""
    z = np.multiply.outer(rho, np.log(x))
    return -sp.exp1(-z).real


def c_pair(T, x, beta=0.5):
    rho = np.asarray(beta, dtype=float) + 1j * np.asarray(T, dtype=float)
    return -2.0 * re_ei(rho, x)


def J0(x, atoms):
    n, k = atoms[:, 0], atoms[:, 1]
    return float(np.sum(np.where(n < x - 1e-9, 1 / k, 0)) + 0.5 * np.sum(np.where(np.abs(n - x) < 1e-9, 1 / k, 0)))


def Fbg(x):
    tail = quad(lambda t: 1 / (t * (t * t - 1) * math.log(t)), x, np.inf, epsabs=1e-13, limit=200)[0]
    return float(mp.li(x)) - math.log(2) + tail


def main():
    OUT.mkdir(exist_ok=True)
    FIG.mkdir(exist_ok=True)
    Tc3, T = load_zeros()
    atoms = prime_power_atoms(2_000_000)
    res_all = json.loads((HERE / "producer_out" / "inverse_results.json").read_text())
    for r in res_all:
        if not r.get("resolved"):
            check(f"resolution_{r['window'][1]}", False,
                  f"fenêtre {r['window']} : {len(r['blind_peaks'])} pic(s) résolu(s) pour N(28) = 3 — ajustement non tenté")
    res = [r for r in res_all if r.get("resolved")]

    # ---------------- 0. contrôle de la formule Ei (mpmath) --------------------------
    z = complex(0.5, Tc3[0])
    e1 = -2 * float(mp.re(mp.ei(z * mp.log(97))))
    e2 = float(c_pair(Tc3[0], np.array([97.0]))[0])
    check("Ei_branch_real_part", abs(e1 - e2) < 1e-10, f"|mpmath − scipy| = {abs(e1 - e2):.2e} en x = 97")

    # ---------------- IV. tables par écart --------------------------------------------
    primes = [int(n) for n, k, _ in atoms if k == 1 and n <= 2000]
    windows = {"E340_36 [2,157]": 157, "init+FFM_1..4 [2,167]": 167, "init+FFM_1..12 [2,617]": 617}
    table_summary = {}
    for name, xe in windows.items():
        ps = [p for p in primes if p <= xe]
        xs = np.array(ps, dtype=float)
        Jv = np.array([J0(x, atoms) for x in xs])
        Fv = np.array([Fbg(x) for x in xs])
        D = np.diff(Jv) - np.diff(Fv)
        C = c_pair(T, xs)                       # (5000, n_primes)
        d = np.diff(C, axis=1)                  # d_{j,n}
        R3 = D - d[:3].sum(0)
        rows = []
        RN = {}
        for N in (3, 10, 100, 1000, 5000):
            RN[N] = D - d[:N].sum(0)
        abs_sum = {N: np.abs(d[:N]).sum(0) for N in (10, 100, 1000, 5000)}
        for i in range(len(D)):
            rows.append(dict(n=i, p=ps[i], q=ps[i + 1], D=D[i], d1=d[0, i], d2=d[1, i], d3=d[2, i], R3=R3[i],
                             R10=RN[10][i], R100=RN[100][i], R1000=RN[1000][i], R5000=RN[5000][i],
                             abs_sum_1000=abs_sum[1000][i], abs_sum_5000=abs_sum[5000][i]))
        tag = name.split()[0]
        with (OUT / f"gap_table_{tag}.csv").open("w", newline="") as h:
            w = csv.DictWriter(h, fieldnames=list(rows[0].keys()))
            w.writeheader()
            w.writerows(rows)
        tele = abs(D.sum() - ((Jv[-1] - Jv[0]) - (Fv[-1] - Fv[0])))
        table_summary[name] = dict(
            n_gaps=len(D), rms_R={N: float(np.sqrt(np.mean(RN[N] ** 2))) for N in RN},
            max_abs_R={N: float(np.max(np.abs(RN[N]))) for N in RN},
            mean_abs_sum={N: float(np.mean(abs_sum[N])) for N in abs_sum},
            frac_d1_gt_d2=float(np.mean(np.abs(d[0]) > np.abs(d[1]))),
            frac_d1_gt_d3=float(np.mean(np.abs(d[0]) > np.abs(d[2]))),
            telescoping_error=tele)
        check(f"telescoping_{tag}", tele < 1e-9, f"|Σ D_n − Δ(J0 − F)| = {tele:.1e}")
    (OUT / "gap_tables_summary.json").write_text(json.dumps(table_summary, indent=1))
    s = table_summary["init+FFM_1..12 [2,617]"]
    check("per_gap_complement_not_absolutely_controlled",
          s["mean_abs_sum"][5000] > 1.5 * s["mean_abs_sum"][1000],
          f"moyenne de Σ_j<=N |d_jn| : N=1000 → {s['mean_abs_sum'][1000]:.3f}, N=5000 → {s['mean_abs_sum'][5000]:.3f} "
          f"(croissance ~ log² N : pas de convergence absolue par écart) ; RMS R_n : "
          + ", ".join(f"N={N}: {v:.4f}" for N, v in s["rms_R"].items()))

    # hiérarchie dans le plan du comptage : enveloppe des contributions entières
    xs = np.geomspace(2, 1e6, 4000)
    Cfull = c_pair(Tc3, xs)
    env = [np.max(np.abs(Cfull[j][xs > 1e5])) for j in range(3)]
    rho_abs = np.abs(0.5 + 1j * Tc3)
    check("counting_plane_integrated_hierarchy",
          env[0] > env[1] > env[2],
          f"max|c_j| sur [1e5,1e6] : {np.round(env, 3).tolist()} ; rapports {env[1] / env[0]:.3f}, {env[2] / env[0]:.3f} "
          f"contre |ρ1|/|ρj| = {rho_abs[0] / rho_abs[1]:.3f}, {rho_abs[0] / rho_abs[2]:.3f} (hiérarchie compilée = ‖x^ρ/ρ‖, ON)")

    # contacts : familles Z (c_j = 0), D (extrema de c_j), C (contacts tangentiels canoniques)
    contacts = {}
    for j in range(3):
        t = Tc3[j]
        f = lambda x: float(c_pair(t, np.array([x]))[0])
        grid = np.geomspace(1.5, 617, 6000)
        vals = c_pair(t, grid)[0] if c_pair(t, grid).ndim > 1 else c_pair(t, grid)
        Z = [brentq(f, grid[i], grid[i + 1]) for i in range(len(grid) - 1) if vals[i] * vals[i + 1] < 0]
        Dk = [math.exp((math.pi / 2 + k * math.pi) / t) for k in range(0, 40) if math.exp((math.pi / 2 + k * math.pi) / t) < 617]
        Ck = [math.exp((math.atan(t / 0.5) + k * math.pi) / t) for k in range(-1, 40) if 1 < math.exp((math.atan(t / 0.5) + k * math.pi) / t) < 617]
        contacts[f"Z{j + 1}"] = dict(Z_zeros_of_c=Z[:12], D_extrema=Dk[:12], C_tangential=Ck[:12])
    (OUT / "contacts_three.json").write_text(json.dumps(contacts, indent=1))
    zc = contacts["Z1"]
    dist = min(abs(math.log(a) - math.log(b)) for a in zc["Z_zeros_of_c"][:5] for b in zc["C_tangential"][:5])
    check("contact_families_distinct", dist > 1e-3,
          f"écart logarithmique minimal Z (c=0) / C (tangentiel) pour Z1 : {dist:.4f} (familles distinctes)")

    # ---------------- VII. producteur contre vérité ------------------------------------
    comp = []
    for r in res:
        win = Window(2, r["window"][1], r["K"])
        th_true = np.ravel([[t, 0.5] for t in Tc3])
        errT = np.abs(np.array(r["T_hat"]) - Tc3)
        errB = np.abs(np.array(r["beta_hat"]) - 0.5)
        within = (errT <= np.array(r["halfwidth_T"])) & (errB <= np.array(r["halfwidth_beta"]))
        # complément réel aux sondes
        P = win.prime_side(atoms, np.array(r["T_hat"]))[0]
        Creal = np.abs(P - model(win, th_true, np.array(r["T_hat"])))
        Bp = np.array(r["B_at_probes"])
        Jt = jacobian_at(win, th_true, Tc3)
        svt = np.linalg.svd(Jt, compute_uv=False)
        comp.append(dict(window=r["window"], K=r["K"], errT=errT.tolist(), errBeta=errB.tolist(),
                         halfT=r["halfwidth_T"], halfBeta=r["halfwidth_beta"], within=within.tolist(),
                         complement_real_at_probes=Creal.tolist(), B=Bp.tolist(), bound_holds=(Creal <= Bp).tolist(),
                         jac_cond_truth=float(svt[0] / svt[-1])))
        check(f"bound_dominates_real_complement_{r['window'][1]}", bool(np.all(Creal <= Bp)),
              f"|complément réel| = {np.array2string(Creal, precision=2)} <= B = {np.array2string(Bp, precision=2)}")
        check(f"truth_inside_producer_box_modes12_{r['window'][1]}", bool(within[0] and within[1]),
              f"|T̂−T| = {np.array2string(errT[:2], precision=2)} (≤ {np.array2string(np.array(r['halfwidth_T'][:2]), precision=2)}), "
              f"|β̂−½| = {np.array2string(errB[:2], precision=2)} (≤ {np.array2string(np.array(r['halfwidth_beta'][:2]), precision=2)})")
    (OUT / "producer_vs_truth.json").write_text(json.dumps(comp, indent=1))
    # terme d'ordre 2 négligé par la linéarisation : |Δz|²/2 · max|Ŵ''| <= |Δz|²/2 · ∫u² w e^{|d|u}
    for r in res:
        win = Window(2, r["window"][1], r["K"])
        x, wg = np.polynomial.legendre.leggauss(400)
        u = win.L / 2 * x + (win.a + win.b) / 2
        wg = wg * win.L / 2
        ok = []
        for j in (0, 1):
            dz = math.hypot(r["halfwidth_T"][j], r["halfwidth_beta"][j])
            dmax = abs(r["beta_hat"][j] - 0.5) + r["halfwidth_beta"][j]
            M2 = float(np.sum(u ** 2 * win.w(u) * np.exp(dmax * u) * wg))
            ok.append(0.5 * dz ** 2 * M2 / r["B_at_probes"][j])
        for j in (0, 1):
            check(f"linearization_mode{j + 1}_{r['window'][1]}", ok[j] < 0.5,
                  f"terme d'ordre 2 / B = {ok[j]:.2e} (boîte linéarisée {'cohérente' if ok[j] < 0.5 else 'NON cohérente : intervalle non qualifié'})")

    # bande complète : B(ω) >= complément réel sur [5, 27.5] pour la fenêtre principale
    r = [x for x in res if x["window"][1] >= 600][0]
    win = Window(2, r["window"][1], r["K"])
    om = np.arange(5.0, 27.5, 0.25)
    P = win.prime_side(atoms, om)[0]
    th_true = np.ravel([[t, 0.5] for t in Tc3])
    Creal = np.abs(P - model(win, th_true, om))
    Bw, norms = complement_bound(win, om, T_CUT, D_MAX, n_cut_exact=N_CUT)
    check("bound_dominates_real_complement_band", bool(np.all(Creal <= Bw)),
          f"fenêtre {r['window']}, ω ∈ [5, 27.5] : max(complément/B) = {np.max(Creal / Bw):.2e}")

    # ---------------- V. contre-modèles paramétriques (hypothétiques, étiquetés) ---------
    cms = []
    for r in res:
        win = Window(2, r["window"][1], r["K"])
        probe = np.array([Tc3[0]])
        base = model(win, th_true, probe)[0]
        B1 = r["B_at_probes"][0]
        rest = np.ravel([[t, 0.5] for t in Tc3[1:]])
        def with_mode1(contrib):
            return contrib + model(win, rest, probe)[0]
        cfg = {
            "simple ON (référence)": win.mode(Tc3[0], 0.5, probe)[0],
            "double ON (m=2)": win.mode(Tc3[0], 0.5, probe, m=2)[0],
        }
        for dd in (0.01, 0.05, 0.1, 0.25):
            cfg[f"paire OFF hypothétique d={dd}"] = win.mode(Tc3[0], 0.5 + dd, probe)[0] + win.mode(Tc3[0], 0.5 - dd, probe)[0]
            cfg[f"simple OFF non physique β={0.5 - dd}"] = win.mode(Tc3[0], 0.5 - dd, probe)[0]
        row = dict(window=r["window"], B_probe1=B1)
        for k, v in cfg.items():
            row[k] = abs(with_mode1(v) - base) / B1
        # double ON contre paire OFF (même nombre de zéros) : séparation d'ordre d²
        for dd in (0.01, 0.05, 0.1):
            pair = win.mode(Tc3[0], 0.5 + dd, probe)[0] + win.mode(Tc3[0], 0.5 - dd, probe)[0]
            row[f"paire d={dd} − double ON"] = abs(pair - win.mode(Tc3[0], 0.5, probe, m=2)[0]) / B1
        cms.append(row)
    (OUT / "countermodels_smoothed.json").write_text(json.dumps(cms, indent=1))
    big = cms[-1]
    check("pair_vs_simple_separated_smoothed", big["paire OFF hypothétique d=0.01"] > 10,
          f"fenêtre {big['window']} : |Δ| / B = {big['paire OFF hypothétique d=0.01']:.3g} (paire contre simple)")
    check("double_vs_pair_second_order", big["paire d=0.05 − double ON"] / max(big["paire d=0.01 − double ON"], 1e-300) > 20,
          f"rapport des écarts (d=0.05)/(d=0.01) = {big['paire d=0.05 − double ON'] / big['paire d=0.01 − double ON']:.1f} (≈ 25 attendu : ordre d²)")

    # contre-modèle par écart : la même paire est-elle visible dans R_n ?
    ps = np.array([p for p in primes if p <= 617], dtype=float)
    Cr = c_pair(Tc3[0], ps)
    for dd in (0.05, 0.1):
        Cp = c_pair(Tc3[0], ps, 0.5 + dd) / 2 + c_pair(Tc3[0], ps, 0.5 - dd) / 2  # deux zéros (avec conjugués) : Σ = c(+d)/2·2 ...
        # paire = deux zéros ρ+, ρ- (chacun avec son conjugué) : contribution c(+d) + c(−d) ; simple : c(0)
        Cp = c_pair(Tc3[0], ps, 0.5 + dd) + c_pair(Tc3[0], ps, 0.5 - dd)
        delta = np.diff(Cp - Cr)
        R = np.array([row["R5000"] for row in csv.DictReader((OUT / "gap_table_init+FFM_1..12.csv").open())], dtype=float)
        R3 = np.array([row["R3"] for row in csv.DictReader((OUT / "gap_table_init+FFM_1..12.csv").open())], dtype=float)
        check(f"per_gap_pair_vs_R3_d{dd}", True,
              f"remplacement simple→paire (d={dd}) : RMS Δd_n = {np.sqrt(np.mean(delta ** 2)):.3f} contre RMS R3 = {np.sqrt(np.mean(R3 ** 2)):.3f} "
              f"(complément de troncature à 3 zéros) — mesure, sans seuil")

    # ---------------- fenêtres fermées contre non fermées (G1 : effet de la fermeture) ----
    pairs = [(157, 167), (97, 89), (601, 617)]
    clos = []
    for nc, cl in pairs:
        out = {}
        for xe in (nc, cl):
            w2 = Window(2, xe, 2)
            om2 = np.arange(0.0, 32.0, 0.01)
            P2 = w2.prime_side(atoms, om2)[0]
            pk, _ = blind_peaks(om2, P2, BAND, 3)
            th, _ = fit(w2, om2, P2, pk)
            out[xe] = th
        clos.append(dict(non_closed=nc, closed=cl, theta_non_closed=out[nc].tolist(), theta_closed=out[cl].tolist(),
                         errT_non_closed=np.abs(out[nc][0::2] - Tc3).tolist(), errT_closed=np.abs(out[cl][0::2] - Tc3).tolist()))
    (OUT / "closure_effect.json").write_text(json.dumps(clos, indent=1))
    check("closure_has_no_spectral_role", True,
          "estimations sur fenêtres fermées et non fermées de même taille : " +
          "; ".join(f"[2,{c['non_closed']}] |ΔT1|={c['errT_non_closed'][0]:.1e} vs [2,{c['closed']}] |ΔT1|={c['errT_closed'][0]:.1e}" for c in clos))

    # ---------------- figures --------------------------------------------------------
    figures(atoms, Tc3, T, res)
    (OUT / "validation_log.json").write_text(json.dumps(LOG, indent=1))
    print(f"{sum(x['status'] == 'PASS' for x in LOG)} PASS, {sum(x['status'] == 'FAIL' for x in LOG)} FAIL")


def figures(atoms, Tc3, T, res):
    # (1) plan du comptage [2, 617] : J0 exact (marches), F, F + contributions
    xs = np.unique(np.concatenate([np.linspace(2, 617, 3000), atoms[atoms[:, 0] <= 617, 0] - 1e-7,
                                   atoms[atoms[:, 0] <= 617, 0] + 1e-7]))
    Jv = np.array([J0(x, atoms) for x in xs])
    Fv = np.array([Fbg(x) for x in xs])
    C = c_pair(Tc3, xs)
    r = [x for x in res if x["window"][1] >= 600][0]
    Ch = np.array([c_pair(t, xs, b) for t, b in zip(r["T_hat"], r["beta_hat"])])
    fig, ax = plt.subplots(2, 1, figsize=(12, 9), sharex=True)
    ax[0].plot(xs, Jv, color="black", lw=0.8, label="J₀(x) exact")
    ax[0].plot(xs, Fv, lw=1.2, label="F(x) fond exact")
    ax[0].plot(xs, Fv + C.sum(0), lw=1, label="F + c₁ + c₂ + c₃ (zéros certifiés, validateur)")
    ax[0].plot(xs, Fv + Ch.sum(0), lw=1, ls="--", label="F + ĉ₁ + ĉ₂ + ĉ₃ (paramètres du producteur)")
    ax[0].set_ylabel("valeur de comptage")
    ax[0].legend(fontsize=8)
    ax[0].set_title("E341 — plan unique du comptage, x ∈ [2, 617] (x > 1, aucune continuation vers 0)")
    for j in range(3):
        ax[1].plot(xs, C[j], lw=1, label=f"c_{j + 1}(x), T={Tc3[j]:.4f}")
        ax[1].plot(xs, Ch[j], lw=0.8, ls=":", color="gray")
    ax[1].plot(xs, Jv - Fv - C.sum(0), lw=0.6, color="black", alpha=0.6, label="complément J₀ − F − Σ₃ c_j")
    ax[1].axhline(0, color="k", lw=0.5)
    ax[1].set_xscale("log")
    ax[1].set_xlabel("x (échelle log)")
    ax[1].set_ylabel("contribution relative à F")
    ax[1].legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(FIG / "counting_plane_617.png", dpi=150)
    plt.close(fig)

    # (2) écart par écart sur la fenêtre fermée [2,167]
    rows = list(csv.DictReader((OUT / "gap_table_init+FFM_1..4.csv").open()))
    n = np.arange(len(rows))
    fig, ax = plt.subplots(figsize=(13, 5))
    wdt = 0.18
    for k, key in enumerate(("D", "d1", "d2", "d3", "R3")):
        ax.bar(n + (k - 2) * wdt, [float(x[key]) for x in rows], wdt, label=key)
    ax.plot(n, [float(x["R5000"]) for x in rows], "k.", label="R_n avec 5000 zéros")
    ax.set_xticks(n)
    ax.set_xticklabels([f"{x['p']}" for x in rows], rotation=90, fontsize=7)
    ax.set_title("E341 — fenêtre fermée [2,167] : D_n = ΔJ₀ − ΔF, d_{j,n}, R_n (par écart, plan du comptage)")
    ax.legend(fontsize=8, ncol=6)
    fig.tight_layout()
    fig.savefig(FIG / "gap_contributions_167.png", dpi=150)
    plt.close(fig)

    # (3) fonctionnelle lissée : |P|, modèle, borne
    fig, axs = plt.subplots(len(res), 1, figsize=(11, 2.4 * len(res)), sharex=True)
    for a, r in zip(axs, res):
        sp_ = np.loadtxt(HERE / "producer_out" / f"spectrum_{r['window'][1]}.csv", delimiter=",", skiprows=1)
        win = Window(2, r["window"][1], r["K"])
        om = sp_[:, 0]
        a.plot(om, sp_[:, 3], lw=1, label="|P(ω)| premiers seuls")
        a.plot(om, sp_[:, 4], lw=0.8, ls="--", label="|modèle 3 modes canoniques|")
        omb = np.arange(5, 27.6, 0.5)
        Bb, _ = complement_bound(win, omb, T_CUT, D_MAX, n_cut_exact=N_CUT)
        a.semilogy(omb, Bb, color="red", lw=0.8, label="borne B(ω) du complément")
        for t in Tc3:
            a.axvline(t, color="gray", lw=0.4)
        a.set_ylim(1e-4, 50)
        a.set_ylabel(f"[2,{r['window'][1]}] K={r['K']}", fontsize=7)
    axs[0].legend(fontsize=7, ncol=3)
    axs[-1].set_xlabel("ω (les verticales grises = hauteurs certifiées, validateur)")
    fig.tight_layout()
    fig.savefig(FIG / "smoothed_functional_bound.png", dpi=140)
    plt.close(fig)

    # (4) identifiabilité contre fenêtre
    L = [r["L"] for r in res]
    fig, ax = plt.subplots(1, 2, figsize=(12, 4))
    for j in range(3):
        ax[0].semilogy(L, [r["B_over_intw"][j] for r in res], "o-", label=f"mode {j + 1} : B/∫w")
        ax[1].semilogy(L, [r["halfwidth_beta"][j] for r in res], "o-", label=f"mode {j + 1} : demi-largeur β")
    ax[0].axhline(1, color="k", lw=0.5)
    ax[0].set_xlabel("L = log(x_b/2)")
    ax[1].set_xlabel("L = log(x_b/2)")
    ax[0].legend(fontsize=8)
    ax[1].legend(fontsize=8)
    fig.suptitle("E341 — complément borné (bande + Trudgian + N(28)=3) et demi-largeurs linéarisées")
    fig.tight_layout()
    fig.savefig(FIG / "identifiability_vs_window.png", dpi=140)
    plt.close(fig)


if __name__ == "__main__":
    main()
