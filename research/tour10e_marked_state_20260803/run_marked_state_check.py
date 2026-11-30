"""Tour 10E — vérification numérique CIBLÉE de la chaîne d'état marqué.

Portée : INFORMATIF ET EXPLORATOIRE. NON NORMATIF. AUCUNE PRÉMISSE DE PREUVE.
Ceci n'est PAS l'expérimentation globale finale.

Chaque test compare LES DEUX CÔTÉS d'un théorème RÉELLEMENT COMPILÉ dans
Round26M58MarkedState{Geometry,CumulativeOperator,Energy,Gram,B4Comparison}.lean.

Définitions reproduites à l'identique depuis Lean :
  chebyshevθ x            = Σ_{q ≤ x, q premier} log q                [Basic.lean]
  thetaErrorReal x        = x − chebyshevθ ⌊x⌋                        [Round25M50]
  thetaScaleFourDefectReal t = thetaErrorReal t − thetaErrorReal (t/4)[Round26M57]
  windowBreak U i         = max(e^U, min(p(i+1), 2e^U))               [Round26ACorrectedBridge]
  scaleSubBreak U i j     = max(wB U i, min(4·p(j+1), wB U (i+1)))    [Round26Round27RHClosure]
  thetaScaleFourCellConstant m j = θ(p j) − θ(p m)                    [via correctedTAtPrime]
  scaleCellQuadraticForm a b C   = (9/16)(b−a) + (3/2)C(log b−log a) + C²(1/a−1/b)
  staircaseCellDiscrepancy a b C = (1/a−1/b)C + (3/4)(log b−log a)
  geometricCellVariance a b      = (9/16)((1/a−1/b)(b−a) − (log b−log a)²)
  cellStateDrift a b             = (3/4)((log b−log a) − a(1/a−1/b))
  cellAffineState U i j          = thetaScaleFourDefectReal (scaleSubBreak U i j)

Les cellules DÉGÉNÉRÉES (a = b) contribuent exactement 0 à toutes les sommes
(convention Lean x/0 = 0, et les trois formes s'annulent) : seules les cellules non
dégénérées sont énumérées, ce qui rend la grille jusqu'au million de premiers accessible.
"""

import json
import math
import sys

import numpy as np

TOL = 1e-9


def sieve(limit):
    s = np.ones(limit + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(limit**0.5) + 1):
        if s[i]:
            s[i * i :: i] = False
    return np.flatnonzero(s)


class Census:
    """p (0-indexed, p[0]=2), theta_at_p[k] = chebyshevθ(p k), and θ(x) for real x."""

    def __init__(self, n_primes):
        limit = 1 << 15
        while True:
            pr = sieve(limit)
            if len(pr) >= n_primes:
                break
            limit *= 2
        self.p = pr[:n_primes].astype(np.float64)
        self.p_int = pr[:n_primes]
        self.logp = np.log(self.p)
        self.theta_at_p = np.cumsum(self.logp)      # θ(p_k) = Σ_{n<=k} log p_n
        self.n = n_primes

    def theta_real(self, x):
        """chebyshevθ ⌊x⌋ = Σ_{q ≤ ⌊x⌋} log q."""
        k = int(np.searchsorted(self.p_int, math.floor(x), side="right"))
        return float(self.theta_at_p[k - 1]) if k > 0 else 0.0

    def theta_err(self, x):
        return x - self.theta_real(x)

    def defect4(self, t):
        return self.theta_err(t) - self.theta_err(t / 4.0)

    def cell_const(self, m, j):
        """thetaScaleFourCellConstant m j = θ(p j) − θ(p m)  (m, j ≥ 1)."""
        return float(self.theta_at_p[j] - self.theta_at_p[m])


def scale_cell_quadratic_form(a, b, C):
    if b <= a:
        return 0.0
    return (9 / 16) * (b - a) + (3 / 2) * C * (math.log(b) - math.log(a)) + C * C * (1 / a - 1 / b)


def staircase_discrepancy(a, b, C):
    return (1 / a - 1 / b) * C + (3 / 4) * (math.log(b) - math.log(a))


def geometric_variance(a, b):
    return (9 / 16) * ((1 / a - 1 / b) * (b - a) - (math.log(b) - math.log(a)) ** 2)


def cell_state_drift(a, b):
    return (3 / 4) * ((math.log(b) - math.log(a)) - a * (1 / a - 1 / b))


def block_pair_energy(X, my, mx, cen, J):
    if mx <= my:
        return 0.0
    idx = np.arange(my, mx)
    a = J[idx]
    q = cen.p[idx + 1]
    W = np.maximum(X - np.maximum.outer(q, q), 0.0)
    return float(a @ W @ a)


def innovation_sequence(cen, upto):
    p = cen.p[: upto + 2]
    g = p[1:] - p[:-1]
    aT = g - np.log(p[:-1])
    phi = (cen.p_int[: upto + 2] % 6 == 5).astype(np.float64)
    return aT - (phi[1:] - phi[:-1])


def run(e_pow, cen, with_10d=False):
    U = math.log(e_pow)
    eU = math.exp(U)
    M = math.ceil(eU)
    N = math.ceil(2.0 * eU)
    assert N + 2 < cen.n, "census too small"

    def wB(i):
        return max(eU, min(cen.p[i + 1], 2.0 * eU))

    B4 = CM = GEO = MS = CROSS = DRIFTE = 0.0
    Lmax = 0.0
    max_affine_err = 0.0
    n_cells = 0
    wsum_check = 0.0

    for i in range(N):
        lo_w, hi_w = wB(i), wB(i + 1)
        if hi_w <= lo_w:
            continue                                   # toute la ligne est dégénérée
        # les j tels que 4p(j+1) tombe dans (lo_w, hi_w), avec marge
        jlo = int(np.searchsorted(cen.p, lo_w / 4.0, side="left")) - 2
        jhi = int(np.searchsorted(cen.p, hi_w / 4.0, side="right")) + 2
        jlo = max(0, jlo - 1)
        jhi = min(M, jhi + 1)
        for j in range(jlo, jhi):
            a = max(lo_w, min(4.0 * cen.p[j + 1], hi_w))
            b = max(lo_w, min(4.0 * cen.p[j + 2], hi_w))
            if b <= a:
                continue
            n_cells += 1
            w = 1.0 / a - 1.0 / b
            wsum_check += w
            C = cen.cell_const(i + 1, j + 1)
            state = cen.defect4(a)
            max_affine_err = max(max_affine_err, abs(state - ((3 / 4) * a + C)))
            d = staircase_discrepancy(a, b, C)
            G = geometric_variance(a, b)
            dr = cell_state_drift(a, b)
            B4 += scale_cell_quadratic_form(a, b, C)
            CM += d * d / w
            GEO += G / w
            MS += w * state * state
            CROSS += 2 * state * dr
            DRIFTE += dr * dr / w
            Lmax = max(Lmax, b - a)

    L2e = Lmax * Lmax * math.exp(-U)
    den = max(abs(B4), 1.0)
    res = {
        "e_pow": e_pow, "U": U, "M": M, "N": N, "n_nondegenerate_cells": n_cells,
        "B4_thetaScaleFourMellinEnergy": B4,
        "CM_centeredMeanEnergy": CM,
        "GEO_geometricContribution": GEO,
        "MS_globalWeightedStateEnergy": MS,
        "CROSS_state_drift": CROSS,
        "DRIFT_contribution": DRIFTE,
        "L_maxCellLength": Lmax,
        "L2_exp_negU": L2e,
        # ---- identités exactes
        "ID1_mean_variance_relres": abs(B4 - (CM + GEO)) / den,
        "ID2_centered_state_relres": abs(CM - (MS + CROSS + DRIFTE)) / max(abs(CM), 1.0),
        "ID3_max_affine_state_err": max_affine_err,
        # ---- bornes prouvées
        "BND_geo_le_916_expU": bool(GEO <= (9 / 16) * eU + TOL),
        "BND_geo_le_964_L2": bool(GEO <= (9 / 64) * L2e + TOL * max(1.0, L2e)),
        "BND_drift_le_964_L2": bool(DRIFTE <= (9 / 64) * L2e + TOL * max(1.0, L2e)),
        "CMP_B4_le_2MS_plus_rem": bool(B4 <= 2 * MS + (27 / 64) * L2e + TOL * max(1.0, MS)),
        "CMP_MS_le_2B4_plus_rem": bool(MS <= 2 * B4 + (9 / 32) * L2e + TOL * max(1.0, B4)),
        # ---- pourcentages et exposants empiriques
        "pct_centered_of_B4": 100.0 * CM / den,
        "pct_geometric_of_B4": 100.0 * GEO / den,
        "ratio_MS_over_B4": MS / den,
        "ratio_L2e_over_B4": L2e / den,
        "empirical_exponent_B4": math.log(max(B4, 1e-300)) / U,
        "empirical_exponent_MS": math.log(max(MS, 1e-300)) / U,
        "empirical_exponent_L": math.log(max(Lmax, 1e-300)) / U,
        "empirical_exponent_L2e": math.log(max(L2e, 1e-300)) / U,
    }

    if with_10d:
        # ---- Tour 10D : majorant pondéré à deux blocs, pour la réconciliation §7
        J = innovation_sequence(cen, N + 2)
        e_of = {}
        maj = 0.0
        pair_form = 0.0
        for i in range(N):
            e_of[i] = int(np.searchsorted(cen.p[1:], cen.p[i + 2] / 4.0, side="right"))
        for i in range(N):
            lo_w, hi_w = wB(i), wB(i + 1)
            if hi_w <= lo_w:
                continue
            jlo = max(0, int(np.searchsorted(cen.p, lo_w / 4.0, side="left")) - 3)
            jhi = min(M, int(np.searchsorted(cen.p, hi_w / 4.0, side="right")) + 3)
            for j in range(jlo, jhi):
                a = max(lo_w, min(4.0 * cen.p[j + 1], hi_w))
                b = max(lo_w, min(4.0 * cen.p[j + 2], hi_w))
                if b <= a:
                    continue
                w = 1.0 / a - 1.0 / b
                blk = float(J[j + 1 : i + 1].sum()) if i + 1 > j + 1 else 0.0
                pair_form += w * blk * blk
                E1 = block_pair_energy(a, j + 1, i + 1, cen, J)
                E2 = block_pair_energy(float(cen.p[i + 2]), e_of[i], i + 2, cen, J)
                maj += w * (2 * E1 + 2 * E2)
        res["TOUR10D_pairwise_form"] = pair_form
        res["TOUR10D_weighted_two_block_majorant"] = maj
        res["TOUR10D_majorant_over_MS"] = maj / max(abs(MS), 1e-300)
        res["TOUR10D_majorant_over_B4"] = maj / den
    return res


def main():
    print("building census (1e6 primes)…", flush=True)
    cen = Census(1_000_000)
    print("census: p[0]=%d p[-1]=%d" % (cen.p_int[0], cen.p_int[-1]), flush=True)

    out = {
        "scope": "INFORMATIF_ET_EXPLORATOIRE / NON_NORMATIF / AUCUNE_PREMISSE",
        "not_the_final_global_experiment": True,
        "census_n_primes": cen.n,
        "census_max_prime": int(cen.p_int[-1]),
    }

    regimes = []
    for e in (200, 600, 1500):
        r = run(e, cen, with_10d=True)
        regimes.append(r)
        print(f"e^U={e:>7} cells={r['n_nondegenerate_cells']:>7} B4={r['B4_thetaScaleFourMellinEnergy']:.4g} "
              f"MS={r['MS_globalWeightedStateEnergy']:.4g} L={r['L_maxCellLength']:.4g} "
              f"L2e={r['L2_exp_negU']:.4g} 10Dmaj={r['TOUR10D_weighted_two_block_majorant']:.4g}", flush=True)
    for e in (5000, 20000, 100000):
        r = run(e, cen, with_10d=False)
        regimes.append(r)
        print(f"e^U={e:>7} cells={r['n_nondegenerate_cells']:>7} B4={r['B4_thetaScaleFourMellinEnergy']:.4g} "
              f"MS={r['MS_globalWeightedStateEnergy']:.4g} L={r['L_maxCellLength']:.4g} "
              f"L2e={r['L2_exp_negU']:.4g}", flush=True)
    out["regimes"] = regimes

    # ---- contrôles négatifs
    print("negative control: wrong cell constant (shift by one prime index)", flush=True)

    def run_bad(e_pow):
        orig = Census.cell_const
        Census.cell_const = lambda self, m, j: float(self.theta_at_p[j] - self.theta_at_p[m + 1])
        try:
            return run(e_pow, cen)
        finally:
            Census.cell_const = orig

    neg = run_bad(600)
    out["negative_control_wrong_cell_constant"] = neg
    neg_breaks = (neg["ID1_mean_variance_relres"] > 1e-8) or (neg["ID3_max_affine_state_err"] > 1e-6)

    rerun = run(600, cen)
    base = regimes[1]
    det = all(rerun[k] == base[k] for k in rerun if not k.startswith("TOUR10D"))
    out["determinism_identical"] = bool(det)

    keys = ["BND_geo_le_916_expU", "BND_geo_le_964_L2", "BND_drift_le_964_L2",
            "CMP_B4_le_2MS_plus_rem", "CMP_MS_le_2B4_plus_rem"]
    ids_ok = all(r["ID1_mean_variance_relres"] < 1e-10 and r["ID2_centered_state_relres"] < 1e-10
                 and r["ID3_max_affine_state_err"] < 1e-8 for r in regimes)
    bnds_ok = all(r[k] for r in regimes for k in keys)
    out["ALL_IDENTITIES_EXACT"] = bool(ids_ok)
    out["ALL_PROVED_BOUNDS_HOLD"] = bool(bnds_ok)
    out["NEGATIVE_CONTROL_BREAKS"] = bool(neg_breaks)
    out["VERDICT"] = "PASS" if (ids_ok and bnds_ok and neg_breaks and det) else "FAIL"

    print("=" * 72)
    print("ALL_IDENTITIES_EXACT    =", ids_ok)
    print("ALL_PROVED_BOUNDS_HOLD  =", bnds_ok)
    print("NEGATIVE_CONTROL_BREAKS =", neg_breaks)
    print("DETERMINISM             =", det)
    print("VERDICT                 =", out["VERDICT"])
    print("=" * 72)

    with open("research/tour10e_marked_state_20260803/RESULTS.json", "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    return 0 if out["VERDICT"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
