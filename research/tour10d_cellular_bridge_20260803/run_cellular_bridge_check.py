"""Tour 10D — vérification numérique BORNÉE du pont cellulaire.

Portée : INFORMATIF ET EXPLORATOIRE. NON NORMATIF. AUCUNE PRÉMISSE DE PREUVE.
Ceci n'est PAS l'expérimentation globale finale.

Chaque test compare LES DEUX CÔTÉS d'un théorème RÉELLEMENT COMPILÉ dans
formalization/rh_gap_criterion/RhGapCriterion/Round26M58DynamicCellTwoBlockBridge.lean.
Aucune extrapolation asymptotique n'est tirée de cette grille finie.

Définitions reproduites à l'identique depuis les modules Lean :
  p n                     = n-ième premier (p 0 = 2)                  [Basic.lean]
  g n                     = p(n+1) - p(n)                             [Basic.lean]
  aT n                    = g n - log(p n)                            [Basic.lean]
  phiOf n                 = 1 si p n % 6 == 5 sinon 0                 [Round26B4InnovationEnergy]
  innovationJ n           = aT n - (phiOf(n+1) - phiOf n)             [Round26B4InnovationEnergy]
  windowBreak U i         = max(e^U, min(p(i+1), 2e^U))               [Round26ACorrectedBridge]
  scaleSubBreak U i j     = max(wB U i, min(4*p(j+1), wB U (i+1)))    [Round26Round27RHClosure]
  canonicalTHorizon U     = ceil(e^U)                                 [Round25G2CEnergyBridge]
  blockKernelWeight X k   = max(X - p(k+1), 0)                        [Round26M57GrammarPair...]
  energyTerm J X m n      = J m * J n * max(X - max(p(m+1),p(n+1)),0) [TransformDecomposition]
  scaleBlockPairEnergy    = somme de energyTerm sur Ico my mx (carré) [Round26M57ScaleInjection]
"""

import json
import math
import sys

import numpy as np

TOL = 1e-9


def sieve_primes(limit: int) -> np.ndarray:
    s = np.ones(limit + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(limit**0.5) + 1):
        if s[i]:
            s[i * i :: i] = False
    return np.flatnonzero(s)


def build_sequences(n_primes: int):
    """p, innovationJ as numpy arrays, indices 0-based exactly as in Lean."""
    limit = 32
    while True:
        pr = sieve_primes(limit)
        if len(pr) >= n_primes + 8:
            break
        limit *= 2
    p = pr[: n_primes + 8].astype(np.float64)
    g = p[1:] - p[:-1]
    aT = g - np.log(p[:-1])
    phi = (pr[: n_primes + 8] % 6 == 5).astype(np.float64)
    J = aT - (phi[1:] - phi[:-1])
    return p, J


def window_break(U, i, p, eU):
    return max(eU, min(p[i + 1], 2.0 * eU))


def scale_sub_break(U, i, j, p, eU):
    return max(window_break(U, i, p, eU), min(4.0 * p[j + 1], window_break(U, i + 1, p, eU)))


def scale_block_pair_energy(X, my, mx, p, J):
    """Somme double EXACTE de energyTerm sur Ico my mx (jamais via les préfixes)."""
    if mx <= my:
        return 0.0
    idx = np.arange(my, mx)
    a = J[idx]
    q = p[idx + 1]
    W = np.maximum(X - np.maximum.outer(q, q), 0.0)
    return float(a @ W @ a)


def canonical_left_endpoint(x, p):
    """#{n : p(n+1) <= x/4}, i.e. le bord gauche canonique du paramètre x."""
    return int(np.searchsorted(p[1:], x / 4.0, side="right"))


def run_scale(e_pow, p, J, scale4=4.0, extended_shift=2, verbose=True):
    """Un régime d'échelle complet. `scale4`/`extended_shift` servent aux contrôles négatifs."""
    U = math.log(e_pow)
    eU = math.exp(U)
    M = math.ceil(eU)                      # canonicalTHorizon U
    N = math.ceil(2.0 * eU)                # canonicalTHorizon (U + log 2)

    def ssb(i, j):
        return max(window_break(U, i, p, eU),
                   min(scale4 * p[j + 1], window_break(U, i + 1, p, eU)))

    res = {"e_pow": e_pow, "U": U, "M": M, "N": N,
           "scale4": scale4, "extended_shift": extended_shift}

    # ---- poids cellulaires et blocs
    cells = []
    Wmin = math.inf
    K = np.zeros((N, N))
    cell_sum = 0.0
    row_sums = np.zeros(N)
    for i in range(N):
        for j in range(M):
            a = ssb(i, j)
            b = ssb(i, j + 1)
            w = 1.0 / a - 1.0 / b
            Wmin = min(Wmin, w)
            row_sums[i] += w
            if w == 0.0:
                continue
            lo, hi = j + 1, i + 1
            blk = float(J[lo:hi].sum()) if hi > lo else 0.0
            cell_sum += w * blk * blk
            K[lo:hi, lo:hi] += w          # noyau accumulé — chemin INDÉPENDANT
            cells.append((i, j, a, b, w, blk))

    res["n_cells_total"] = N * M
    res["n_cells_nondegenerate"] = len(cells)

    # ---- T2 : poids positifs  (dynamicPairCellWeight_nonneg)
    res["T2_min_cell_weight"] = Wmin
    res["T2_weights_nonneg"] = bool(Wmin >= -TOL)

    # ---- T1 : identité cellulaire en carrés
    #        (dynamic_pairwise_innovation_form_eq_cell_sum)
    kernel_form = float(J[:N] @ K @ J[:N])
    denom = max(abs(kernel_form), abs(cell_sum), 1.0)
    res["T1_kernel_double_sum"] = kernel_form
    res["T1_cell_square_sum"] = cell_sum
    res["T1_rel_err"] = abs(kernel_form - cell_sum) / denom
    res["T1_cell_square_identity"] = bool(res["T1_rel_err"] < 1e-12)

    # ---- T1b : positivité  (dynamicPairwiseInnovationForm_nonneg)
    res["T1b_form_nonneg"] = bool(cell_sum >= -TOL)

    # ---- T3 : géométrie canonique + bloc = Ico (j+1) (i+1)
    #        (dynamic_cell_canonical_endpoints, dynamic_cell_scale_block_eq_Ico)
    bad_endpoints, bad_block = 0, 0
    for (i, j, a, b, w, blk) in cells:
        ok = ((p[i + 1] <= a + TOL) and (b <= p[i + 2] + TOL)
              and (p[j + 1] <= a / 4.0 + TOL) and (b / 4.0 <= p[j + 2] + TOL)
              and (j <= i))
        if not ok:
            bad_endpoints += 1
        lo = int(np.searchsorted(p[1:], a / 4.0, side="right"))
        hi = int(np.searchsorted(p[1:], a, side="right"))
        if (lo, hi) != (j + 1, i + 1):
            bad_block += 1
    res["T3_endpoint_violations"] = bad_endpoints
    res["T3_block_identification_violations"] = bad_block
    res["T3_canonical_endpoints"] = bool(bad_endpoints == 0)
    res["T3_block_is_Ico"] = bool(bad_block == 0)

    # ---- T4 : hmy déchargé + my' <= i  (dynamic_cell_left_endpoint_le,
    #        canonical_extension_left_endpoint_le)
    bad_hmy, bad_myr = 0, 0
    e_of = {}
    for i in range(N):
        e_of[i] = canonical_left_endpoint(float(p[i + extended_shift]), p)
    for (i, j, a, b, w, blk) in cells:
        if not (j + 1 <= e_of[i]):
            bad_hmy += 1
        if not (e_of[i] <= i):
            bad_myr += 1
    res["T4_hmy_violations"] = bad_hmy
    res["T4_myprime_le_r_violations"] = bad_myr
    res["T4_hmy_discharged"] = bool(bad_hmy == 0)
    res["T4_left_endpoint_interior"] = bool(bad_myr == 0)

    # ---- T4b : monotonie des bords gauches  (canonical_left_endpoint_mono)
    mono_bad = 0
    prev = -1
    for i in range(N):
        if e_of[i] < prev:
            mono_bad += 1
        prev = e_of[i]
    res["T4b_left_endpoint_monotone_violations"] = mono_bad
    res["T4b_left_endpoint_monotone"] = bool(mono_bad == 0)

    # ---- T5 : coercivité cellulaire à deux blocs
    #        (dynamic_cell_two_block_coercivity)
    bad_coerc = 0
    worst_ratio = 0.0
    weighted_rhs = 0.0
    for (i, j, a, b, w, blk) in cells:
        myp = e_of[i]
        E1 = scale_block_pair_energy(a, j + 1, i + 1, p, J)
        E2 = scale_block_pair_energy(float(p[i + extended_shift]), myp, i + 2, p, J)
        rhs = 2.0 * E1 + 2.0 * E2
        weighted_rhs += w * rhs
        if blk * blk > rhs + TOL * max(1.0, abs(rhs)):
            bad_coerc += 1
        if rhs > 0:
            worst_ratio = max(worst_ratio, (blk * blk) / rhs)
    res["T5_coercivity_violations"] = bad_coerc
    res["T5_two_block_coercivity"] = bool(bad_coerc == 0)
    # ratio publié UNIQUEMENT parce que l'inégalité correspondante est PROUVÉE
    res["T5_worst_prefix_sq_over_energy_ratio"] = worst_ratio

    # ---- T6 : recomposition pondérée
    #        (dynamicPairwiseInnovationForm_le_weighted_two_block_energy)
    res["T6_lhs_pairwise_form"] = cell_sum
    res["T6_rhs_weighted_two_block"] = weighted_rhs
    res["T6_weighted_recomposition"] = bool(cell_sum <= weighted_rhs + TOL * max(1.0, weighted_rhs))

    # ---- T7 : multiplicité uniforme par ligne
    #        (dynamicPairCellWeight_row_sum_eq / _le)
    tele_bad, mult_bad = 0, 0
    worst_row = 0.0
    for i in range(N):
        tele = 1.0 / ssb(i, 0) - 1.0 / ssb(i, M)
        if abs(row_sums[i] - tele) > 1e-12 * max(1.0, abs(tele)):
            tele_bad += 1
        if row_sums[i] > 1.0 / eU + TOL:
            mult_bad += 1
        worst_row = max(worst_row, row_sums[i] * eU)
    res["T7_telescope_violations"] = tele_bad
    res["T7_multiplicity_violations"] = mult_bad
    res["T7_row_telescope"] = bool(tele_bad == 0)
    res["T7_bounded_multiplicity"] = bool(mult_bad == 0)
    res["T7_worst_row_weight_times_expU"] = worst_row

    if verbose:
        print(json.dumps(res, indent=2, sort_keys=True))
    return res


def main():
    p, J = build_sequences(4096)
    out = {"scope": "INFORMATIF_ET_EXPLORATOIRE / NON_NORMATIF / AUCUNE_PREMISSE",
           "not_the_final_global_experiment": True}

    print("=" * 70)
    print("RÉGIMES PRINCIPAUX (plusieurs ordres de grandeur)")
    print("=" * 70)
    out["regimes"] = [run_scale(e, p, J) for e in (60, 200, 600, 1500)]

    print("=" * 70)
    print("CONTRÔLE NÉGATIF 1 — correspondance d'échelle CASSÉE (facteur 3 au lieu de 4)")
    print("=" * 70)
    neg1 = run_scale(200, p, J, scale4=3.0)
    out["negative_control_scale_mismatch"] = neg1

    print("=" * 70)
    print("CONTRÔLE NÉGATIF 2 — paramètre étendu CASSÉ (p(i+1) au lieu de p(i+2))")
    print("=" * 70)
    neg2 = run_scale(200, p, J, extended_shift=1)
    out["negative_control_wrong_extension"] = neg2

    print("=" * 70)
    print("CONTRÔLE NÉGATIF 3 — déterminisme (re-run identique)")
    print("=" * 70)
    rerun = run_scale(200, p, J, verbose=False)
    base = out["regimes"][1]
    det = all(rerun[k] == base[k] for k in rerun)
    out["determinism_identical"] = bool(det)
    print("determinism_identical =", det)

    # ---- verdict
    pos_keys = ["T1_cell_square_identity", "T1b_form_nonneg", "T2_weights_nonneg",
                "T3_canonical_endpoints", "T3_block_is_Ico", "T4_hmy_discharged",
                "T4_left_endpoint_interior", "T4b_left_endpoint_monotone",
                "T5_two_block_coercivity", "T6_weighted_recomposition",
                "T7_row_telescope", "T7_bounded_multiplicity"]
    all_pass = all(r[k] for r in out["regimes"] for k in pos_keys)
    neg1_breaks = (not neg1["T3_canonical_endpoints"]) or (not neg1["T3_block_is_Ico"])
    neg2_breaks = (not neg2["T4_left_endpoint_interior"]) or \
                  (not neg2["T5_two_block_coercivity"]) or \
                  (not neg2["T4_hmy_discharged"])
    out["ALL_POSITIVE_TESTS_PASS"] = bool(all_pass)
    out["NEGATIVE_CONTROL_1_BREAKS_AS_EXPECTED"] = bool(neg1_breaks)
    out["NEGATIVE_CONTROL_2_BREAKS_AS_EXPECTED"] = bool(neg2_breaks)
    out["VERDICT"] = "PASS" if (all_pass and neg1_breaks and neg2_breaks and det) else "FAIL"

    print("=" * 70)
    print("ALL_POSITIVE_TESTS_PASS            =", all_pass)
    print("NEGATIVE_CONTROL_1_BREAKS          =", neg1_breaks)
    print("NEGATIVE_CONTROL_2_BREAKS          =", neg2_breaks)
    print("DETERMINISM                        =", det)
    print("VERDICT                            =", out["VERDICT"])
    print("=" * 70)

    with open("research/tour10d_cellular_bridge_20260803/RESULTS.json", "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    return 0 if out["VERDICT"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
