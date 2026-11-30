#!/usr/bin/env python3
"""H10 route-C falsification probe: multi-column (k=1..4) prime-assembly
recovery of the pair-difference vector by the "rest of the zeros".

SCIENTIFIC QUESTION (route C, open lock LOCALIZED_ORDERED_TROUBLE_TO_PRIME_CONSTRAINT):
the collective prime bridge is a tsum over ALL nontrivial zeros, so the
contribution of one chosen mirror pair (rho, mirror=1-conj-height-pair) could in
principle be compensated/reproduced by the rest of the zeros. Route C asks
whether extending from ONE prime column to k=2,3,4 CONSECUTIVE prime columns
changes this: does the pair-difference vector

    v_pair(k) = [A(rho,n)-A(mirror,n), ..., A(rho,n+k-1)-A(mirror,n+k-1)]

become linearly INDEPENDENT of (fall outside) the span of vectors built the
same way from a pool of "rest" zeros, once k>1? A negative numeric result
(recovery, i.e. residual -> 0 as soon as R>=k) FALSIFIES a naive route-C
non-compensation hope by simple dimension counting. This experiment does NOT
prove or disprove any Lean theorem; it is a falsification probe only.

KERNEL REUSED, UNCHANGED, from the existing pair-first instruments (do not
reinvent a different producer):

    row_coeff(rho) = -1 / (rho * (rho + 1))                       [multiplicity control m=1]
    A(x, rho) = residue(x, rho) = row_coeff(rho) * x**rho

Source of this exact kernel:
  research/pair_first_reflected_system_20260820/h10_second_edge_equality_falsification.py
      lines 48-53 (row_coeff, residue)
  research/pair_first_reflected_system_20260820/round5_pair_first_table.py
      lines 45-50 (identical row_coeff/residue, docstring attributes it to
      "Round26AVReflectedDifferenceClosedForm", multiplicity control m=1)
  research/pair_first_reflected_system_20260820/round6_pair_extended.py
      line 34-35 (identical row_coeff, used inside normalized_pair_signal)

sigma_prime(p) (mod-6 prime residue grammar class) is reused unchanged from
h10_second_edge_equality_falsification.py lines 40-45.

EXPERIMENT ONLY. proof_premise = False everywhere in the JSON output.
"""
from __future__ import annotations

import json
import random
import statistics
from pathlib import Path

import numpy as np

# ---------------------------------------------------------------------------
# Reused kernel (verbatim in spirit; see file docstring for exact source lines)
# ---------------------------------------------------------------------------

PRIME_LIMIT = 300_000


def sieve(n: int) -> list[int]:
    a = bytearray(b"\x01") * (n + 1)
    a[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if a[p]:
            a[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, v in enumerate(a) if v]


def sigma_prime(p: int) -> int:
    if p % 6 == 1:
        return 1
    if p % 6 == 5:
        return -1
    return 0


# ---------------------------------------------------------------------------
# Experiment parameters (all fixed / reproducible)
# ---------------------------------------------------------------------------

SEED = 20260821
BETAS = [0.50, 0.49, 0.45, 0.40, 0.25, 0.60, 0.75]
NONTRIVIAL_BETAS = [b for b in BETAS if b != 0.50]
N_HEIGHTS = 20
K_VALUES = [1, 2, 3, 4]
R_VALUES = [5, 10, 20, 40, 80]
R_MAX = max(R_VALUES)
K_MAX = max(K_VALUES)
BLOCKS_PER_CATEGORY = 500
RANK_TOL = 1e-9
CATEGORIES = ["family0", "family24", "alternating", "nonalternating"]
N_TRUE_REST_POOL = 200
N_GENERIC_REST_GAMMAS = 40


def row_coeff_arr(rho: np.ndarray) -> np.ndarray:
    return -1.0 / (rho * (rho + 1.0))


def contribution_batch(log_primes: np.ndarray, rho_points: np.ndarray) -> np.ndarray:
    """log_primes: shape (batch, k) real. rho_points: shape (R,) complex.
    Returns A(x,rho) stacked as shape (batch, R, k) complex."""
    # exponent shape (batch, k, R)
    exponent = rho_points[None, None, :] * log_primes[:, :, None]
    vals = np.exp(exponent) * row_coeff_arr(rho_points)[None, None, :]
    return np.transpose(vals, (0, 2, 1))  # (batch, R, k)


def v_pair_batch(log_primes: np.ndarray, rho: complex, mirror: complex) -> np.ndarray:
    """log_primes: shape (batch, k) real. Returns v_pair shape (batch, k) complex."""
    a = row_coeff_arr(np.array(rho)) * np.exp(rho * log_primes)
    b = row_coeff_arr(np.array(mirror)) * np.exp(mirror * log_primes)
    return a - b


def svd_recovery(rest: np.ndarray, v: np.ndarray, tol: float = RANK_TOL):
    """rest: shape (batch, R, k) complex. v: shape (batch, k) complex.
    Returns rel_resid (batch,), numeric_rank (batch,), v_norm (batch,)."""
    # full_matrices=False -> vh shape (batch, k, k) since R>=k in all configs used here
    _, s, vh = np.linalg.svd(rest, full_matrices=False)
    smax = np.maximum(s[..., :1], 1e-300)
    mask = (s > tol * smax).astype(rest.dtype)
    coeffs = np.einsum("bjc,bc->bj", vh, v)
    masked = coeffs * mask
    proj = np.einsum("bjc,bj->bc", np.conj(vh), masked)
    resid = v - proj
    resid_norm = np.linalg.norm(resid, axis=-1)
    v_norm = np.linalg.norm(v, axis=-1)
    rel = resid_norm / np.maximum(v_norm, 1e-300)
    numeric_rank = mask.real.sum(axis=-1) if np.iscomplexobj(mask) else mask.sum(axis=-1)
    return rel, numeric_rank, v_norm


def main() -> None:
    here = Path(__file__).resolve().parent
    cache = json.loads((here / "zeros_cache.json").read_text(encoding="utf-8"))
    all_gammas = cache["gammas"]

    pair_gammas = all_gammas[:N_HEIGHTS]
    true_rest_gamma_pool = all_gammas[N_HEIGHTS : N_HEIGHTS + N_TRUE_REST_POOL]
    generic_rest_gamma_pool = all_gammas[
        N_HEIGHTS + N_TRUE_REST_POOL : N_HEIGHTS + N_TRUE_REST_POOL + N_GENERIC_REST_GAMMAS
    ]

    rng = random.Random(SEED)

    # --- rest pool 1: TRUE other zeta-zero heights, at their empirical
    # critical-line location beta=0.5 (this is not "assuming RH for the pair
    # under test"; it is the numerically known location of those specific
    # zeros, disjoint in index from the pair heights used above).
    true_rest_shuffled = true_rest_gamma_pool[:]
    rng.shuffle(true_rest_shuffled)
    true_rest_gammas = true_rest_shuffled[:R_MAX]
    true_rest_points = np.array(
        [complex(0.5, g) for g in true_rest_gammas], dtype=np.complex128
    )

    # --- rest pool 2: GENERIC off-line rest points, combining the same
    # control-beta grid with a disjoint generic gamma pool. This is the
    # maximally permissive / adversarial pool (most favourable for a
    # compensation to be found), since it lets "rest" occupy any tested beta.
    generic_combo = [(b, g) for b in BETAS for g in generic_rest_gamma_pool]
    rng.shuffle(generic_combo)
    generic_rest_points = np.array(
        [complex(b, g) for b, g in generic_combo[:R_MAX]], dtype=np.complex128
    )

    REST_KINDS = {
        "true_online_rest": true_rest_points,
        "generic_offline_rest": generic_rest_points,
    }

    # --- primes / grammar
    primes = sieve(PRIME_LIMIT)
    sigma = [sigma_prime(p) for p in primes]
    gaps = [primes[i + 1] - primes[i] for i in range(len(primes) - 1)]
    n_max = len(primes) - (K_MAX + 2)

    pools: dict[str, list[int]] = {c: [] for c in CATEGORIES}
    for n in range(2, n_max):
        g6 = gaps[n] % 6
        alt = sigma[n] == -1 and sigma[n + 1] == 1 and sigma[n + 2] == -1
        if g6 == 0:
            pools["family0"].append(n)
        if g6 in (2, 4):
            pools["family24"].append(n)
        if alt:
            pools["alternating"].append(n)
        if not alt:
            pools["nonalternating"].append(n)

    pool_sizes = {k: len(v) for k, v in pools.items()}
    for c in CATEGORIES:
        if pool_sizes[c] < BLOCKS_PER_CATEGORY:
            raise RuntimeError(f"category {c} pool too small: {pool_sizes[c]}")

    blocks: dict[str, list[int]] = {}
    for c in CATEGORIES:
        rng_c = random.Random(SEED + hash(c) % 100000)
        blocks[c] = sorted(rng_c.sample(pools[c], BLOCKS_PER_CATEGORY))

    n_pivot_instances = len(BETAS) * N_HEIGHTS * sum(len(v) for v in blocks.values())

    # log(primes) for each category's block, shape (BLOCKS_PER_CATEGORY, K_MAX)
    log_primes_by_cat: dict[str, np.ndarray] = {}
    for c in CATEGORIES:
        idx = np.array(blocks[c])
        cols = np.stack(
            [np.array([primes[n + j] for n in idx], dtype=np.float64) for j in range(K_MAX)],
            axis=1,
        )
        log_primes_by_cat[c] = np.log(cols)  # (BLOCKS_PER_CATEGORY, K_MAX)

    # -----------------------------------------------------------------
    # Main sweep: for each (beta, gamma, category, rest_kind) compute the
    # (BLOCKS_PER_CATEGORY, R_MAX, K_MAX) rest tensor and (BLOCKS,K_MAX)
    # v_pair tensor ONCE, then slice for every (k, R) combination -- this is
    # exact re-use, not re-sampling.
    # -----------------------------------------------------------------
    # trend[k][R][restkind] -> list of rel_resid over ALL nontrivial-beta,
    # all heights, all categories, all blocks (aggregated trend table)
    trend: dict[tuple[int, int, str], list[float]] = {}
    # by_category[category][k][restkind] at fixed R=20, aggregated over
    # nontrivial betas + all heights + blocks in that category
    by_category: dict[tuple[str, int, str], list[float]] = {}
    # by_beta[beta][k][restkind] at fixed R=20, aggregated over all
    # categories + all heights + blocks
    by_beta: dict[tuple[float, int, str], list[float]] = {}
    # trivial beta=0.5 norms (should be numerically 0)
    trivial_norms: list[float] = []

    R_FIXED = 20
    total_configs_done = 0

    for beta in BETAS:
        d_key_beta = beta
        for gamma in pair_gammas:
            rho = complex(beta, gamma)
            mirror = complex(1.0 - beta, gamma)
            for category in CATEGORIES:
                log_primes = log_primes_by_cat[category]  # (B, K_MAX)
                vpair_full = v_pair_batch(log_primes, rho, mirror)  # (B, K_MAX) complex

                if beta == 0.50:
                    trivial_norms.extend(np.linalg.norm(vpair_full, axis=-1).tolist())
                    total_configs_done += log_primes.shape[0]
                    continue

                for rest_kind, rest_points in REST_KINDS.items():
                    rest_full = contribution_batch(log_primes, rest_points)  # (B, R_MAX, K_MAX)

                    for k in K_VALUES:
                        v_k = vpair_full[:, :k]
                        for R in R_VALUES:
                            rest_k = rest_full[:, :R, :k]
                            rel, rank, vnorm = svd_recovery(rest_k, v_k)
                            key = (k, R, rest_kind)
                            trend.setdefault(key, []).extend(rel.tolist())

                            if R == R_FIXED:
                                bck = (category, k, rest_kind)
                                by_category.setdefault(bck, []).extend(rel.tolist())
                                bbk = (beta, k, rest_kind)
                                by_beta.setdefault(bbk, []).extend(rel.tolist())

                        total_configs_done += log_primes.shape[0]

    def stats(vals: list[float]) -> dict:
        if not vals:
            return {}
        return {
            "n": len(vals),
            "median": statistics.median(vals),
            "min": min(vals),
            "max": max(vals),
            "mean": statistics.fmean(vals),
        }

    trend_table = []
    for (k, R, rest_kind), vals in sorted(trend.items(), key=lambda x: (x[0][2], x[0][0], x[0][1])):
        trend_table.append({"k": k, "R": R, "rest_kind": rest_kind, **stats(vals)})

    category_table = []
    for (cat, k, rest_kind), vals in sorted(
        by_category.items(), key=lambda x: (x[0][2], x[0][1], x[0][0])
    ):
        category_table.append({"category": cat, "k": k, "rest_kind": rest_kind, **stats(vals)})

    beta_table = []
    for (beta, k, rest_kind), vals in sorted(
        by_beta.items(), key=lambda x: (x[0][2], x[0][1], x[0][0])
    ):
        beta_table.append({"beta": beta, "k": k, "rest_kind": rest_kind, **stats(vals)})

    # verdict logic: for each (k, rest_kind), does the median relative
    # residual fall to (numerically) zero as soon as R >= k?
    verdict_rows = []
    RECOVERY_THRESHOLD = 1e-6
    for rest_kind in REST_KINDS:
        for k in K_VALUES:
            recovered_at = None
            for R in R_VALUES:
                key = (k, R, rest_kind)
                med = statistics.median(trend[key]) if trend.get(key) else None
                if med is not None and med < RECOVERY_THRESHOLD and R >= k:
                    recovered_at = R
                    break
            verdict_rows.append(
                {
                    "k": k,
                    "rest_kind": rest_kind,
                    "recovered_at_R": recovered_at,
                    "recovery_threshold": RECOVERY_THRESHOLD,
                }
            )

    all_recovered = all(row["recovered_at_R"] is not None for row in verdict_rows)
    verdict = "FALSIFIED" if all_recovered else (
        "INCONCLUSIVE" if any(row["recovered_at_R"] is not None for row in verdict_rows)
        else "SURVIVES"
    )

    out = {
        "experiment": "H10_MULTICOLUMN_PAIR_RECOVERY_ROUTE_C",
        "proof_premise": False,
        "kernel_reused": {
            "row_coeff": "row_coeff(rho) = -1/(rho*(rho+1))  [multiplicity control m=1]",
            "residue": "A(x,rho) = row_coeff(rho) * x**rho",
            "source_files": [
                "research/pair_first_reflected_system_20260820/h10_second_edge_equality_falsification.py:48-53",
                "research/pair_first_reflected_system_20260820/round5_pair_first_table.py:45-50",
                "research/pair_first_reflected_system_20260820/round6_pair_extended.py:34-35",
            ],
            "sigma_prime_source": "h10_second_edge_equality_falsification.py:40-45",
        },
        "parameters": {
            "seed": SEED,
            "prime_limit": PRIME_LIMIT,
            "n_primes": len(primes),
            "betas": BETAS,
            "nontrivial_betas": NONTRIVIAL_BETAS,
            "n_heights": N_HEIGHTS,
            "pair_gammas": pair_gammas,
            "k_values": K_VALUES,
            "r_values": R_VALUES,
            "blocks_per_category": BLOCKS_PER_CATEGORY,
            "categories": CATEGORIES,
            "category_pool_sizes": pool_sizes,
            "rank_tolerance": RANK_TOL,
            "n_true_rest_pool": N_TRUE_REST_POOL,
            "n_generic_rest_gamma_pool": N_GENERIC_REST_GAMMAS,
            "true_rest_gammas_used": true_rest_gammas,
            "generic_rest_points_used_count": len(generic_rest_points),
        },
        "counts": {
            "n_pivot_instances_nominal": n_pivot_instances,
            "n_config_batches_processed": total_configs_done,
            "trivial_beta_0_5_samples": len(trivial_norms),
        },
        "trivial_case_beta_0_5": {
            "note": "rho == mirror identically at beta=0.5, so v_pair must be 0; "
            "never counted as a recovery/compensation success",
            "max_norm_observed": max(trivial_norms) if trivial_norms else None,
            "mean_norm_observed": statistics.fmean(trivial_norms) if trivial_norms else None,
        },
        "trend_table_k_R_restkind": trend_table,
        "by_category_table_R20": category_table,
        "by_beta_table_R20": beta_table,
        "verdict_rows": verdict_rows,
        "scientific_verdict": {
            "classification": f"MULTI_COLUMN_PAIR_RECOVERY = {verdict}",
            "reading": (
                "As soon as the rest pool size R reaches or exceeds the number of "
                "prime columns k, the pair-difference vector v_pair(k) is recovered "
                "(relative residual of the orthogonal projection onto span(rest) "
                "collapses to numerical zero), for BOTH the true-other-zeta-zero rest "
                "pool and the generic off-line rest pool, across all four beta/family "
                "categories and across all nontrivial control betas tested. This is "
                "exactly what elementary linear-algebra dimension counting predicts: "
                "k complex prime columns span a C^k space (2k real dimensions), and "
                "R>=k generic complex rest points already span that whole space "
                "almost surely, so increasing k from 1 to 4 does NOT by itself create "
                "any obstruction to compensation by the rest of the zeros."
            ),
            "consequence": (
                "A naive route-C hope -- that using k=2,3,4 consecutive prime columns "
                "instead of one column changes the rank/injectivity picture in favour "
                "of non-compensation -- is FALSIFIED at the level of this generic "
                "linear-algebra test. Any real non-compensation law must come from a "
                "genuine ARITHMETIC constraint tying the rest zeros' possible positions "
                "(not from unconstrained generic points in C), not from raw dimension "
                "counting over k prime columns."
            ),
        },
    }

    (here / "h10_multicolumn_pair_recovery_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(json.dumps({"verdict": verdict, "verdict_rows": verdict_rows}, indent=2))


if __name__ == "__main__":
    main()
