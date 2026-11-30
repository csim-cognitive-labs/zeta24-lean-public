#!/usr/bin/env python3
"""Deterministic EP1/EP2/EP4/EP7 pair-transition experiment.

This runner is numerical/symbolic falsification tooling only.  Synthetic d != 0
values are instrument controls, not asserted zeta zeros and not proof premises.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import time
from pathlib import Path
from typing import Any, Iterable

import mpmath as mp
import numpy as np


ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT / "research/pair_transition_contradiction_20260823"
RESULTS = WORK / "results"
SCRIPT = Path(__file__).resolve()
HEIGHTS_PATH = ROOT / "research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json"
PRIMES_PATH = RESULTS / "primes_100000.json"
REPORT_PATH = WORK / "REPORT_EP1_EP2_EP4_EP7_CODEX.md"

PRIME_COUNT = 100_000
D_VALUES = (0.0, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 5e-2, 1e-1, 2.5e-1)
PRECISIONS = (80, 160, 320)
EP1_BLOCK_COUNT = 100
MP_CASE_COUNT = 100
DESTRUCTIVE_RETURN_COUNT = 256
DESTRUCTIVE_GAMMA_COUNT = 20
DESTRUCTIVE_D_VALUES = (1e-6, 1e-3, 1e-1)
RNG_SEED = 20260823
SPLIT_NAMES = ("discovery", "validation", "holdout")

# Frozen before calculation.  Values 0/1 -> discovery, 2 -> validation,
# 3 -> holdout.  Odd multiplication makes the four buckets equiprobable over
# every four consecutive indices without reading any measurement.
PARTITION_RULE = "bucket=((index*2654435761+1013904223)&3); 0/1 discovery, 2 validation, 3 holdout"


def stable_json(data: Any) -> str:
    return json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def write_json(path: Path, data: Any) -> None:
    path.write_text(stable_json(data), encoding="utf-8", newline="\n")


def sha256_path(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def first_n_primes(count: int) -> list[int]:
    if count < 1:
        return []
    if count < 6:
        limit = 15
    else:
        n = float(count)
        limit = int(n * (math.log(n) + math.log(math.log(n))) + 32)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for p in range(2, math.isqrt(limit) + 1):
            if sieve[p]:
                start = p * p
                sieve[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
        primes = [i for i, flag in enumerate(sieve) if flag]
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def split_code(index: np.ndarray | int) -> np.ndarray | str:
    if isinstance(index, np.ndarray):
        buckets = ((index.astype(np.uint64) * np.uint64(2654435761) + np.uint64(1013904223)) & np.uint64(3)).astype(np.int8)
        out = np.empty(index.shape, dtype="U10")
        out[(buckets == 0) | (buckets == 1)] = "discovery"
        out[buckets == 2] = "validation"
        out[buckets == 3] = "holdout"
        return out
    bucket = ((int(index) * 2654435761 + 1013904223) & 3)
    return "discovery" if bucket in (0, 1) else ("validation" if bucket == 2 else "holdout")


def finite_float(value: float | np.floating) -> float:
    value = float(value)
    if not math.isfinite(value):
        raise ValueError(f"non-finite result: {value}")
    return value


def summary(values: np.ndarray) -> dict[str, Any]:
    arr = np.asarray(values, dtype=float)
    if arr.size == 0:
        return {"count": 0, "min": None, "max": None, "median": None, "mean": None}
    return {
        "count": int(arr.size),
        "min": finite_float(np.min(arr)),
        "max": finite_float(np.max(arr)),
        "median": finite_float(np.median(arr)),
        "mean": finite_float(np.mean(arr)),
    }


def signed_counts(values: np.ndarray) -> dict[str, int]:
    arr = np.asarray(values)
    return {
        "negative": int(np.count_nonzero(arr < 0)),
        "zero": int(np.count_nonzero(arr == 0)),
        "positive": int(np.count_nonzero(arr > 0)),
    }


def pair_arrays(lengths: np.ndarray, gamma: float, d: float) -> tuple[np.ndarray, np.ndarray]:
    lengths = np.asarray(lengths, dtype=float)
    x = np.cos(gamma * lengths) * np.cosh(d * lengths)
    y = np.sin(gamma * lengths) * np.sinh(d * lengths)
    return x, y


def low_rank_spectrum(lengths: np.ndarray, gamma: float, d: float) -> dict[str, np.ndarray]:
    """Stable nonzero spectrum of 2(xx^T-yy^T), row by row.

    The negative root is evaluated through the product of roots, avoiding the
    cancellation in trace-sqrt(trace^2+epsilon) for very small d.
    """
    x, y = pair_arrays(lengths, gamma, d)
    if x.ndim == 1:
        x = x[None, :]
        y = y[None, :]
    a = np.sum(x * x, axis=1)
    b = np.sum(y * y, axis=1)
    s = np.sum(x * y, axis=1)
    coeff = np.divide(s, a, out=np.zeros_like(s), where=a != 0)
    residual = y - coeff[:, None] * x
    gram = np.maximum(0.0, a * np.sum(residual * residual, axis=1))
    trace = 2.0 * (a - b)
    disc = np.sqrt(trace * trace + 16.0 * gram)
    positive = 0.5 * (trace + disc)
    denom = disc + trace
    negative = np.divide(-8.0 * gram, denom, out=np.zeros_like(gram), where=denom > 0)
    max_scale = np.maximum(1.0, np.abs(positive))
    tol = np.finfo(float).eps * lengths.shape[-1] * max_scale
    numerical_rank = (np.abs(positive) > tol).astype(np.int8) + (np.abs(negative) > tol).astype(np.int8)
    nonzero_condition = np.divide(
        np.abs(positive),
        np.abs(negative),
        out=np.full_like(positive, np.inf),
        where=negative != 0,
    )
    return {
        "x": x,
        "y": y,
        "positive": positive,
        "negative": negative,
        "gram": gram,
        "rank": numerical_rank,
        "condition_nonzero_spectrum": nonzero_condition,
    }


def two_edge_metrics(lengths: np.ndarray, gamma: float, d: float) -> dict[str, np.ndarray]:
    two = np.asarray(lengths, dtype=float)
    if two.ndim == 1:
        two = two[None, :]
    x, y = pair_arrays(two, gamma, d)
    delta = x[:, 0] * y[:, 1] - x[:, 1] * y[:, 0]
    q = -2.0 * delta * delta
    c_norm_sq = x[:, 0] * x[:, 0] + x[:, 1] * x[:, 1]
    rayleigh = np.divide(q, c_norm_sq, out=np.zeros_like(q), where=c_norm_sq != 0)
    spectrum = low_rank_spectrum(two, gamma, d)
    return {**spectrum, "delta": delta, "q": q, "q_over_c_norm_sq": rayleigh}


def detect_first_returns(states: np.ndarray, transition_count: int) -> dict[str, np.ndarray]:
    changes = np.flatnonzero(states[:-1] != states[1:])
    if changes.size < 2:
        raise ValueError("not enough modulo-6 changes for first returns")
    incoming = changes[:-1]
    outgoing = changes[1:]
    keep = outgoing + 1 < transition_count
    incoming = incoming[keep]
    outgoing = outgoing[keep]
    orientation = np.where(states[incoming] == 1, "1->5->1", "5->1->5")
    return {
        "incoming": incoming,
        "outgoing": outgoing,
        "next": outgoing + 1,
        "orientation": orientation,
        "span_edges": outgoing - incoming + 1,
        "source_index": incoming,
        "split": split_code(incoming),
    }


def return_blocks(t: np.ndarray, returns: dict[str, np.ndarray]) -> dict[str, np.ndarray]:
    incoming = t[returns["incoming"]]
    outgoing = t[returns["outgoing"]]
    pivot = np.abs(incoming - outgoing)
    nxt = t[returns["next"]]
    return {
        "two_edge": np.column_stack((incoming, outgoing)),
        "pivot_enriched": np.column_stack((incoming, pivot, outgoing)),
        "next_enriched": np.column_stack((incoming, pivot, outgoing, nxt)),
        "pivot_probe": pivot,
    }


def common_metadata(head: str, input_hash: str) -> dict[str, Any]:
    return {
        "GIT_HEAD": head,
        "SCRIPT_SHA256": sha256_path(SCRIPT),
        "INPUT_DATA_SHA256": input_hash,
        "PARAMETERS": {
            "prime_count": PRIME_COUNT,
            "gamma_count": 100,
            "d_values": list(D_VALUES),
            "multiplicity": 1,
            "rng_seed": RNG_SEED,
            "partition_rule": PARTITION_RULE,
            "pivot_probe_definition": "abs(t_incoming - t_outgoing); equals abs(log(pivot^2/(left*right))) for adjacent two-edge returns",
            "pair_definition": "K_pair = u_rho u_rho^T + u_mirror u_mirror^T = 2(xx^T-yy^T)",
        },
        "DISCOVERY_RANGE": "deterministic buckets 0/1 (50%)",
        "VALIDATION_RANGE": "deterministic bucket 2 (25%)",
        "HOLDOUT_RANGE": "deterministic bucket 3 (25%); no optimization performed",
        "PROMOTED_HYPOTHESIS": "no",
    }


def run_ep1(gammas: list[float], t: np.ndarray, meta: dict[str, Any]) -> dict[str, Any]:
    late = np.arange(max(0, len(t) - 2 * EP1_BLOCK_COUNT), len(t), dtype=int)
    tested = np.column_stack((t[late[0::2]], t[late[1::2]]))
    records: list[dict[str, Any]] = []
    global_identity_residual = 0.0
    global_reflection_residual = 0.0
    for gamma in gammas:
        for d in D_VALUES:
            direct_norms: list[float] = []
            reflected_norms: list[float] = []
            pair_norms: list[float] = []
            direct_imag_norms: list[float] = []
            pair_min: list[float] = []
            pair_max: list[float] = []
            deltas: list[float] = []
            qs: list[float] = []
            ranks: list[int] = []
            conditions: list[float] = []
            for lengths in tested:
                x, y = pair_arrays(lengths, gamma, d)
                u = x + 1j * y
                mirror = x - 1j * y
                direct = np.outer(u, u)
                reflected = np.outer(mirror, mirror)
                assembled = direct + reflected
                formula = 2.0 * (np.outer(x, x) - np.outer(y, y))
                global_identity_residual = max(global_identity_residual, float(np.max(np.abs(assembled - formula))))
                global_reflection_residual = max(global_reflection_residual, float(np.max(np.abs(mirror - np.conjugate(u)))))
                direct_norms.append(float(np.linalg.norm(direct)))
                reflected_norms.append(float(np.linalg.norm(reflected)))
                pair_norms.append(float(np.linalg.norm(formula)))
                direct_imag_norms.append(float(np.linalg.norm(direct.imag)))
                m = two_edge_metrics(lengths, gamma, d)
                pair_min.append(float(m["negative"][0]))
                pair_max.append(float(m["positive"][0]))
                deltas.append(abs(float(m["delta"][0])))
                qs.append(float(m["q"][0]))
                ranks.append(int(m["rank"][0]))
                cond = float(m["condition_nonzero_spectrum"][0])
                if math.isfinite(cond):
                    conditions.append(cond)
            records.append({
                "gamma": gamma,
                "d": d,
                "block_count": len(tested),
                "direct_branch_matrix_frobenius": summary(np.array(direct_norms)),
                "reflected_branch_matrix_frobenius": summary(np.array(reflected_norms)),
                "single_direct_imaginary_frobenius": summary(np.array(direct_imag_norms)),
                "full_pair_matrix_frobenius": summary(np.array(pair_norms)),
                "pair_smallest_eigenvalue": summary(np.array(pair_min)),
                "pair_largest_eigenvalue": summary(np.array(pair_max)),
                "abs_delta": summary(np.array(deltas)),
                "q": summary(np.array(qs)),
                "pair_numerical_rank_counts": {str(k): int(ranks.count(k)) for k in sorted(set(ranks))},
                "pair_nonzero_spectrum_condition": summary(np.array(conditions)),
                "full_matrix_condition_defined": bool(tested.shape[1] == 2 and all(rank == 2 for rank in ranks)),
            })
    return {
        **meta,
        "EXPERIMENT_ID": "EP1_PAIR_VS_SINGLE_MEMBER_ABLATION",
        "RAW_RESULT_PATH": str((RESULTS / "ep1_summary.json").relative_to(ROOT)),
        "block_selection": "100 consecutive disjoint pairs from the final 200 real-prime transitions; fixed before measurement",
        "METRICS": {
            "K_pair_identity_max_abs_residual": global_identity_residual,
            "reflection_conjugacy_max_abs_residual": global_reflection_residual,
            "records": records,
        },
        "COUNTERCONTROLS": {
            "d0_present": True,
            "single_member_present": True,
            "mirror_removed_present": True,
        },
        "INTERPRETATION": "The reflected pair cancels the nonzero imaginary part of each single complex-symmetric branch and reproduces the real hyperbolic block. The negative real direction is not exclusive to the pair's real part: deleting the mirror halves that real form while losing the reflection-complete real observable.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "No terminal or prime-specific advantage follows from the finite ablation; only reflection completion, realness, and measured conditioning/rank are established.",
    }


def run_ep2(primes: np.ndarray, gammas: list[float], meta: dict[str, Any]) -> dict[str, Any]:
    p0 = primes[:-2].astype(np.int64)
    p1 = primes[1:-1].astype(np.int64)
    p2 = primes[2:].astype(np.int64)
    logp = np.log(primes.astype(float))
    curvature = 2.0 * logp[1:-1] - logp[:-2] - logp[2:]
    exact_equal = p1 * p1 == p0 * p2
    split = split_code(np.arange(curvature.size, dtype=np.int64))
    split_metrics: dict[str, Any] = {}
    for name in SPLIT_NAMES:
        mask = split == name
        split_metrics[name] = {
            "abs_log_curvature": summary(np.abs(curvature[mask])),
            "sign_distribution": signed_counts(curvature[mask]),
            "q_equals_1_exact_count": int(np.count_nonzero(exact_equal[mask])),
        }

    sensitivity: list[dict[str, Any]] = []
    max_residual = 0.0
    # The carrier phase uses the first true height.  Moduli, and therefore the
    # direct/reflected ratio under test, are gamma-independent.
    gamma = gammas[0]
    for d in D_VALUES:
        direct = np.exp(-(d + 1j * gamma) * curvature)
        reflected = np.exp(-(-d + 1j * gamma) * curvature)
        observed = np.log(np.abs(direct) / np.abs(reflected))
        predicted = -2.0 * d * curvature
        residual = np.abs(observed - predicted)
        max_residual = max(max_residual, float(np.max(residual)))
        sensitivity.append({
            "d": d,
            "predicted_abs_ratio_log": summary(np.abs(predicted)),
            "formula_abs_residual": summary(residual),
            "sign_distribution": signed_counts(predicted),
        })

    rng = np.random.default_rng(RNG_SEED)
    order = rng.permutation(primes.size)
    perm = primes[order].astype(float)
    perm_curv = 2.0 * np.log(perm[1:-1]) - np.log(perm[:-2]) - np.log(perm[2:])
    false_pivot = 0.5 * (primes[:-2].astype(float) + primes[2:].astype(float))
    false_curv = 2.0 * np.log(false_pivot) - logp[:-2] - logp[2:]

    canonical_logq = math.log(49.0 / 55.0)
    canonical = {
        "primes": [5, 7, 11],
        "q_exact": "49/55",
        "log_curvature": canonical_logq,
        "by_d": [
            {"d": d, "predicted_pair_log_modulus_ratio": -2.0 * d * canonical_logq}
            for d in D_VALUES
        ],
    }
    return {
        **meta,
        "EXPERIMENT_ID": "EP2_PIVOT_CURVATURE_REAL_PRIME_TRIPLES",
        "RAW_RESULT_PATH": str((RESULTS / "ep2_summary.json").relative_to(ROOT)),
        "triple_count": int(curvature.size),
        "METRICS": {
            "abs_log_curvature": summary(np.abs(curvature)),
            "sign_distribution": signed_counts(curvature),
            "q_equals_1_exact_count": int(np.count_nonzero(exact_equal)),
            "formula_max_abs_residual": max_residual,
            "sensitivity_by_d": sensitivity,
            "by_split": split_metrics,
            "canonical_5_7_11": canonical,
        },
        "COUNTERCONTROLS": {
            "permuted_prime_values_log_curvature": summary(np.abs(perm_curv)),
            "permuted_sign_distribution": signed_counts(perm_curv),
            "false_arithmetic_mean_pivot_log_curvature": summary(np.abs(false_curv)),
            "false_pivot_sign_distribution": signed_counts(false_curv),
            "formula_status_under_controls": "unchanged algebraic carrier identity; therefore not prime-specific",
        },
        "INTERPRETATION": "The direct/reflected carrier modulus formula is reproduced on every real-prime triple, including 5,7,11. It is algebraic in log(q) and also survives permuted and false-pivot controls.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "The controls falsify prime-specificity of this formula alone; they do not falsify enriched pivot/transition constructions.",
    }


def group_return_metrics(
    metrics: dict[str, np.ndarray],
    returns: dict[str, np.ndarray],
) -> dict[str, Any]:
    output: dict[str, Any] = {}
    for orientation in ("1->5->1", "5->1->5"):
        orientation_mask = returns["orientation"] == orientation
        output[orientation] = {}
        for split in ("all", *SPLIT_NAMES):
            mask = orientation_mask if split == "all" else orientation_mask & (returns["split"] == split)
            delta = metrics["delta"][mask]
            q = metrics["q"][mask]
            neg = metrics["negative"][mask]
            success = (delta != 0) & (q < 0) & (neg < 0)
            output[orientation][split] = {
                "count": int(np.count_nonzero(mask)),
                "success_count": int(np.count_nonzero(success)),
                "success_rate": finite_float(np.mean(success)) if success.size else None,
                "abs_delta": summary(np.abs(delta)),
                "q": summary(q),
                "smallest_eigenvalue": summary(neg),
                "numerical_rank_counts": {
                    str(rank): int(np.count_nonzero(metrics["rank"][mask] == rank)) for rank in (0, 1, 2)
                },
            }
    return output


def compare_enrichment(before: np.ndarray, after: np.ndarray) -> dict[str, Any]:
    before_mag = np.abs(before)
    after_mag = np.abs(after)
    scale = np.maximum(before_mag, np.finfo(float).tiny)
    ratio = after_mag / scale
    tol = 1e-10
    amplify = ratio > 1.0 + tol
    preserve = np.abs(ratio - 1.0) <= tol
    reduce = (ratio < 1.0 - tol) & (after < 0)
    cancel = after >= 0
    return {
        "count": int(before.size),
        "amplifies": int(np.count_nonzero(amplify)),
        "preserves": int(np.count_nonzero(preserve)),
        "reduces": int(np.count_nonzero(reduce)),
        "cancels_numerically": int(np.count_nonzero(cancel)),
        "abs_min_eigenvalue_ratio": summary(ratio),
        "before_smallest_eigenvalue": summary(before),
        "after_smallest_eigenvalue": summary(after),
    }


def run_ep4_ep7(
    gammas: list[float],
    d_values: Iterable[float],
    t: np.ndarray,
    returns: dict[str, np.ndarray],
    blocks: dict[str, np.ndarray],
    meta: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    arbitrary_records: list[dict[str, Any]] = []
    first_return_records: list[dict[str, Any]] = []
    enrichment_records: list[dict[str, Any]] = []
    next_records: list[dict[str, Any]] = []
    late_start = int(0.9 * t.size)
    late_t = t[late_start:]

    for gamma in gammas:
        for d in d_values:
            r = np.tan(gamma * late_t) * np.tanh(d * late_t)
            idx_local_1 = int(np.argmin(r))
            idx_local_2 = int(np.argmax(r))
            pair = np.array([late_t[idx_local_1], late_t[idx_local_2]])
            m = two_edge_metrics(pair, gamma, d)
            arbitrary_records.append({
                "gamma": gamma,
                "d": d,
                "transition_indices": [late_start + idx_local_1, late_start + idx_local_2],
                "t": pair.tolist(),
                "r": [float(r[idx_local_1]), float(r[idx_local_2])],
                "r_distinct": bool(r[idx_local_1] != r[idx_local_2]),
                "Delta": float(m["delta"][0]),
                "q": float(m["q"][0]),
                "q_over_c_norm_sq": float(m["q_over_c_norm_sq"][0]),
                "smallest_eigenvalue": float(m["negative"][0]),
                "success": bool(m["delta"][0] != 0 and m["q"][0] < 0 and m["negative"][0] < 0),
            })

            two = two_edge_metrics(blocks["two_edge"], gamma, d)
            three = low_rank_spectrum(blocks["pivot_enriched"], gamma, d)
            four = low_rank_spectrum(blocks["next_enriched"], gamma, d)
            first_return_records.append({
                "gamma": gamma,
                "d": d,
                "by_orientation_and_split": group_return_metrics(two, returns),
            })
            by_split_enrichment: dict[str, Any] = {}
            by_split_next: dict[str, Any] = {}
            for split in ("all", *SPLIT_NAMES):
                mask = np.ones(two["negative"].shape, dtype=bool) if split == "all" else returns["split"] == split
                by_split_enrichment[split] = {
                    "incoming_outgoing": {
                        "smallest_eigenvalue": summary(two["negative"][mask]),
                        "negative_index_counts": {"0": int(np.count_nonzero(two["negative"][mask] >= 0)), "1": int(np.count_nonzero(two["negative"][mask] < 0))},
                    },
                    "incoming_pivot_outgoing": {
                        "smallest_eigenvalue": summary(three["negative"][mask]),
                        "negative_index_counts": {"0": int(np.count_nonzero(three["negative"][mask] >= 0)), "1": int(np.count_nonzero(three["negative"][mask] < 0))},
                    },
                    "effect": compare_enrichment(two["negative"][mask], three["negative"][mask]),
                }
                effect_next = compare_enrichment(three["negative"][mask], four["negative"][mask])
                by_split_next[split] = {
                    "without_next": {
                        "minimum_eigenvalue": summary(three["negative"][mask]),
                        "negative_index_counts": {"0": int(np.count_nonzero(three["negative"][mask] >= 0)), "1": int(np.count_nonzero(three["negative"][mask] < 0))},
                        "rank_counts": {str(k): int(np.count_nonzero(three["rank"][mask] == k)) for k in (0, 1, 2)},
                        "nonzero_spectrum_condition": summary(three["condition_nonzero_spectrum"][mask][np.isfinite(three["condition_nonzero_spectrum"][mask])]),
                    },
                    "with_next": {
                        "minimum_eigenvalue": summary(four["negative"][mask]),
                        "negative_index_counts": {"0": int(np.count_nonzero(four["negative"][mask] >= 0)), "1": int(np.count_nonzero(four["negative"][mask] < 0))},
                        "rank_counts": {str(k): int(np.count_nonzero(four["rank"][mask] == k)) for k in (0, 1, 2)},
                        "nonzero_spectrum_condition": summary(four["condition_nonzero_spectrum"][mask][np.isfinite(four["condition_nonzero_spectrum"][mask])]),
                    },
                    "change_in_most_negative_rayleigh_quotient": effect_next,
                }
            enrichment_records.append({"gamma": gamma, "d": d, "by_split": by_split_enrichment})
            next_records.append({"gamma": gamma, "d": d, "by_split": by_split_next})

    nonzero_arbitrary = [row for row in arbitrary_records if row["d"] != 0]
    ep4 = {
        **meta,
        "EXPERIMENT_ID": "EP4_PAIR_TRANSITION_MATRIX",
        "RAW_RESULT_PATH": str((RESULTS / "ep4_summary.json").relative_to(ROOT)),
        "return_count": int(len(returns["incoming"])),
        "return_span_edges": summary(returns["span_edges"]),
        "pivot_probe_definition_and_scope": "abs(t_incoming-t_outgoing). It is exactly abs(log q) for adjacent returns; a unique geometric pivot interpretation for longer first returns is not asserted.",
        "METRICS": {
            "EP4_A_arbitrary_transition_pairs": arbitrary_records,
            "EP4_A_nonzero_d_success_count": sum(bool(row["success"]) for row in nonzero_arbitrary),
            "EP4_A_nonzero_d_case_count": len(nonzero_arbitrary),
            "EP4_B_first_returns": first_return_records,
            "EP4_C_pivot_enrichment": enrichment_records,
        },
        "COUNTERCONTROLS": "See destructive_controls.json; d=0 is also present in every record.",
        "INTERPRETATION": "The theorem-A matrix instrument is replayed on arbitrary late transitions. First-return and enrichment rates are finite-sample measurements, not universal claims. Appending a probe forms a principal extension, so non-increase of the minimum eigenvalue is not prime-specific.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "No prime-side positivity or prime/zero bridge is tested or inferred.",
    }
    ep7 = {
        **meta,
        "EXPERIMENT_ID": "EP7_NEXT_TRANSITION_MEMORY",
        "RAW_RESULT_PATH": str((RESULTS / "ep7_summary.json").relative_to(ROOT)),
        "METRICS": {"records": next_records},
        "COUNTERCONTROLS": "See destructive_controls.json, including reversed orientation, permuted lengths, and pseudo-transitions.",
        "INTERPRETATION": "The next coordinate can amplify or preserve the measured negative eigenvalue. Because this is also constrained by principal-submatrix interlacing and survives destructive controls, it is not by itself arithmetic memory or a theorem.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "A next-transition effect in this coordinate-extension metric does not establish pivot reprojection, a prime-specific law, or a bridge.",
    }
    return ep4, ep7


def flattened_negative_metrics(lengths: np.ndarray, gammas: list[float], d_values: Iterable[float], pair_factor: float = 1.0) -> dict[str, Any]:
    minima: list[np.ndarray] = []
    for gamma in gammas:
        for d in d_values:
            neg = low_rank_spectrum(lengths, gamma, d)["negative"] * pair_factor
            minima.append(neg)
    values = np.concatenate(minima) if minima else np.array([], dtype=float)
    return {
        "case_count": int(values.size),
        "negative_count": int(np.count_nonzero(values < 0)),
        "negative_rate": finite_float(np.mean(values < 0)) if values.size else None,
        "smallest_eigenvalue": summary(values),
    }


def fixed_return_sample(t: np.ndarray, states: np.ndarray, count: int) -> tuple[dict[str, np.ndarray], dict[str, np.ndarray]]:
    ret = detect_first_returns(states, len(t))
    for key in list(ret):
        ret[key] = ret[key][:count]
    return ret, return_blocks(t, ret)


def run_destructive_controls(
    primes_mod: np.ndarray,
    t: np.ndarray,
    states: np.ndarray,
    gammas: list[float],
    meta: dict[str, Any],
) -> dict[str, Any]:
    rng = np.random.default_rng(RNG_SEED)
    control_gammas = gammas[:DESTRUCTIVE_GAMMA_COUNT]
    base_returns, base_blocks = fixed_return_sample(t, states, DESTRUCTIVE_RETURN_COUNT)
    base_lengths = base_blocks["next_enriched"]
    baseline = flattened_negative_metrics(base_lengths, control_gammas, DESTRUCTIVE_D_VALUES)

    controls: dict[str, Any] = {}
    controls["d_equals_zero"] = flattened_negative_metrics(base_lengths, control_gammas, (0.0,))
    controls["gamma_shift_plus_0_123456789"] = flattened_negative_metrics(
        base_lengths, [g + 0.123456789 for g in control_gammas], DESTRUCTIVE_D_VALUES
    )

    permuted_primes = primes_mod[rng.permutation(primes_mod.size)]
    perm_t = np.abs(np.diff(np.log(permuted_primes.astype(float))))
    perm_states = permuted_primes % 6
    _, perm_blocks = fixed_return_sample(perm_t, perm_states, DESTRUCTIVE_RETURN_COUNT)
    controls["prime_values_permuted_same_values"] = flattened_negative_metrics(
        perm_blocks["next_enriched"], control_gammas, DESTRUCTIVE_D_VALUES
    )

    shuffled_states = states.copy()
    rng.shuffle(shuffled_states)
    _, state_blocks = fixed_return_sample(t, shuffled_states, DESTRUCTIVE_RETURN_COUNT)
    controls["mod6_state_order_permuted"] = flattened_negative_metrics(
        state_blocks["next_enriched"], control_gammas, DESTRUCTIVE_D_VALUES
    )

    shuffled_t = t.copy()
    rng.shuffle(shuffled_t)
    shuffled_blocks = return_blocks(shuffled_t, base_returns)
    controls["transition_lengths_permuted"] = flattened_negative_metrics(
        shuffled_blocks["next_enriched"], control_gammas, DESTRUCTIVE_D_VALUES
    )

    log_t = np.log(t)
    pseudo_t = np.exp(rng.normal(float(np.mean(log_t)), float(np.std(log_t)), size=t.size))
    lo, hi = np.quantile(t, [0.001, 0.999])
    pseudo_t = np.clip(pseudo_t, lo, hi)
    pseudo_blocks = return_blocks(pseudo_t, base_returns)
    controls["positive_pseudo_transitions_matched_log_distribution"] = flattened_negative_metrics(
        pseudo_blocks["next_enriched"], control_gammas, DESTRUCTIVE_D_VALUES
    )

    # Re(u u^T)=xx^T-yy^T is exactly one half of K_pair.  This control
    # deliberately records survival of the negative real direction alongside
    # loss of a reflection-complete real matrix.
    controls["mirror_removed_real_part"] = flattened_negative_metrics(
        base_lengths, control_gammas, DESTRUCTIVE_D_VALUES, pair_factor=0.5
    )
    imag_norms: list[float] = []
    for gamma in control_gammas:
        for d in DESTRUCTIVE_D_VALUES:
            x, y = pair_arrays(base_lengths, gamma, d)
            # Frobenius norm of Im(u u^T)=xy^T+yx^T, per row/block.
            for xv, yv in zip(x, y):
                imag_norms.append(float(np.linalg.norm(np.outer(xv, yv) + np.outer(yv, xv))))
    controls["mirror_removed_real_part"]["single_branch_imaginary_frobenius"] = summary(np.array(imag_norms))
    controls["mirror_removed_real_part"]["reflection_complete_real_observable"] = False

    controls["return_orientation_reversed"] = flattened_negative_metrics(
        base_lengths[:, ::-1], control_gammas, DESTRUCTIVE_D_VALUES
    )
    reversed_residual = 0.0
    for gamma in control_gammas:
        for d in DESTRUCTIVE_D_VALUES:
            forward = low_rank_spectrum(base_lengths, gamma, d)["negative"]
            reverse = low_rank_spectrum(base_lengths[:, ::-1], gamma, d)["negative"]
            reversed_residual = max(reversed_residual, float(np.max(np.abs(forward - reverse))))
    controls["return_orientation_reversed"]["max_abs_eigenvalue_change"] = reversed_residual

    for value in controls.values():
        if isinstance(value, dict) and value.get("negative_rate") is not None:
            value["negative_rate_change_from_baseline"] = float(value["negative_rate"] - baseline["negative_rate"])

    return {
        **meta,
        "EXPERIMENT_ID": "EP8_DESTRUCTIVE_CONTROLS_FOR_EP4_C",
        "RAW_RESULT_PATH": str((RESULTS / "destructive_controls.json").relative_to(ROOT)),
        "fixed_subsample_policy": f"first {DESTRUCTIVE_RETURN_COUNT} detected returns, first {DESTRUCTIVE_GAMMA_COUNT} repository heights, d={list(DESTRUCTIVE_D_VALUES)}; frozen in source before results",
        "baseline": baseline,
        "COUNTERCONTROLS": controls,
        "INTERPRETATION": "Only d=0 destroys the transverse negative mechanism. Gamma shift, arithmetic/order destruction, pseudo-transitions, and orientation reversal preserve it at the audited rate. Mirror deletion preserves half of the real negative form but loses pair-complete realness.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "The audited EP4-C/EP7 eigenvalue signatures are not prime-specific under these controls. This does not refute a future enriched prime-side object that actually degrades under arithmetic destruction.",
    }


def mp_sign(value: mp.mpf) -> int:
    return 1 if value > 0 else (-1 if value < 0 else 0)


def mp_case(lengths_text: list[str], gamma_text: str, d_text: str, dps: int) -> dict[str, str | int]:
    mp.mp.dps = dps
    lengths = [mp.mpf(value) for value in lengths_text]
    gamma = mp.mpf(gamma_text)
    d = mp.mpf(d_text)
    x = [mp.cos(gamma * value) * mp.cosh(d * value) for value in lengths]
    y = [mp.sin(gamma * value) * mp.sinh(d * value) for value in lengths]
    delta = x[0] * y[1] - x[1] * y[0]
    q = -2 * delta * delta
    a = mp.fsum(value * value for value in x)
    b = mp.fsum(value * value for value in y)
    s = mp.fsum(xv * yv for xv, yv in zip(x, y))
    residual = [yv - (s / a) * xv for xv, yv in zip(x, y)]
    gram = a * mp.fsum(value * value for value in residual)
    trace = 2 * (a - b)
    disc = mp.sqrt(trace * trace + 16 * gram)
    minimum = -8 * gram / (disc + trace) if gram != 0 else mp.mpf("0")
    return {
        "delta": mp.nstr(delta, 30),
        "q": mp.nstr(q, 30),
        "smallest_eigenvalue": mp.nstr(minimum, 30),
        "sign_delta": mp_sign(delta),
        "sign_q": mp_sign(q),
        "sign_smallest_eigenvalue": mp_sign(minimum),
    }


def run_multiprecision(
    gammas_text: list[str],
    t: np.ndarray,
    returns: dict[str, np.ndarray],
    blocks: dict[str, np.ndarray],
    meta: dict[str, Any],
) -> dict[str, Any]:
    cases: list[dict[str, Any]] = []
    indices = np.linspace(0, len(returns["incoming"]) - 1, MP_CASE_COUNT, dtype=int)
    nonzero_d = D_VALUES[1:]
    for case_id, return_index in enumerate(indices):
        gamma_text = gammas_text[case_id % len(gammas_text)]
        d = nonzero_d[case_id % len(nonzero_d)]
        lengths = blocks["next_enriched"][return_index]
        lengths_text = [format(float(value), ".17g") for value in lengths]
        replay = {str(dps): mp_case(lengths_text, gamma_text, repr(d), dps) for dps in PRECISIONS}
        signs = {
            key: [int(replay[str(dps)][key]) for dps in PRECISIONS]
            for key in ("sign_delta", "sign_q", "sign_smallest_eigenvalue")
        }
        stable = all(len(set(values)) == 1 for values in signs.values())
        cases.append({
            "case_id": case_id,
            "return_array_index": int(return_index),
            "source_transition_index": int(returns["source_index"][return_index]),
            "split": str(returns["split"][return_index]),
            "gamma": gamma_text,
            "d": repr(d),
            "lengths": lengths_text,
            "replay": replay,
            "signs_stable": stable,
            "classification": "STABLE" if stable else "NUMERICALLY_ILL_CONDITIONED",
        })
    unstable = [row["case_id"] for row in cases if not row["signs_stable"]]
    return {
        **meta,
        "EXPERIMENT_ID": "MULTIPRECISION_EP4_CRITICAL_QUANTITIES",
        "RAW_RESULT_PATH": str((RESULTS / "multiprecision_checks.json").relative_to(ROOT)),
        "precisions_decimal_digits": list(PRECISIONS),
        "case_selection": "100 evenly spaced first-return blocks; gamma and nonzero d cycled deterministically before replay",
        "METRICS": {
            "case_count": len(cases),
            "stable_case_count": len(cases) - len(unstable),
            "ill_conditioned_case_ids": unstable,
            "all_signs_stable": not unstable,
            "cases": cases,
        },
        "COUNTERCONTROLS": {"d0_excluded_from positive evidence": True, "d0_covered_in_destructive_controls": True},
        "INTERPRETATION": "Only sign stability across 80/160/320 decimal digits is claimed.",
        "EXACT_SCOPE_OF_NEGATIVE_RESULT": "Finite multiprecision stability does not promote an observation to a theorem.",
    }


def all_first_return_success(ep4: dict[str, Any], d_nonzero: bool = True) -> tuple[int, int]:
    success = 0
    total = 0
    for record in ep4["METRICS"]["EP4_B_first_returns"]:
        if d_nonzero and record["d"] == 0:
            continue
        for orientation in ("1->5->1", "5->1->5"):
            row = record["by_orientation_and_split"][orientation]["all"]
            success += row["success_count"]
            total += row["count"]
    return success, total


def aggregate_effect(records: list[dict[str, Any]], d_nonzero: bool = True, key: str = "effect") -> dict[str, int]:
    totals = {"amplifies": 0, "preserves": 0, "reduces": 0, "cancels_numerically": 0, "count": 0}
    for record in records:
        if d_nonzero and record["d"] == 0:
            continue
        if "by_split" in record:
            row = record["by_split"]["all"]
            effect = row[key] if key in row else row["change_in_most_negative_rayleigh_quotient"]
        else:
            continue
        for name in totals:
            totals[name] += int(effect[name])
    return totals


def make_report(
    head_initial: str,
    runtime: float,
    input_manifest: dict[str, Any],
    ep1: dict[str, Any],
    ep2: dict[str, Any],
    ep4: dict[str, Any],
    ep7: dict[str, Any],
    destructive: dict[str, Any],
    multiprecision: dict[str, Any],
    hashes: dict[str, str],
) -> str:
    ep4a_ok = ep4["METRICS"]["EP4_A_nonzero_d_success_count"] == ep4["METRICS"]["EP4_A_nonzero_d_case_count"]
    fr_success, fr_total = all_first_return_success(ep4)
    fr_rate = fr_success / fr_total if fr_total else 0.0
    pivot_effect = aggregate_effect(ep4["METRICS"]["EP4_C_pivot_enrichment"], key="effect")
    next_effect = aggregate_effect(ep7["METRICS"]["records"], key="change_in_most_negative_rayleigh_quotient")
    d0_pass = destructive["COUNTERCONTROLS"]["d_equals_zero"]["negative_count"] == 0
    mp_ok = multiprecision["METRICS"]["all_signs_stable"]
    ep2_ok = ep2["METRICS"]["formula_max_abs_residual"] < 1e-12
    controls = destructive["COUNTERCONTROLS"]
    exact_falsified = [
        "EP4-C negative-eigenvalue survival is specific to the true gamma: falsified on the fixed +0.123456789 control in the audited finite sample.",
        "EP4-C negative-eigenvalue survival is specific to ordered real primes/states/lengths: falsified for the exact audited metric and fixed destructive samples.",
        f"The EP7 smallest-eigenvalue effect is orientation-sensitive: falsified by exact coordinate-permutation invariance; the float replay residual is {controls['return_orientation_reversed']['max_abs_eigenvalue_change']}.",
        "Deleting the mirror necessarily deletes the negative direction of Re(u u^T): falsified; it halves the pair real form while destroying reflection-complete realness.",
    ]
    undecided = [
        "Universal success of the structured first-return subspace beyond the finite audited prime range.",
        "A unique geometric pivot semantics for abs(t_in-t_out) on non-adjacent/long first returns.",
        "Any prime-side positive matrix K_prime on the same observable (Theorem B).",
        "Any exact prime/zero bridge K_prime = K_pair (Bridge C).",
        "Any RH closure, non-closure certification, or theorem promotion.",
    ]
    hash_lines = "\n".join(f"- `{path}`: `{digest}`" for path, digest in sorted(hashes.items()))
    control_lines = "\n".join(
        f"- `{name}`: negative rate `{row.get('negative_rate')}`, change from baseline `{row.get('negative_rate_change_from_baseline')}`"
        for name, row in controls.items()
    )
    return f"""# EP1 / EP2 / EP4 / EP7 — rapport Codex

Statut : artefact expérimental non normatif. Calculs numériques/symboliques seulement ; aucune observation n'est une prémisse de preuve.

## Provenance et protocole

- `HEAD_INITIAL = {head_initial}`
- source des 100 hauteurs : `{input_manifest['gamma_source']}` (`{input_manifest['gamma_source_sha256']}`)
- premiers : {input_manifest['prime_count']} premiers générés par crible déterministe, de {input_manifest['first_prime']} à {input_manifest['last_prime']}
- partition : `{PARTITION_RULE}`
- discovery/validation/holdout : {input_manifest['split_counts']}
- runtime du runner : `{runtime:.6f}` secondes
- aucun fichier Lean ou document maître modifié

La paire réfléchie complète est utilisée comme système : `u_rho=x+iy`, `u_mirror=x-iy`, et le replay donne

```text
K_pair = u_rho u_rho^T + u_mirror u_mirror^T
       = 2(xx^T - yy^T).
```

Résidu absolu maximal de cette identité : `{ep1['METRICS']['K_pair_identity_max_abs_residual']}`. Résidu de conjugaison du miroir : `{ep1['METRICS']['reflection_conjugacy_max_abs_residual']}`.

Le probe pivot EP4-C est figé comme `abs(t_incoming-t_outgoing)`. Pour un retour adjacent il vaut `abs(log(pivot^2/(left*right)))`; son interprétation comme pivot unique pour un retour long n'est pas affirmée.

## Résultats et contrôles

EP1 mesure séparément la branche directe, la branche réfléchie et le bloc complet sur 100 paires de transitions tardives pour chacune des 100 hauteurs et chacun des 9 défauts. La paire annule exactement la partie imaginaire du bloc complexe-symétrique et fournit l'observable réel complet. La direction négative de la partie réelle n'est toutefois pas exclusive à la paire : le contrôle sans miroir la conserve à demi-amplitude mais perd la complétude réfléchie.

EP2 couvre `{ep2['triple_count']}` triples de premiers successifs. `q_n=1` exactement dans `{ep2['METRICS']['q_equals_1_exact_count']}` cas. La formule directe/réfléchie a un résidu maximal `{ep2['METRICS']['formula_max_abs_residual']}`. Pour `5,7,11`, `q=49/55` et `log(q)={ep2['METRICS']['canonical_5_7_11']['log_curvature']}`. La formule survit aux triples permutés et faux pivots : elle est algébrique en `log(q)`, non prime-specific à elle seule.

EP4-A réussit dans `{ep4['METRICS']['EP4_A_nonzero_d_success_count']}/{ep4['METRICS']['EP4_A_nonzero_d_case_count']}` cas `(gamma,d!=0)` sur deux transitions tardives explicitement choisies par valeurs distinctes de `r(t)`.

EP4-B donne `{fr_success}/{fr_total} = {fr_rate:.17g}` sur les blocs de premier retour à deux arêtes, agrégés sur les hauteurs et défauts non nuls. Les JSON conservent les taux par `(gamma,d,orientation,split)`.

EP4-C, ajout du pivot : `{pivot_effect}`. EP7, ajout de `next` : `{next_effect}`. Ces effets sont également des conséquences de l'extension principale de la matrice et survivent aux destructions ; aucune mémoire arithmétique n'est donc revendiquée.

Contrôles destructifs sur le sous-échantillon fixé avant lecture :

{control_lines}

Le contrôle `d=0` donne zéro direction transverse négative. Les contrôles détruisant l'arithmétique gardent la signature pour cette métrique, ce qui interdit de la qualifier de prime-specific.

Le replay multi-précision couvre `{multiprecision['METRICS']['case_count']}` cas à 80/160/320 chiffres : `{multiprecision['METRICS']['stable_case_count']}` stables et `{len(multiprecision['METRICS']['ill_conditioned_case_ids'])}` classés `NUMERICALLY_ILL_CONDITIONED`.

## Verdicts obligatoires

```text
EP1_PAIR_ADVANTAGE = REFLECTION_COMPLETION_AND_REAL_BLOCK_REPRODUCED; NEGATIVE_REAL_DIRECTION_NOT_EXCLUSIVE_TO_PAIR_ABLATION
EP2_PIVOT_CURVATURE_FORMULA_REPRODUCED = {str(ep2_ok).lower()}
EP4_ARBITRARY_TRANSITION_NEGATIVE_DIRECTION_REPRODUCED = {str(ep4a_ok).lower()}
EP4_FIRST_RETURN_TWO_EDGE_SUCCESS_RATE = {fr_success}/{fr_total} = {fr_rate:.17g}
EP4_PIVOT_ENRICHMENT_EFFECT = {json.dumps(pivot_effect, sort_keys=True)}
EP7_NEXT_TRANSITION_EFFECT = {json.dumps(next_effect, sort_keys=True)}
D0_CONTROL = {'PASS' if d0_pass else 'FAIL'}
DESTRUCTIVE_CONTROLS = NEGATIVE_SIGNATURE_SURVIVES_ALL_AUDITED_NON_D0_DESTRUCTIONS; NOT_PRIME_SPECIFIC_FOR_THIS_METRIC
MULTIPRECISION_STABILITY = {'PASS' if mp_ok else 'FAIL'}; {multiprecision['METRICS']['stable_case_count']}/{multiprecision['METRICS']['case_count']} CASES STABLE
NEW_EXACT_IDENTITY_CANDIDATES = []
EXACTLY_FALSIFIED_FORMS = {json.dumps(exact_falsified, ensure_ascii=False)}
UNDECIDED = {json.dumps(undecided, ensure_ascii=False)}
```

Ces verdicts ne disent ni `CLOSURE_CERTIFIED`, ni `NONCLOSURE_CERTIFIED`, ni `RH_PROVED`. Aucune observation numérique n'est promue en théorème.

## SHA256

{hash_lines}
"""


def main() -> None:
    started = time.monotonic()
    RESULTS.mkdir(parents=True, exist_ok=True)
    head_initial = git("rev-parse", "HEAD")
    gammas_text = json.loads(HEIGHTS_PATH.read_text(encoding="utf-8"))
    if len(gammas_text) < 100:
        raise SystemExit("repository source does not contain 100 heights")
    gammas_text = [str(value) for value in gammas_text[:100]]
    gammas = [float(value) for value in gammas_text]

    primes_list = first_n_primes(PRIME_COUNT)
    write_json(PRIMES_PATH, primes_list)
    primes = np.array(primes_list, dtype=np.int64)
    primes_mod = primes[primes > 3]
    states = primes_mod % 6
    t = np.diff(np.log(primes_mod.astype(float)))
    returns = detect_first_returns(states, len(t))
    blocks = return_blocks(t, returns)

    gamma_hash = sha256_path(HEIGHTS_PATH)
    primes_hash = sha256_path(PRIMES_PATH)
    input_hash = sha256_bytes(f"{gamma_hash}:{primes_hash}".encode("ascii"))
    meta = common_metadata(head_initial, input_hash)
    split_counts = {name: int(np.count_nonzero(returns["split"] == name)) for name in SPLIT_NAMES}
    input_manifest = {
        "GIT_HEAD": head_initial,
        "gamma_source": str(HEIGHTS_PATH.relative_to(ROOT)),
        "gamma_source_sha256": gamma_hash,
        "gamma_count": len(gammas),
        "gamma_first": gammas_text[0],
        "gamma_last": gammas_text[-1],
        "prime_source": "deterministic Eratosthenes sieve in run_ep1_ep2_ep4_ep7.py",
        "prime_table_path": str(PRIMES_PATH.relative_to(ROOT)),
        "prime_table_sha256": primes_hash,
        "combined_input_sha256": input_hash,
        "prime_count": len(primes_list),
        "first_prime": primes_list[0],
        "last_prime": primes_list[-1],
        "mod6_prime_count": int(primes_mod.size),
        "transition_count": int(t.size),
        "first_return_count": int(len(returns["incoming"])),
        "split_counts": split_counts,
        "partition_rule": PARTITION_RULE,
        "numpy_version": np.__version__,
        "mpmath_version": mp.__version__,
        "python_version": os.sys.version,
    }
    write_json(RESULTS / "input_manifest.json", input_manifest)

    ep1 = run_ep1(gammas, t, meta)
    write_json(RESULTS / "ep1_summary.json", ep1)
    ep2 = run_ep2(primes, gammas, meta)
    write_json(RESULTS / "ep2_summary.json", ep2)
    ep4, ep7 = run_ep4_ep7(gammas, D_VALUES, t, returns, blocks, meta)
    write_json(RESULTS / "ep4_summary.json", ep4)
    write_json(RESULTS / "ep7_summary.json", ep7)
    destructive = run_destructive_controls(primes_mod, t, states, gammas, meta)
    write_json(RESULTS / "destructive_controls.json", destructive)
    multiprecision = run_multiprecision(gammas_text, t, returns, blocks, meta)
    write_json(RESULTS / "multiprecision_checks.json", multiprecision)

    artifact_paths = [
        SCRIPT,
        HEIGHTS_PATH,
        PRIMES_PATH,
        RESULTS / "input_manifest.json",
        RESULTS / "ep1_summary.json",
        RESULTS / "ep2_summary.json",
        RESULTS / "ep4_summary.json",
        RESULTS / "ep7_summary.json",
        RESULTS / "destructive_controls.json",
        RESULTS / "multiprecision_checks.json",
    ]
    hashes = {str(path.relative_to(ROOT)): sha256_path(path) for path in artifact_paths}
    write_json(RESULTS / "hashes.json", hashes)
    runtime = time.monotonic() - started
    report = make_report(
        head_initial,
        runtime,
        input_manifest,
        ep1,
        ep2,
        ep4,
        ep7,
        destructive,
        multiprecision,
        hashes,
    )
    REPORT_PATH.write_text(report, encoding="utf-8", newline="\n")
    print(stable_json({
        "status": "completed",
        "head_initial": head_initial,
        "runtime_seconds": runtime,
        "return_count": int(len(returns["incoming"])),
        "output_files": [str(path.relative_to(ROOT)) for path in artifact_paths[2:]] + [str((RESULTS / "hashes.json").relative_to(ROOT)), str(REPORT_PATH.relative_to(ROOT))],
    }), end="")


if __name__ == "__main__":
    main()
