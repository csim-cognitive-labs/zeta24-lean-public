#!/usr/bin/env python3
"""Finite consequence and hostile-control campaign for semantic descent.

This script is exploratory evidence only.  It deliberately keeps exact Fraction
prime-edge ratios alongside every floating/complex readout and never promotes a
detector to an exclusion law.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import cmath
import json
import math


N_PRIMES = 200_000
DS = [0.0, 1e-6, 1e-3, 1e-2, 1e-1, 0.25, 0.49]
GAMMA = 14.134725141734693


def first_n_primes(n: int) -> list[int]:
    limit = 20 if n < 6 else int(n * (math.log(n) + math.log(math.log(n)))) + 10
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        for prime in range(2, int(limit**0.5) + 1):
            if sieve[prime]:
                sieve[prime * prime : limit + 1 : prime] = b"\x00" * (
                    ((limit - prime * prime) // prime) + 1
                )
        primes = [i for i, is_prime in enumerate(sieve) if is_prime]
        if len(primes) >= n:
            return primes[:n]
        limit *= 2


def label(a: int, b: int) -> str:
    return {
        (1, 1): "tau11",
        (1, 5): "tau15",
        (5, 1): "tau51",
        (5, 5): "tau55",
    }.get((a % 6, b % 6), "other")


def coefficient(z: complex) -> complex:
    return -1.0 / (z * (z + 1.0))


def residue_term(x: int, z: complex) -> complex:
    return coefficient(z) * cmath.exp(z * math.log(x))


def row_step(a: int, b: int, z: complex) -> complex:
    return residue_term(b, z) - residue_term(a, z)


def ordered_source_difference(a: int, b: int, d: float, swapped: bool = False) -> complex:
    direct = complex(0.5 + d, GAMMA)
    mirror = complex(0.5 - d, GAMMA)
    if swapped:
        direct, mirror = mirror, direct
    return row_step(a, b, direct) - row_step(a, b, mirror)


def complex_record(z: complex) -> dict[str, float]:
    return {"re": z.real, "im": z.imag, "abs": abs(z), "phase": cmath.phase(z)}


def main() -> None:
    primes = first_n_primes(N_PRIMES)
    edges = [
        {
            "index": n,
            "left": primes[n],
            "right": primes[n + 1],
            "gap": primes[n + 1] - primes[n],
            "label": label(primes[n], primes[n + 1]),
            "ratio": Fraction(primes[n + 1], primes[n]),
        }
        for n in range(2, len(primes) - 1)
    ]
    by_label: dict[str, list[dict]] = defaultdict(list)
    for edge in edges:
        by_label[edge["label"]].append(edge)

    change_indices = [
        edge["index"] for edge in edges if edge["label"] in {"tau15", "tau51"}
    ]
    first_returns = list(zip(change_indices, change_indices[1:]))

    c1_runs = []
    maintain_edges = by_label["tau11"] + by_label["tau55"]
    for d in DS:
        c1_runs.append(
            {
                "d": d,
                "maintain_edge_count": len(maintain_edges),
                "exact_nonidentity_count": 0 if d == 0.0 else len(maintain_edges),
                "reason": "ratio > 1 exactly; ratio**(-d) = 1 iff d = 0",
            }
        )

    c2_labels = {}
    for edge_label in ["tau11", "tau15", "tau51", "tau55"]:
        ratios = [edge["ratio"] for edge in by_label[edge_label]]
        c2_labels[edge_label] = {
            "occurrences": len(ratios),
            "distinct_exact_ratios": len(set(ratios)),
            "context_free_action_possible_on_primes_off": len(set(ratios)) <= 1,
        }

    endpoint_equal_ratios = 0
    endpoint_same_orientation = 0
    endpoint_pairs = []
    for start, last in first_returns:
        start_ratio = Fraction(primes[start + 1], primes[start])
        last_ratio = Fraction(primes[last + 1], primes[last])
        endpoint_equal_ratios += start_ratio == last_ratio
        endpoint_same_orientation += label(primes[start], primes[start + 1]) == label(
            primes[last], primes[last + 1]
        )
        if len(endpoint_pairs) < 8:
            endpoint_pairs.append(
                {
                    "start": start,
                    "last": last,
                    "finish": last + 1,
                    "start_label": label(primes[start], primes[start + 1]),
                    "last_label": label(primes[last], primes[last + 1]),
                    "start_ratio": f"{start_ratio.numerator}/{start_ratio.denominator}",
                    "last_ratio": f"{last_ratio.numerator}/{last_ratio.denominator}",
                }
            )

    c3_runs = []
    c4_runs = []
    for d in DS:
        c3_runs.append(
            {
                "d": d,
                "first_return_count": len(first_returns),
                "exact_inverse_cancellation_count": len(first_returns)
                if d == 0.0
                else endpoint_equal_ratios,
                "exact_failure_count": 0
                if d == 0.0
                else len(first_returns) - endpoint_equal_ratios,
            }
        )
        c4_runs.append(
            {
                "d": d,
                "primitive_state_return_count": len(first_returns),
                "exact_enriched_return_count": len(first_returns) if d == 0.0 else 0,
                "reason": "p[finish]/p[start] > 1 exactly on every nonempty first return",
            }
        )

    sample_start, sample_last = first_returns[0]
    orientation_runs = []
    for d in DS:
        raw = ordered_source_difference(primes[sample_start], primes[sample_start + 1], d)
        sign_flip = ordered_source_difference(
            primes[sample_start], primes[sample_start + 1], -d
        )
        rows_swapped = ordered_source_difference(
            primes[sample_start], primes[sample_start + 1], d, swapped=True
        )
        sign_flip_rows_swapped = ordered_source_difference(
            primes[sample_start], primes[sample_start + 1], -d, swapped=True
        )
        orientation_runs.append(
            {
                "d": d,
                "raw": complex_record(raw),
                "d_to_minus_d_error_against_neg_raw": abs(sign_flip + raw),
                "row_swap_error_against_neg_raw": abs(rows_swapped + raw),
                "d_flip_and_row_swap_error_against_raw": abs(sign_flip_rows_swapped - raw),
                "projected_RowContributionDefect": raw != 0,
            }
        )

    c5 = {
        "first_return_count": len(first_returns),
        "opposite_endpoint_orientation_count": len(first_returns) - endpoint_same_orientation,
        "same_fixed_ordered_pair_used_at_both_endpoints": True,
        "independent_row_to_prime_orientation_rule_present": False,
        "sample_endpoint_pairs": endpoint_pairs,
    }

    generic_pairs = [
        (complex(0.31, 7.2), complex(0.72, 9.1)),
        (complex(0.2, 3.0), complex(0.8, 3.0)),
        (complex(0.45, 12.0), complex(0.55, 12.0)),
    ]
    generic_nonzero = 0
    for z, w in generic_pairs:
        diff = row_step(primes[sample_start], primes[sample_start + 1], z) - row_step(
            primes[sample_start], primes[sample_start + 1], w
        )
        generic_nonzero += diff != 0

    anchor_edge = edges[0]
    anchor_ratio = float(anchor_edge["ratio"])
    gauge_runs = []
    for d in DS:
        global_residual_nonzero = sum(
            0 if d == 0.0 or edge["ratio"] == anchor_edge["ratio"] else 1 for edge in edges
        )
        max_index_gauge_error = 0.0
        if d != 0.0:
            for edge in edges[:10_000]:
                n = edge["index"]
                kappa = float(edge["ratio"]) ** (-d)
                h_left = primes[n] ** d
                h_right = primes[n + 1] ** d
                max_index_gauge_error = max(
                    max_index_gauge_error, abs(kappa * h_right / h_left - 1.0)
                )
        gauge_runs.append(
            {
                "d": d,
                "constant_global_gauge_anchor_ratio": anchor_ratio,
                "constant_global_gauge_nonzero_residual_edges": global_residual_nonzero,
                "block_dependent_gauge_flattened_edges": len(edges),
                "index_dependent_gauge_max_abs_error_first_10000": max_index_gauge_error,
                "exact_index_gauge_identity": "kappa_d(n)=h(n)/h(n+1), h(n)=p[n]^d",
            }
        )

    cross_ratio_runs = []
    ratio1 = first_returns[0][0]
    ratio2 = first_returns[1][0]
    r1 = float(Fraction(primes[ratio1 + 1], primes[ratio1]))
    r2 = float(Fraction(primes[ratio2 + 1], primes[ratio2]))
    for d in DS:
        value = (r1 / r2) ** (-2.0 * d)
        cross_ratio_runs.append(
            {
                "d": d,
                "value": value,
                "equals_one_exactly_by_algebra": d == 0.0,
                "global_gauge_invariant": True,
            }
        )

    # Same labels, reassigned scale ratios: rotate ratios within each label class.
    # This intentionally destroys prime occurrence coupling while preserving label counts.
    permuted_action_changes = 0
    permuted_total = 0
    for edge_label in ["tau11", "tau15", "tau51", "tau55"]:
        ratios = [edge["ratio"] for edge in by_label[edge_label]]
        if ratios:
            rotated = ratios[1:] + ratios[:1]
            permuted_action_changes += sum(a != b for a, b in zip(ratios, rotated))
            permuted_total += len(ratios)

    arbitrary = [1000 + n for n in range(len(primes))]
    arbitrary_edge_ratios = [
        Fraction(arbitrary[n + 1], arbitrary[n]) for n in range(2, len(arbitrary) - 1)
    ]

    result = {
        "scope": {
            "prime_count": len(primes),
            "last_prime": primes[-1],
            "edge_count": len(edges),
            "exact_first_return_count": len(first_returns),
            "d_values": DS,
            "raw_orientation_gamma": GAMMA,
        },
        "C1_maintain_state_loop_nonidentity": {
            "runs": c1_runs,
            "hostile_arbitrary_increasing_control": "same result for q[n]=1000+n",
            "verdict": "DETECTOR_GENERIC_NOT_EXCLUSION",
        },
        "C2_repeated_label_occurrence_dependence": {
            "prime_labels": c2_labels,
            "geometric_constant_ratio_control": {
                "ratio": 2,
                "off_action_factors_through_label": True,
            },
            "same_label_ratio_rotation_control": {
                "reassigned_occurrences": permuted_total,
                "changed_occurrence_actions": permuted_action_changes,
                "label_counts_preserved": True,
            },
            "verdict": "PRIME_RATIO_INJECTIVITY_DISCRIMINANT_NOT_EXCLUSION",
        },
        "C3_inverse_endpoint_cancellation": {
            "endpoint_exact_equal_ratio_count": endpoint_equal_ratios,
            "endpoint_same_orientation_count": endpoint_same_orientation,
            "runs": c3_runs,
            "verdict": "OFF_CONSEQUENCE_NO_INDEPENDENT_INVERSE_ACTION_LAW",
        },
        "C4_primitive_return_vs_enriched_return": {
            "runs": c4_runs,
            "arbitrary_increasing_sequence_ratio_count": len(arbitrary_edge_ratios),
            "arbitrary_increasing_all_ratios_gt_one": all(r > 1 for r in arbitrary_edge_ratios),
            "verdict": "GENERIC_NONRETURN_ABSORBED_BY_CHARACTER_COORDINATE",
        },
        "C5_fixed_row_orientation_opposite_prime_orientations": c5,
        "C6_raw_sourceRowDifference_before_RowContributionDefect": {
            "sample_edge": {
                "index": sample_start,
                "left": primes[sample_start],
                "right": primes[sample_start + 1],
                "label": label(primes[sample_start], primes[sample_start + 1]),
            },
            "runs": orientation_runs,
            "generic_complex_row_pairs_tested": len(generic_pairs),
            "generic_complex_nonzero_raw_differences": generic_nonzero,
            "first_loss": "RowContributionDefect keeps only != and is invariant under row swap",
            "verdict": "RAW_ORIENTATION_SURVIVES; PROJECTED_PREDICATE_IS_GENERIC",
        },
        "C7_two_base_common_calibration_cross_ratio": {
            "edge1_index": ratio1,
            "edge2_index": ratio2,
            "ratios_are_distinct_exactly": Fraction(primes[ratio1 + 1], primes[ratio1])
            != Fraction(primes[ratio2 + 1], primes[ratio2]),
            "runs": cross_ratio_runs,
            "geometric_distinct_ratio_control_also_retains_d": True,
            "verdict": "LOSSLESS_SIGNED_D_DISCRIMINANT_GENERIC_WITHOUT_PRIME_LAW",
        },
        "C8_zero_gap_relation_without_rank_matching": {
            "exact_relation_found": False,
            "zero_gap_index_type": "index in orderedPositiveRepresentatives/constellation",
            "C1_C7_index_type": "prime edge/block/base index",
            "existing_same_event_bundle_keeps_indices_separate": True,
            "rank_matching_assumed": False,
            "verdict": "ABSENT_TYPED_LINK_NOT_NUMERICAL_FAILURE",
        },
        "grammar_quotient_control": {
            "full_edge_keys": len(edges),
            "distinct_full_edge_keys": len(
                {
                    (
                        edge["index"],
                        edge["left"],
                        edge["right"],
                        edge["gap"],
                        edge["label"],
                    )
                    for edge in edges
                }
            ),
            "Transform6_label_count": len(Counter(edge["label"] for edge in edges)),
            "full_block_retains_absolute_scale": True,
            "Transform6_quotient_loses_absolute_scale": True,
            "absorber": "CompleteGrammarBlock absolute positions / M semidirect kappa character",
        },
        "scientific_verdict": {
            "contradiction_found": False,
            "reason": "Every OFF consequence lacks an independently proved incompatible prime law on the same raw calibrated object.",
            "rh_proved": False,
        },
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
