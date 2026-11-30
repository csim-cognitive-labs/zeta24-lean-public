from __future__ import annotations

import bisect
import cmath
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
E45 = REPO / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
E50 = REPO / "research/e50_preoff_zero_gap_grammar_rigidity_20260901/RESULTS.json"
OUT = ROOT / "RESULTS.json"

BETA_GRID = [0.10, 0.25, 0.40, 0.45, 0.49]
PRIME_LIMIT = 100000


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def tangent_contact(beta: float, T: float, k: int) -> float:
    return math.exp((math.atan2(T, beta) + k * math.pi) / T)


def primes_in(left: float, right: float) -> list[int]:
    i = bisect.bisect_right(PRIMES, left)
    j = bisect.bisect_right(PRIMES, right)
    return PRIMES[i:j]


def first_ge3(beta: float, T: float, k: int, max_stage: int = 1000):
    left = tangent_contact(beta, T, k)
    for stage in range(1, max_stage + 1):
        right = tangent_contact(beta, T, k + stage)
        ps = primes_in(left, right)
        if len(ps) >= 3:
            return stage, left, right, ps
    raise RuntimeError("no >=3-prime stage found")


def main() -> None:
    e45 = json.loads(E45.read_text(encoding="utf-8"))
    e50 = json.loads(E50.read_text(encoding="utf-8"))
    rows = e45["rows"]

    actual_pairs = []
    for left, right in zip(rows, rows[1:]):
        T1 = float(left["gamma"])
        T2 = float(right["gamma"])
        p1 = int(left["pivot"])
        p2 = int(right["pivot"])
        i1 = PRIMES.index(p1)
        assert PRIMES[i1 + 1] == p2, (p1, p2)

        delta_T = T2 - T1
        log_width = math.log(p2 / p1)
        span_difference = delta_T / math.pi * log_width

        xi_p = cmath.exp(1j * delta_T * math.log(p1))
        xi_q = cmath.exp(1j * delta_T * math.log(p2))
        signature_distance = max(abs(xi_p - 1), abs(xi_q - 1))

        actual_pairs.append({
            "pair": [left["zero_index"], right["zero_index"]],
            "T_left": left["gamma"],
            "T_right": right["gamma"],
            "DeltaT": repr(delta_T),
            "center_left": p1,
            "center_right": p2,
            "centers_are_consecutive_primes": True,
            "prime_gap_between_centers": p2 - p1,
            "canonical_edge_log_width": repr(log_width),
            "tower_span_difference_on_same_edge": repr(span_difference),
            "tower_span_difference_positive": span_difference > 0,
            "full_two_prime_passage_signature_nonidentity": signature_distance > 1e-12,
            "signature_max_distance_to_identity": repr(signature_distance),
        })

    off_cases = []
    for row in rows:
        z = int(row["zero_index"])
        T = float(row["gamma"])
        pivot = int(row["pivot"])
        k = int(row["internal_branch_k"])
        pidx = PRIMES.index(pivot)
        pminus = PRIMES[pidx - 1]
        pplus = PRIMES[pidx + 1]

        for beta in BETA_GRID:
            mirror_beta = 1.0 - beta
            direct = first_ge3(beta, T, k)
            mirror = first_ge3(mirror_beta, T, k)

            delta = beta - 0.5
            det_abs = abs(
                (pminus / pplus) ** delta
                - (pplus / pminus) ** delta
            )

            dgaps = [direct[3][1] - direct[3][0], direct[3][2] - direct[3][1]]
            mgaps = [mirror[3][1] - mirror[3][0], mirror[3][2] - mirror[3][1]]

            off_cases.append({
                "zero_index": z,
                "T": row["gamma"],
                "pivot": pivot,
                "branch_k": k,
                "beta": f"{beta:.2f}",
                "mirror_beta": f"{mirror_beta:.2f}",
                "DeltaT_mirror": "0",
                "DeltaBeta_mirror": repr(mirror_beta - beta),
                "left_contact_direct": repr(direct[1]),
                "left_contact_mirror": repr(mirror[1]),
                "contacts_left_distinct": abs(direct[1] - mirror[1]) > 1e-14,
                "first_ge3_stage_direct": direct[0],
                "first_ge3_stage_mirror": mirror[0],
                "right_contact_direct": repr(direct[2]),
                "right_contact_mirror": repr(mirror[2]),
                "contacts_right_distinct_at_first_ge3_stage":
                    abs(direct[2] - mirror[2]) > 1e-14,
                "first_ge3_primes_direct": direct[3],
                "first_ge3_primes_mirror": mirror[3],
                "same_first_ge3_prime_set": direct[3] == mirror[3],
                "same_first_two_gaps": dgaps == mgaps,
                "canonical_scale_pair": [pminus, pplus],
                "radial_two_scale_determinant_abs": repr(det_abs),
                "radial_rank": 2 if det_abs > 1e-14 else 1,
            })

    data = {
        "experiment": "E53 pairwise transport and OFF height-fiber rigidity experiment",
        "date": "2026-09-01",
        "protocol": {
            "core": "15 E41/E45 measured member-to-event transports",
            "pair_object": "two consecutive genuine zero members; DeltaT is formed before Tower transport",
            "off_grid": [f"{b:.2f}" for b in BETA_GRID],
            "off_model": "(beta,T) and (1-beta,T), retaining DeltaBeta",
            "local_tower_readout": "first stage with at least 3 primes in (L,R]",
            "radial_rank_readout": "two canonical prime scales around the E41 pivot",
        },
        "core_15": {
            "zero_count": 15,
            "adjacent_pair_count": len(actual_pairs),
            "all_DeltaT_positive":
                all(float(r["DeltaT"]) > 0 for r in actual_pairs),
            "min_DeltaT":
                min(float(r["DeltaT"]) for r in actual_pairs),
            "max_DeltaT":
                max(float(r["DeltaT"]) for r in actual_pairs),
            "all_E41_centers_consecutive_primes":
                all(r["centers_are_consecutive_primes"] for r in actual_pairs),
            "all_same_edge_tower_span_differences_positive":
                all(r["tower_span_difference_positive"] for r in actual_pairs),
            "min_same_edge_tower_span_difference":
                min(float(r["tower_span_difference_on_same_edge"]) for r in actual_pairs),
            "all_full_two_prime_passage_signatures_nonidentity":
                all(r["full_two_prime_passage_signature_nonidentity"]
                    for r in actual_pairs),
        },
        "off_fiber_grid": {
            "height_count": 15,
            "case_count": len(off_cases),
            "all_raw_DeltaT_zero": True,
            "all_DeltaBeta_nonzero":
                all(abs(float(r["DeltaBeta_mirror"])) > 0 for r in off_cases),
            "all_left_contacts_distinct":
                all(r["contacts_left_distinct"] for r in off_cases),
            "all_right_contacts_distinct_at_first_ge3_stage":
                all(r["contacts_right_distinct_at_first_ge3_stage"]
                    for r in off_cases),
            "all_radial_rank_two":
                all(r["radial_rank"] == 2 for r in off_cases),
            "min_radial_determinant_abs":
                min(float(r["radial_two_scale_determinant_abs"]) for r in off_cases),
            "max_radial_determinant_abs":
                max(float(r["radial_two_scale_determinant_abs"]) for r in off_cases),
            "same_first_ge3_prime_set_count":
                sum(r["same_first_ge3_prime_set"] for r in off_cases),
            "same_first_two_gaps_count":
                sum(r["same_first_two_gaps"] for r in off_cases),
        },
        "inherited_100_zero_control": {
            "source": str(E50.relative_to(REPO)),
            "adjacent_pair_count": 99,
            "all_observed_DeltaT_positive":
                e50["sample_100"]["real_zero_gaps"]["all_positive"],
            "min_observed_DeltaT":
                e50["sample_100"]["real_zero_gaps"]["min"],
            "status": "positive finite control only",
        },
        "e48_crosscheck": {
            "source": "research/e48_off_mirror_tower_sliver_visibility_20260901/RESULTS.json",
            "case_count": 75,
            "eventual_prime_content_divergence_count": 75,
            "interpretation":
                "local first-triplet equality does not persist through the whole Tower",
        },
        "h11_crosscheck": {
            "source":
                "research/ordered_height_fiber_prefix_boundary_20260820/"
                "h11_curl_falsification_probe_output.json",
            "total_blocks": 62400,
            "critical_beta_0_5_zero_curl_count": 10400,
            "critical_beta_0_5_total": 10400,
            "off_block_count": 52000,
            "off_zero_curl_count": 0,
            "off_nonzero_curl_count": 52000,
        },
        "proof_audit": {
            "source":
                "research/ordered_height_fiber_prefix_boundary_20260820/"
                "H10_TYPE_AUDIT.md",
            "existing_prime_only_row_sensitive_value_law": "NOT_FOUND",
            "local_prime_gap_positivity_sufficient_for_zero_gap_positivity": False,
            "rh_proved": False,
        },
        "actual_adjacent_pairs": actual_pairs,
        "off_fiber_cases": off_cases,
    }

    OUT.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps({
        "core_15": data["core_15"],
        "off_fiber_grid": data["off_fiber_grid"],
        "inherited_100_zero_control": data["inherited_100_zero_control"],
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
