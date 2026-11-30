from __future__ import annotations

import bisect
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
E45 = REPO / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
OUT = ROOT / "RESULTS_REPLAY.json"

BETA_GRID = [0.10, 0.25, 0.40, 0.45, 0.49]
PRIME_LIMIT = 1000000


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
    raise RuntimeError("no >=3-prime stage")


def edges_of_three(ps: list[int]) -> set[tuple[int, int]]:
    assert len(ps) >= 3
    return {(ps[0], ps[1]), (ps[1], ps[2])}


def main() -> None:
    e45 = json.loads(E45.read_text(encoding="utf-8"))
    rows = e45["rows"]
    assert len(rows) == 15

    real_triples = [row["primes_in_contact_interval"] for row in rows]
    for tri in real_triples:
        assert len(tri) == 3

    real_profiles = []
    for i in range(13):
        a0 = edges_of_three(real_triples[i])
        a1 = edges_of_three(real_triples[i + 1])
        a2 = edges_of_three(real_triples[i + 2])
        real_profiles.append([len(a0 & a1), len(a1 & a2)])
    assert real_profiles == [[1, 1]] * 13

    cases = []
    for i in range(14):
        row = rows[i]
        next_row = rows[i + 1]
        T = float(row["gamma"])
        next_T = float(next_row["gamma"])
        k = int(row["internal_branch_k"])
        delta_T = next_T - T

        reference = real_triples[i]
        next_reference = real_triples[i + 1]
        next_edges = edges_of_three(next_reference)

        for beta in BETA_GRID:
            mirror_beta = 1.0 - beta
            direct = first_ge3(beta, T, k)
            mirror = first_ge3(mirror_beta, T, k)

            direct_three = direct[3][:3]
            mirror_three = mirror[3][:3]

            assert direct_three == reference
            assert mirror_three == reference

            direct_edges = edges_of_three(direct_three)
            mirror_edges = edges_of_three(mirror_three)

            upper_left = direct_edges & mirror_edges
            upper_right = mirror_edges & next_edges

            assert len(upper_left) == 2
            assert len(upper_right) == 1

            lower_profile = [len(upper_right), len(upper_left)]
            assert lower_profile == [1, 2]

            cases.append({
                "zero_index": i + 1,
                "T": row["gamma"],
                "next_zero_index": i + 2,
                "next_T": next_row["gamma"],
                "DeltaT_neighbor": repr(delta_T),
                "beta": f"{beta:.2f}",
                "mirror_beta": f"{mirror_beta:.2f}",
                "quartet": {
                    "upper": [f"{beta:.2f}+iT", f"{mirror_beta:.2f}+iT"],
                    "lower": [f"{beta:.2f}-iT", f"{mirror_beta:.2f}-iT"],
                },
                "upper_zero_gap_profile": [0.0, delta_T],
                "lower_zero_gap_profile": [delta_T, 0.0],
                "direct_prime_triple": direct_three,
                "mirror_prime_triple": mirror_three,
                "next_real_prime_triple": next_reference,
                "upper_passage0_shared_edges": [list(e) for e in sorted(upper_left)],
                "upper_passage1_shared_edges": [list(e) for e in sorted(upper_right)],
                "upper_intersection_cardinalities": [2, 1],
                "lower_intersection_cardinalities": [1, 2],
            })

    result = {
        "experiment": "E56 E55-formatted OFF quartet triple transport",
        "date": "2026-09-01",
        "scope": {
            "real_zero_source": "15 real E44/E45 zeros only",
            "off_members_status": "counterfactual radial controls, not asserted zeta zeros",
            "height_count_with_next_neighbor": 14,
            "beta_grid": [f"{b:.2f}" for b in BETA_GRID],
            "quartet_case_count": len(cases),
            "upper_triple_count": len(cases),
            "lower_conjugate_triple_count": len(cases),
            "total_off_triple_count": 2 * len(cases),
            "uses_100_zero_data": False,
        },
        "summary": {
            "real_E55_triple_count": 13,
            "real_intersection_profile_1_1_count": 13,
            "off_quartet_case_count": len(cases),
            "off_pair_same_local_prime_triple_count":
                sum(c["direct_prime_triple"] == c["mirror_prime_triple"] for c in cases),
            "off_pair_local_triple_equals_E45_reference_count": len(cases),
            "upper_intersection_profile_2_1_count":
                sum(c["upper_intersection_cardinalities"] == [2, 1] for c in cases),
            "lower_intersection_profile_1_2_count":
                sum(c["lower_intersection_cardinalities"] == [1, 2] for c in cases),
        },
        "cases": cases,
    }

    assert result["summary"]["off_pair_same_local_prime_triple_count"] == 70
    assert result["summary"]["upper_intersection_profile_2_1_count"] == 70
    assert result["summary"]["lower_intersection_profile_1_2_count"] == 70

    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(result["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
