from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
E44_SOURCE = REPO / "research/e44_independent_inverse_20260825/results.json"
E41_SOURCE = REPO / "research/prime_zero_inverse_certification_20260825/results.json"
OUT = ROOT / "RESULTS.json"

mp.mp.dps = 80
BETA = mp.mpf("0.5")
PRIME_LIMIT = 10000
MAX_STAGE = 100


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def tangent_phase(gamma: mp.mpf) -> mp.mpf:
    return mp.atan2(gamma, BETA)


def tangent_contact(gamma: mp.mpf, k: int) -> mp.mpf:
    return mp.e ** ((tangent_phase(gamma) + mp.mpf(k) * mp.pi) / gamma)


def private_branch_containing_pivot(gamma: mp.mpf, pivot: int) -> int:
    value = (gamma * mp.log(pivot) - tangent_phase(gamma)) / mp.pi
    return int(mp.floor(value))


def primes_in(left: mp.mpf, right: mp.mpf) -> list[int]:
    return [p for p in PRIMES if left < p <= right]


def recovered_gamma(left: mp.mpf, right: mp.mpf, stage: int) -> mp.mpf:
    return mp.mpf(stage) * mp.pi / mp.log(right / left)


def recovered_beta(left: mp.mpf, right: mp.mpf, stage: int) -> mp.mpf:
    delta = mp.log(right / left)
    return (
        mp.mpf(stage)
        * mp.pi
        / (delta * mp.tan(mp.mpf(stage) * mp.pi * mp.log(left) / delta))
    )


def sign(x: mp.mpf | int) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def main() -> None:
    e44 = json.loads(E44_SOURCE.read_text(encoding="utf-8"))
    e41 = json.loads(E41_SOURCE.read_text(encoding="utf-8"))

    gammas = [mp.mpf(row["gamma"]) for row in e44["rows"]]
    pivots = [int(p) for p in e41["protocol"]["pivots"]]

    assert len(gammas) == 15
    assert len(pivots) == 15

    rows: list[dict] = []

    for i, (gamma, pivot) in enumerate(zip(gammas, pivots)):
        k = private_branch_containing_pivot(gamma, pivot)
        left = tangent_contact(gamma, k)
        right_stage_one = tangent_contact(gamma, k + 1)

        assert left < pivot <= right_stage_one

        first_three = None
        for stage in range(1, MAX_STAGE + 1):
            right = tangent_contact(gamma, k + stage)
            ps = primes_in(left, right)
            if len(ps) == 3:
                first_three = (stage, right, ps)
                break
            if len(ps) > 3:
                raise AssertionError(
                    f"row {i+1}: skipped exact three-prime state at stage {stage}"
                )

        assert first_three is not None
        stage, right, triple = first_three

        pivot_idx = PRIMES.index(pivot)
        before = PRIMES[pivot_idx - 1]
        after = PRIMES[pivot_idx + 1]
        after2 = PRIMES[pivot_idx + 2]

        contact_gaps = [triple[1] - triple[0], triple[2] - triple[1]]
        incoming = pivot - before
        outgoing = after - pivot
        next_outgoing = after2 - after

        prev_zero_gap = None if i == 0 else gamma - gammas[i - 1]
        next_zero_gap = None if i == len(gammas) - 1 else gammas[i + 1] - gamma

        zero_direction = (
            None
            if prev_zero_gap is None or next_zero_gap is None
            else sign(next_zero_gap - prev_zero_gap)
        )
        contact_direction = sign(contact_gaps[1] - contact_gaps[0])

        rows.append(
            {
                "zero_index": i + 1,
                "beta": "0.5",
                "gamma": mp.nstr(gamma, 42),
                "pivot": pivot,
                "internal_branch_k": k,
                "left_contact": mp.nstr(left, 24),
                "stage_one_right_contact": mp.nstr(right_stage_one, 24),
                "first_stage_with_exactly_three_primes": stage,
                "right_contact": mp.nstr(right, 24),
                "primes_in_contact_interval": triple,
                "contact_prime_gaps": contact_gaps,
                "canonical_prime_before": before,
                "canonical_prime_after": after,
                "canonical_incoming_gap": incoming,
                "canonical_outgoing_gap": outgoing,
                "next_outgoing_gap": next_outgoing,
                "contact_gap_1_equals_outgoing": contact_gaps[0] == outgoing,
                "contact_gap_2_equals_next_outgoing": contact_gaps[1] == next_outgoing,
                "contact_pair_equals_incoming_outgoing": contact_gaps
                == [incoming, outgoing],
                "zero_height_gap_previous": (
                    None if prev_zero_gap is None else mp.nstr(prev_zero_gap, 20)
                ),
                "zero_height_gap_next": (
                    None if next_zero_gap is None else mp.nstr(next_zero_gap, 20)
                ),
                "zero_gap_direction": zero_direction,
                "contact_gap_direction": contact_direction,
                "direction_opposite": (
                    None
                    if zero_direction is None
                    else contact_direction == -zero_direction and contact_direction != 0
                ),
                "gamma_recovered_error": mp.nstr(
                    abs(recovered_gamma(left, right, stage) - gamma), 5
                ),
                "beta_recovered_error": mp.nstr(
                    abs(recovered_beta(left, right, stage) - BETA), 5
                ),
            }
        )

    comparable = [
        row
        for row in rows
        if row["zero_gap_direction"] is not None
        and row["zero_gap_direction"] != 0
        and row["contact_gap_direction"] != 0
    ]

    summary = {
        "zero_count": len(rows),
        "corrected_geometry": (
            "L=tangentContact(beta,gamma,k); "
            "R_m=tangentContact(beta,gamma,k+m)"
        ),
        "first_stage_exactly_three_primes_count": sum(
            len(row["primes_in_contact_interval"]) == 3 for row in rows
        ),
        "triple_starts_at_pivot_count": sum(
            row["primes_in_contact_interval"][0] == row["pivot"] for row in rows
        ),
        "contact_gap1_equals_canonical_outgoing_count": sum(
            row["contact_gap_1_equals_outgoing"] for row in rows
        ),
        "contact_gap2_equals_successor_outgoing_count": sum(
            row["contact_gap_2_equals_next_outgoing"] for row in rows
        ),
        "contact_pair_equals_pivot_incoming_outgoing_count": sum(
            row["contact_pair_equals_incoming_outgoing"] for row in rows
        ),
        "strict_direction_comparison_count": len(comparable),
        "opposite_direction_count": sum(row["direction_opposite"] for row in comparable),
        "contact_gap_tie_rows": [
            row["zero_index"]
            for row in rows
            if row["zero_gap_direction"] is not None
            and row["contact_gap_direction"] == 0
        ],
        "interpretation": (
            "The first three-prime contact interval reads the pivot and its two "
            "successors. Its two prime gaps are the pivot outgoing gap and the "
            "successor outgoing gap, not the pivot incoming/outgoing pair."
        ),
        "rh_implication": "NONE_EXPERIMENTAL_CONTROL_ONLY",
    }

    assert summary["first_stage_exactly_three_primes_count"] == 15
    assert summary["triple_starts_at_pivot_count"] == 15
    assert summary["contact_gap1_equals_canonical_outgoing_count"] == 15
    assert summary["contact_gap2_equals_successor_outgoing_count"] == 15
    assert summary["contact_pair_equals_pivot_incoming_outgoing_count"] == 0
    assert summary["strict_direction_comparison_count"] == 12
    assert summary["opposite_direction_count"] == 12

    data = {
        "experiment": (
            "E45 corrected harmonic-tower travel of 15 real zeta zeros "
            "to first three-prime contact interval"
        ),
        "date": "2026-09-01",
        "source_files": [
            "docs/RH_EXPERIMENTS.md",
            "research/e44_independent_inverse_20260825/results.json",
            "research/prime_zero_inverse_certification_20260825/results.json",
            (
                "formalization/rh_gap_criterion/RhGapCriterion/"
                "TrueZeroTangentContactGeometry.lean"
            ),
            (
                "formalization/rh_gap_criterion/RiemannHypothesisProof/"
                "HarmonicTower.lean"
            ),
        ],
        "protocol": {
            "beta": "0.5",
            "prime_interval_convention": "L < p <= R",
            "stage_rule": "fixed left contact k; right contact k+m",
            "internal_k_status": (
                "private parametrization diagnostic only; not a semantic object"
            ),
            "pivot_source": "E41 protocol pivots; experimental localization only",
            "search_target": (
                "first stage m>=1 with exactly three rational primes in (L,R_m]"
            ),
            "raw_zero_gap_equals_prime_gap_claim": "FORBIDDEN_AND_NOT_TESTED_AS_IDENTITY",
        },
        "rows": rows,
        "summary": summary,
    }

    OUT.write_text(
        json.dumps(data, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
