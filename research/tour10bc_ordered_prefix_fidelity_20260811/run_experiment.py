#!/usr/bin/env python3
"""
E032 — Ordered-prefix fidelity experiment.

Purpose:
  Test where individual zero-row information is lost in the current
  zero×prime bridge, and whether ordered prefix sums preserve it.

This experiment is NOT a proof premise. It exercises finite table entries built
from the same individual Perron term used by the Lean definition

  zeroPrimeStepContribution rho n k
    = nontrivialZeroResidueTerm(p(n+k+1), rho)
      - nontrivialZeroResidueTerm(p(n+k), rho).

For the first zeros used here multiplicity is 1, so
  nontrivialZeroResidueTerm(x,rho) = -x^rho / (rho*(rho+1)).
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import mpmath as mp

mp.mp.dps = 80

OUT = Path(__file__).with_name("RESULTS.json")

ZERO_HEIGHTS = [
    mp.mpf("14.134725141734693790457251983562470270784257115699"),
    mp.mpf("21.022039638771554992628479593896902777334340524903"),
    mp.mpf("25.010857580145688763213790992562821818659549672558"),
    mp.mpf("30.424876125859513210311897530584091320181560023715"),
    mp.mpf("32.935061587739189690662368964074903488812715603517"),
]

N0 = 2
COLUMN_COUNT = 32
TOL = mp.mpf("1e-60")


def first_primes(n: int) -> list[int]:
    out: list[int] = []
    x = 2
    while len(out) < n:
        prime = x >= 2
        for q in range(2, math.isqrt(x) + 1):
            if x % q == 0:
                prime = False
                break
        if prime:
            out.append(x)
        x += 1
    return out


def residue_term(x: int, beta: mp.mpf, gamma: mp.mpf) -> mp.mpc:
    rho = mp.mpc(beta, gamma)
    return -mp.power(mp.mpf(x), rho) / (rho * (rho + 1))


def step_entry(x0: int, x1: int, beta: mp.mpf, gamma: mp.mpf) -> mp.mpc:
    return residue_term(x1, beta, gamma) - residue_term(x0, beta, gamma)


def matrix(rows, left, right):
    return [
        [step_entry(left[c], right[c], beta, gamma) for c in range(len(left))]
        for _, beta, gamma in rows
    ]


def prefixes(m):
    p = [[mp.mpc(0) for _ in range(len(m[0]))]]
    for row in m:
        p.append([p[-1][c] + row[c] for c in range(len(row))])
    return p


def max_abs(values):
    return max((abs(x) for x in values), default=mp.mpf("0"))


def num(x):
    return mp.nstr(x, 25)


def main() -> None:
    primes = first_primes(N0 + COLUMN_COUNT + 1)
    left = primes[N0:N0 + COLUMN_COUNT]
    right = primes[N0 + 1:N0 + COLUMN_COUNT + 1]
    gaps = [b - a for a, b in zip(left, right)]
    families = [g % 6 for g in gaps]

    on_rows = [
        (f"Z{i+1}", mp.mpf("0.5"), ZERO_HEIGHTS[i])
        for i in range(5)
    ]

    # Same-cardinality OFF control: replace Z2 by the reflected .4/.6 pair
    # at the same true height and omit one unrelated final row.
    off_rows = [
        ("Z1", mp.mpf("0.5"), ZERO_HEIGHTS[0]),
        ("A", mp.mpf("0.4"), ZERO_HEIGHTS[1]),
        ("B", mp.mpf("0.6"), ZERO_HEIGHTS[1]),
        ("Z3", mp.mpf("0.5"), ZERO_HEIGHTS[2]),
        ("Z4", mp.mpf("0.5"), ZERO_HEIGHTS[3]),
    ]
    off_rows.sort(key=lambda r: (r[2], r[1]))

    m = matrix(off_rows, left, right)
    p = prefixes(m)

    row_recovery_errors = []
    for r in range(len(m)):
        for c in range(COLUMN_COUNT):
            row_recovery_errors.append((p[r + 1][c] - p[r][c]) - m[r][c])

    passage_recovery_errors = []
    for r in range(len(m) - 1):
        for c in range(COLUMN_COUNT):
            direct = m[r + 1][c] - m[r][c]
            second_difference = (
                (p[r + 2][c] - p[r + 1][c])
                - (p[r + 1][c] - p[r][c])
            )
            passage_recovery_errors.append(second_difference - direct)

    m_swap = [m[0], m[2], m[1], m[3], m[4]]
    p_swap = prefixes(m_swap)

    full_total_swap_error = max_abs(
        p[-1][c] - p_swap[-1][c] for c in range(COLUMN_COUNT)
    )
    prefix_cut_between_pair_difference = max_abs(
        p[2][c] - p_swap[2][c] for c in range(COLUMN_COUNT)
    )
    prefix_after_pair_swap_error = max_abs(
        p[3][c] - p_swap[3][c] for c in range(COLUMN_COUNT)
    )

    all_perms = list(itertools.permutations(range(len(m))))
    perm_total_error = mp.mpf("0")
    prefix_signatures = set()
    for perm in all_perms:
        pm = prefixes([m[i] for i in perm])
        perm_total_error = max(
            perm_total_error,
            max_abs(pm[-1][c] - p[-1][c] for c in range(COLUMN_COUNT)),
        )
        sig = []
        for r in range(1, len(pm)):
            for c in range(4):
                sig.append(mp.nstr(pm[r][c].real, 45))
                sig.append(mp.nstr(pm[r][c].imag, 45))
        prefix_signatures.add(tuple(sig))

    heights = [row[2] for row in off_rows]
    unique_heights = sorted(set(heights))
    achievable_strict_height_prefix_counts = sorted(
        {0}
        | {sum(1 for hh in heights if hh < h) for h in unique_heights}
        | {sum(1 for hh in heights if hh < h + mp.mpf("1e-30")) for h in unique_heights}
        | {len(heights)}
    )

    same_height_pair_indices = [
        i for i in range(len(off_rows) - 1)
        if off_rows[i][2] == off_rows[i + 1][2]
    ]

    on_heights = [r[2] for r in on_rows]
    on_height_counts = []
    for h in on_heights:
        on_height_counts.append(
            sum(1 for hh in on_heights if hh < h + mp.mpf("1e-30"))
        )

    result = {
        "experiment": "E032_ORDERED_PREFIX_FIDELITY",
        "proof_premise": False,
        "precision_dps": mp.mp.dps,
        "prime_columns": {
            "count": COLUMN_COUNT,
            "start_left_prime": left[0],
            "end_right_prime": right[-1],
            "family_counts": {
                "0": families.count(0),
                "2": families.count(2),
                "4": families.count(4),
            },
        },
        "off_control_rows_canonical_order": [
            {"label": label, "beta": num(beta), "height": num(gamma)}
            for label, beta, gamma in off_rows
        ],
        "checks": {
            "ordered_prefix_recovers_every_row": {
                "max_error": num(max_abs(row_recovery_errors)),
                "pass": max_abs(row_recovery_errors) < TOL,
            },
            "second_prefix_difference_recovers_every_adjacent_passage_profile": {
                "max_error": num(max_abs(passage_recovery_errors)),
                "pass": max_abs(passage_recovery_errors) < TOL,
            },
            "full_column_total_is_blind_to_same_height_row_swap": {
                "max_error": num(full_total_swap_error),
                "pass": full_total_swap_error < TOL,
            },
            "ordered_prefix_detects_same_height_row_swap_at_internal_cut": {
                "max_difference": num(prefix_cut_between_pair_difference),
                "pass": prefix_cut_between_pair_difference > mp.mpf("1e-20"),
            },
            "prefix_after_both_swapped_rows_returns_to_same_value": {
                "max_error": num(prefix_after_pair_swap_error),
                "pass": prefix_after_pair_swap_error < TOL,
            },
            "all_row_permutations_share_same_full_totals": {
                "permutation_count": len(all_perms),
                "max_error": num(perm_total_error),
                "pass": perm_total_error < TOL,
            },
            "ordered_prefix_histories_separate_all_tested_row_permutations": {
                "permutation_count": len(all_perms),
                "distinct_prefix_histories": len(prefix_signatures),
                "pass": len(prefix_signatures) == len(all_perms),
            },
            "height_only_cutoff_cannot_isolate_first_member_of_same_height_pair": {
                "same_height_adjacent_indices": same_height_pair_indices,
                "achievable_prefix_counts": achievable_strict_height_prefix_counts,
                "missing_prefix_count": 2,
                "pass": 2 not in achievable_strict_height_prefix_counts,
            },
            "canonical_order_does_isolate_both_same_height_members": {
                "canonical_pair_labels": [off_rows[1][0], off_rows[2][0]],
                "canonical_pair_betas": [num(off_rows[1][1]), num(off_rows[2][1])],
                "pass": (
                    off_rows[1][2] == off_rows[2][2]
                    and off_rows[1][1] < off_rows[2][1]
                ),
            },
            "on_control_height_count_increments_one_by_one": {
                "counts": on_height_counts,
                "pass": on_height_counts == [1, 2, 3, 4, 5],
            },
        },
        "diagnosis": {
            "individual_table_rows_present": True,
            "ordered_prefix_family_lossless_on_test": True,
            "full_collective_column_total_order_blind": True,
            "height_only_truncation_loses_same_height_internal_order": True,
            "candidate_next_formal_object": "ordered row-prefix projection C(r,c)",
            "candidate_passage_object": "adjacent row profile = row(r+1,c)-row(r,c)",
            "terminal_rh_proved": False,
        },
    }

    OUT.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
