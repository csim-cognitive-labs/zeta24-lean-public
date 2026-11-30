#!/usr/bin/env python3
from __future__ import annotations

import json
import math
from collections import Counter
from decimal import Decimal, getcontext
from pathlib import Path

N = 1_000_000
EXPECTED_CENSUS_GAP_ALPHABET = 78
EXPECTED_CENSUS_SHA256 = "d4e30bf6334d9a8f6f6a8ef31ac172994380956145c1a9f40c91694e32f3b604"

ZERO_HEIGHTS = [
    Decimal("14.134725141734693790457251983562470270784257115699"),
    Decimal("21.022039638771554992628479593896902777334340524903"),
    Decimal("25.010857580145688763213790992562821818659549672558"),
    Decimal("30.424876125859513210311897530584091320181560023715"),
    Decimal("32.935061587739189690662368964074903488812715603517"),
]


def first_n_primes(n: int) -> list[int]:
    limit = 15 if n < 6 else int(n * (math.log(n) + math.log(math.log(n))) + 100)
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            count = ((limit - start) // p) + 1
            sieve[start : limit + 1 : p] = b"\x00" * count
    primes = [i for i, is_prime in enumerate(sieve) if is_prime]
    if len(primes) < n:
        raise RuntimeError("prime upper bound unexpectedly too small")
    return primes[:n]


def prime_transition_ok(a: int, b: int) -> bool:
    gap = b - a
    family = gap % 6
    sa, sb = a % 6, b % 6
    return (
        (family == 0 and sb == sa)
        or (family == 2 and sa == 5 and sb == 1)
        or (family == 4 and sa == 1 and sb == 5)
    )


def pattern_stats(states: list[int], families: list[int], length: int) -> dict[str, int | bool]:
    counts: Counter[tuple[int, tuple[int, ...]]] = Counter()
    for i in range(len(families) - length + 1):
        counts[(states[i], tuple(families[i : i + length]))] += 1
    expected = 2 ** (length + 1)
    return {
        "windows": len(families) - length + 1,
        "distinct_observed": len(counts),
        "logically_admissible": expected,
        "all_admissible_observed": len(counts) == expected,
        "min_occurrences": min(counts.values()),
        "max_occurrences": max(counts.values()),
    }


def count_family_word(families: list[int], word: tuple[int, ...]) -> int:
    width = len(word)
    return sum(tuple(families[i : i + width]) == word for i in range(len(families) - width + 1))


def prime_block(block: list[int]) -> dict[str, object]:
    states = [p % 6 for p in block]
    gaps = [b - a for a, b in zip(block, block[1:])]
    families = [g % 6 for g in gaps]
    return {
        "primes": block,
        "states": states,
        "gaps": gaps,
        "families": families,
        "transitions": [[a, b] for a, b in zip(states, states[1:])],
        "all_transitions_valid": all(prime_transition_ok(a, b) for a, b in zip(block, block[1:])),
    }


def ordered_members(members: list[tuple[Decimal, Decimal, str]]) -> list[tuple[Decimal, Decimal, str]]:
    return sorted(members, key=lambda x: (x[1], x[0], x[2]))


def height_gaps(members: list[tuple[Decimal, Decimal, str]]) -> list[Decimal]:
    members = ordered_members(members)
    return [members[i + 1][1] - members[i][1] for i in range(len(members) - 1)]


def zero_gap_findings(members: list[tuple[Decimal, Decimal, str]]) -> list[dict[str, object]]:
    members = ordered_members(members)
    findings = []
    for i, (left, right) in enumerate(zip(members, members[1:])):
        gap = right[1] - left[1]
        if left != right and gap == 0:
            findings.append(
                {
                    "passage_index": i,
                    "left_id": left[2],
                    "right_id": right[2],
                    "height": str(left[1]),
                    "height_gap": str(gap),
                }
            )
    return findings


def rank_alignment(zero_members: list[tuple[Decimal, Decimal, str]], prime_members: list[int]) -> dict[str, object]:
    z = ordered_members(zero_members)
    zg = height_gaps(zero_members)
    pg = [b - a for a, b in zip(prime_members, prime_members[1:])]
    if len(z) != len(prime_members):
        return {
            "same_member_count": False,
            "same_passage_count": False,
            "accepted_by_R11": False,
            "reason": "member-count mismatch",
        }
    places = []
    for i, (z_gap, p_gap) in enumerate(zip(zg, pg)):
        places.append(
            {
                "index": i,
                "zero_left": z[i][2],
                "zero_right": z[i + 1][2],
                "zero_height_gap": str(z_gap),
                "prime_left": prime_members[i],
                "prime_right": prime_members[i + 1],
                "prime_gap": p_gap,
                "prime_family": p_gap % 6,
                "zero_progresses": z_gap > 0,
                "prime_progresses": p_gap > 0,
                "R11_valid": z_gap > 0 and p_gap > 0,
            }
        )
    return {
        "same_member_count": True,
        "same_passage_count": len(zg) == len(pg),
        "accepted_by_R11": all(place["R11_valid"] for place in places),
        "places": places,
    }


def main() -> None:
    getcontext().prec = 60

    primes = first_n_primes(N)
    all_gaps = [b - a for a, b in zip(primes, primes[1:])]

    grammar_primes = primes[2:]
    states = [p % 6 for p in grammar_primes]
    gaps = [b - a for a, b in zip(grammar_primes, grammar_primes[1:])]
    families = [g % 6 for g in gaps]

    family_counts = Counter(families)
    transition_counts = Counter((a, b) for a, b in zip(states, states[1:]))
    violations = [i for i, (a, b) in enumerate(zip(grammar_primes, grammar_primes[1:])) if not prime_transition_ok(a, b)]

    family_raw_gap_stats = {}
    for family in (0, 2, 4):
        raw = [g for g, f in zip(gaps, families) if f == family]
        family_raw_gap_stats[str(family)] = {
            "count": len(raw),
            "min": min(raw),
            "max": max(raw),
            "distinct_raw_gaps": len(set(raw)),
        }

    changes = [f for f in families if f != 0]
    patterns = {str(length): pattern_stats(states, families, length) for length in range(1, 9)}

    real_zeros = [(Decimal("0.5"), h, f"z{i + 1}") for i, h in enumerate(ZERO_HEIGHTS)]
    gamma2 = ZERO_HEIGHTS[1]
    synthetic_full = [
        real_zeros[0],
        (Decimal("0.4"), gamma2, "z2_offline_left"),
        (Decimal("0.6"), gamma2, "z2_offline_mirror"),
        real_zeros[2], real_zeros[3], real_zeros[4],
    ]
    synthetic_same_card = synthetic_full[:-1]

    p5 = [5, 7, 11, 13, 17]
    p6 = [5, 7, 11, 13, 17, 19]
    p5_family0 = [19, 23, 29, 31, 37]

    results = {
        "status": "EXPERIMENTAL_SEMANTIC_VALIDATION_NOT_PROOF",
        "input": {
            "prime_count": N,
            "computed_last_prime": primes[-1],
            "computed_gap_alphabet_size": len(set(all_gaps)),
            "repo_census_expected_gap_alphabet_size": EXPECTED_CENSUS_GAP_ALPHABET,
            "repo_census_sha256": EXPECTED_CENSUS_SHA256,
            "five_zero_heights": [str(h) for h in ZERO_HEIGHTS],
        },
        "P1_prime_progression": {
            "transitions_checked": len(gaps),
            "all_gaps_positive": all(g > 0 for g in gaps),
            "min_gap_after_initial_cases": min(gaps),
        },
        "P2_limited_transitions": {
            "families_observed": sorted(set(families)),
            "family_counts": {str(k): family_counts[k] for k in (0, 2, 4)},
            "transition_counts": {f"{a}->{b}": count for (a, b), count in sorted(transition_counts.items())},
            "violations": len(violations),
            "all_rules_valid": not violations,
        },
        "P3_family_zero_is_positive_progression": family_raw_gap_stats,
        "P4_change_skeleton": {
            "change_count": len(changes),
            "strictly_alternates_2_4": all(a != b for a, b in zip(changes, changes[1:])),
            "change_family_counts": {"2": changes.count(2), "4": changes.count(4)},
        },
        "P5_patterns": {
            "length_1_to_8": patterns,
            "family_word_2_4_2_4_occurrences": count_family_word(families, (2, 4, 2, 4)),
            "family_word_4_0_2_0_occurrences": count_family_word(families, (4, 0, 2, 0)),
            "P5_example": prime_block(p5),
            "P6_example": prime_block(p6),
            "P5_family0_at_intruder_rank_example": prime_block(p5_family0),
        },
        "Z0_real_five_zero_control": {
            "members": len(real_zeros),
            "height_gaps": [str(g) for g in height_gaps(real_zeros)],
            "all_height_gaps_positive": all(g > 0 for g in height_gaps(real_zeros)),
            "zero_gap_findings": zero_gap_findings(real_zeros),
        },
        "Z1_synthetic_offline_pair_full": {
            "members": len(synthetic_full),
            "height_gaps": [str(g) for g in height_gaps(synthetic_full)],
            "zero_gap_findings": zero_gap_findings(synthetic_full),
            "alignment_to_P6": rank_alignment(synthetic_full, p6),
        },
        "Z2_synthetic_offline_pair_same_cardinality": {
            "members": len(synthetic_same_card),
            "height_gaps": [str(g) for g in height_gaps(synthetic_same_card)],
            "zero_gap_findings": zero_gap_findings(synthetic_same_card),
            "alignment_to_P5": rank_alignment(synthetic_same_card, p5),
        },
        "R0_real_control_rank_alignment": rank_alignment(real_zeros, p5),
        "R1_family0_repair_test": rank_alignment(synthetic_same_card, p5_family0),
    }

    verdict = {
        "P1_pass": results["P1_prime_progression"]["all_gaps_positive"],
        "P2_pass": results["P2_limited_transitions"]["all_rules_valid"] and results["P2_limited_transitions"]["families_observed"] == [0, 2, 4],
        "P3_pass": results["P3_family_zero_is_positive_progression"]["0"]["min"] > 0,
        "P4_pass": results["P4_change_skeleton"]["strictly_alternates_2_4"],
        "P5_pass": all(v["all_admissible_observed"] for v in patterns.values()),
        "Z0_pass": not results["Z0_real_five_zero_control"]["zero_gap_findings"],
        "Z1_intruder_detected": bool(results["Z1_synthetic_offline_pair_full"]["zero_gap_findings"]) and not results["Z1_synthetic_offline_pair_full"]["alignment_to_P6"]["accepted_by_R11"],
        "Z2_intruder_detected_at_same_cardinality": bool(results["Z2_synthetic_offline_pair_same_cardinality"]["zero_gap_findings"]) and not results["Z2_synthetic_offline_pair_same_cardinality"]["alignment_to_P5"]["accepted_by_R11"],
        "R0_control_alignment_pass": results["R0_real_control_rank_alignment"]["accepted_by_R11"],
        "R1_family0_cannot_absorb_zero_gap": not results["R1_family0_repair_test"]["accepted_by_R11"] and results["R1_family0_repair_test"]["places"][1]["prime_family"] == 0 and results["R1_family0_repair_test"]["places"][1]["prime_gap"] > 0,
        "B_C_general_proof_status": "OPEN_NOT_PROVED_BY_EXPERIMENT",
    }
    verdict["all_experimental_checks_pass"] = all(v is True for k, v in verdict.items() if k != "B_C_general_proof_status")
    results["semantic_verdict"] = verdict

    out = Path(__file__).with_name("RESULTS.json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(verdict, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
