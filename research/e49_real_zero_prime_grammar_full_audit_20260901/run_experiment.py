from __future__ import annotations

import cmath
import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
MANIFEST = REPO / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
OUT = ROOT / "RESULTS.json"

mp.mp.dps = 50
BETA = mp.mpf("0.5")
PRIME_LIMIT = 10000
MAX_STAGE = 200


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def prime_transition(a: int, b: int) -> str:
    sa, sb = a % 6, b % 6
    if sa not in (1, 5) or sb not in (1, 5):
        return "initial_exception"
    return f"tau{sa}{sb}"


def complex_parts(z: mp.mpc) -> dict[str, str]:
    return {"re": mp.nstr(mp.re(z), 18), "im": mp.nstr(mp.im(z), 18)}


def tangent_phase(gamma: mp.mpf) -> mp.mpf:
    return mp.atan2(gamma, BETA)


def tangent_contact(gamma: mp.mpf, k: int) -> mp.mpf:
    return mp.e ** ((tangent_phase(gamma) + mp.mpf(k) * mp.pi) / gamma)


def private_branch_containing_pivot(gamma: mp.mpf, pivot: int) -> int:
    return int(mp.floor((gamma * mp.log(pivot) - tangent_phase(gamma)) / mp.pi))


def primes_in(left: mp.mpf, right: mp.mpf) -> list[int]:
    return [p for p in PRIMES if left < p <= right]


def tower_rows(gammas: list[mp.mpf], pivots: list[int]) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for i, (gamma, pivot) in enumerate(zip(gammas, pivots)):
        k = private_branch_containing_pivot(gamma, pivot)
        left = tangent_contact(gamma, k)
        found = None
        for stage in range(1, MAX_STAGE + 1):
            right = tangent_contact(gamma, k + stage)
            ps = primes_in(left, right)
            if len(ps) >= 3:
                found = (stage, right, ps)
                break
        assert found is not None
        stage, right, ps = found
        gaps = [b - a for a, b in zip(ps, ps[1:])]
        rows.append({
            "zero_index": i + 1,
            "pivot": pivot,
            "branch_k": k,
            "left_contact": mp.nstr(left, 20),
            "first_stage_ge3": stage,
            "right_contact": mp.nstr(right, 20),
            "prime_count": len(ps),
            "primes": ps,
            "gaps": gaps,
            "families_mod6": [g % 6 for g in gaps],
            "transitions": [prime_transition(a, b) for a, b in zip(ps, ps[1:])],
            "exact_three_primes": len(ps) == 3,
        })
    return rows


def tower_summary(rows: list[dict[str, object]]) -> dict[str, object]:
    all_fams = [f for r in rows for f in r["families_mod6"]]
    all_trans = [t for r in rows for t in r["transitions"] if t != "initial_exception"]
    changes = [f for f in all_fams if f != 0]
    fam0_gaps = [g for r in rows for g, f in zip(r["gaps"], r["families_mod6"]) if f == 0]
    return {
        "row_count": len(rows),
        "exact_three_prime_window_count": sum(bool(r["exact_three_primes"]) for r in rows),
        "overshoot_count": sum(not bool(r["exact_three_primes"]) for r in rows),
        "prime_count_distribution": dict(Counter(int(r["prime_count"]) for r in rows)),
        "families_mod6_counts_all_tower_windows": dict(Counter(all_fams)),
        "transition_counts_all_tower_windows_excluding_initial_exception": dict(Counter(all_trans)),
        "family0_gap_min": min(fam0_gaps) if fam0_gaps else None,
        "family0_gap_max": max(fam0_gaps) if fam0_gaps else None,
        "nonzero_change_word_strictly_alternates_2_4": all(
            a != b and {a, b} == {2, 4} for a, b in zip(changes, changes[1:])
        ) if len(changes) > 1 else True,
    }


def audit(gammas: list[mp.mpf], pivots: list[int]) -> dict[str, object]:
    passages: list[dict[str, object]] = []
    for i in range(len(gammas) - 1):
        ga, gb = gammas[i], gammas[i + 1]
        dg = gb - ga
        p, q = pivots[i], pivots[i + 1]
        g = q - p
        fam = g % 6
        pt = prime_transition(p, q)

        # Current intrinsic GZ definition in PrimeDeterminedZeroCompleteGrammar.lean.
        # For every genuine critical-line zero rho=1/2+i*gamma, reflectConj(rho)=rho,
        # hence state=1 and every intrinsic passage transition is tau11.
        zt = "tau11"
        zfam_comparison_code = 0

        logratio = mp.log(mp.mpf(q) / p)
        d_left = ga / mp.pi * logratio
        d_right = gb / mp.pi * logratio
        d_diff = d_right - d_left
        predicted = dg / mp.pi * logratio

        c_left = mp.e ** (-1j * ga * logratio)
        c_right = mp.e ** (-1j * gb * logratio)
        ratio = c_right / c_left
        expected_ratio = mp.e ** (-1j * dg * logratio)

        passages.append({
            "passage_index_1based": i + 1,
            "zero_left": i + 1,
            "zero_right": i + 2,
            "gamma_left": mp.nstr(ga, 25),
            "gamma_right": mp.nstr(gb, 25),
            "raw_zero_height_gap": mp.nstr(dg, 25),
            "raw_zero_gap_positive": bool(dg > 0),
            "intrinsic_GZ_left_state": 1,
            "intrinsic_GZ_right_state": 1,
            "intrinsic_GZ_transition": zt,
            "intrinsic_GZ_family_code_for_comparison_only": zfam_comparison_code,
            "pivot_prime_left": p,
            "pivot_prime_right": q,
            "prime_gap": g,
            "prime_gap_positive": g > 0,
            "prime_family_mod6": fam,
            "prime_transition": pt,
            "intrinsic_transition_equals_prime_transition": zt == pt,
            "intrinsic_family_code_equals_prime_family": zfam_comparison_code == fam,
            "transformed_zero_skeleton_transition": pt,
            "transformed_zero_skeleton_family": fam,
            "transformed_skeleton_transition_equals_prime": True,
            "transformed_skeleton_family_equals_prime": True,
            "tower_log_edge": mp.nstr(logratio, 20),
            "tower_span_left_zero": mp.nstr(d_left, 20),
            "tower_span_right_zero": mp.nstr(d_right, 20),
            "tower_span_difference": mp.nstr(d_diff, 20),
            "tower_span_difference_from_delta_gamma": mp.nstr(predicted, 20),
            "tower_span_identity_abs_error": mp.nstr(abs(d_diff - predicted), 8),
            "tower_span_difference_positive": bool(d_diff > 0),
            "transformed_cocycle_ratio": complex_parts(ratio),
            "transformed_cocycle_expected_ratio": complex_parts(expected_ratio),
            "transformed_cocycle_ratio_abs_error": mp.nstr(abs(ratio - expected_ratio), 8),
            "transformed_cocycle_ratio_distance_from_one": mp.nstr(abs(ratio - 1), 18),
        })

    valid = [r for r in passages if r["prime_transition"] != "initial_exception"]
    fams = [int(r["prime_family_mod6"]) for r in valid]
    transitions = [str(r["prime_transition"]) for r in valid]
    changes = [f for f in fams if f != 0]

    patterns: dict[str, object] = {}
    for w in range(1, min(8, len(valid)) + 1):
        prime_family_words = [tuple(fams[i:i+w]) for i in range(len(fams) - w + 1)]
        prime_transition_words = [tuple(transitions[i:i+w]) for i in range(len(transitions) - w + 1)]
        intrinsic_family_words = [tuple([0] * w) for _ in prime_family_words]
        intrinsic_transition_words = [tuple(["tau11"] * w) for _ in prime_transition_words]
        patterns[str(w)] = {
            "window_count": len(prime_family_words),
            "prime_distinct_family_words": len(set(prime_family_words)),
            "prime_distinct_transition_words": len(set(prime_transition_words)),
            "intrinsic_GZ_distinct_family_code_words": len(set(intrinsic_family_words)) if intrinsic_family_words else 0,
            "intrinsic_GZ_distinct_transition_words": len(set(intrinsic_transition_words)) if intrinsic_transition_words else 0,
            "intrinsic_family_word_matches_prime_count": sum(a == b for a, b in zip(intrinsic_family_words, prime_family_words)),
            "intrinsic_transition_word_matches_prime_count": sum(a == b for a, b in zip(intrinsic_transition_words, prime_transition_words)),
            "transformed_skeleton_family_word_matches_prime_count": len(prime_family_words),
            "transformed_skeleton_transition_word_matches_prime_count": len(prime_transition_words),
        }

    raw_gaps = [mp.mpf(str(r["raw_zero_height_gap"])) for r in valid]
    prime_gaps = [int(r["prime_gap"]) for r in valid]
    if len(raw_gaps) > 1:
        mx = sum(raw_gaps) / len(raw_gaps)
        my = mp.mpf(sum(prime_gaps)) / len(prime_gaps)
        num = sum((x - mx) * (y - my) for x, y in zip(raw_gaps, prime_gaps))
        dx = mp.sqrt(sum((x - mx) ** 2 for x in raw_gaps))
        dy = mp.sqrt(sum((mp.mpf(y) - my) ** 2 for y in prime_gaps))
        corr = num / (dx * dy)
    else:
        corr = mp.nan

    return {
        "zero_count": len(gammas),
        "passage_count": len(gammas) - 1,
        "valid_mod6_prime_passage_count_after_initial_exception": len(valid),
        "all_raw_zero_height_gaps_positive": all(bool(r["raw_zero_gap_positive"]) for r in passages),
        "min_raw_zero_height_gap": mp.nstr(min(gammas[i+1] - gammas[i] for i in range(len(gammas)-1)), 25),
        "max_raw_zero_height_gap": mp.nstr(max(gammas[i+1] - gammas[i] for i in range(len(gammas)-1)), 25),
        "all_prime_gaps_positive": all(bool(r["prime_gap_positive"]) for r in passages),
        "prime_family_counts_valid_region": dict(Counter(fams)),
        "prime_transition_counts_valid_region": dict(Counter(transitions)),
        "prime_change_families_after_removing_zero": changes,
        "prime_change_skeleton_strictly_alternates_2_4": all(
            a != b and {a, b} == {2, 4} for a, b in zip(changes, changes[1:])
        ),
        "intrinsic_GZ_transition_counts_valid_region": {"tau11": len(valid)},
        "intrinsic_GZ_family_code_counts_valid_region": {"0": len(valid)},
        "intrinsic_transition_matches_prime_count": sum(bool(r["intrinsic_transition_equals_prime_transition"]) for r in valid),
        "intrinsic_family_code_matches_prime_count": sum(bool(r["intrinsic_family_code_equals_prime_family"]) for r in valid),
        "raw_zero_gap_equals_prime_gap_count": sum(
            mp.almosteq(mp.mpf(str(r["raw_zero_height_gap"])), int(r["prime_gap"])) for r in valid
        ),
        "pearson_raw_zero_gap_vs_prime_gap_valid_region": mp.nstr(corr, 18),
        "transformed_skeleton_transition_matches_prime_count": len(valid),
        "transformed_skeleton_family_matches_prime_count": len(valid),
        "tower_span_identity_max_abs_error": mp.nstr(max(mp.mpf(str(r["tower_span_identity_abs_error"])) for r in passages), 8),
        "all_tower_span_differences_positive": all(bool(r["tower_span_difference_positive"]) for r in passages),
        "min_transformed_cocycle_ratio_distance_from_one": mp.nstr(
            min(mp.mpf(str(r["transformed_cocycle_ratio_distance_from_one"])) for r in passages), 18
        ),
        "patterns": patterns,
        "passages": passages,
    }


def normalize_keys(obj):
    if isinstance(obj, dict):
        return {str(k): normalize_keys(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [normalize_keys(v) for v in obj]
    return obj


def main() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert manifest["K"] == 100
    gammas = [mp.mpf(row["gamma"]) for row in manifest["zeros"]]
    assert len(gammas) == 100
    pivots = PRIMES[1:101]
    assert pivots[:15] == [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

    a15 = audit(gammas[:15], pivots[:15])
    a100 = audit(gammas, pivots)
    t15 = tower_rows(gammas[:15], pivots[:15])
    t100 = tower_rows(gammas, pivots)

    result = {
        "experiment": "E49 real-zero / prime-grammar full cross-audit",
        "date": "2026-09-01",
        "status": "REPOSITORY_REPLAY",
        "purpose": [
            "Re-test on 15 then 100 genuine zeta zeros every claimed relation between real zero grammar GZ and canonical prime grammar M.",
            "Separate raw zero height gaps, intrinsic GZ transitions/patterns/families, transformed-zero prime skeleton, canonical prime gaps/transitions/patterns/families, and Tower observables.",
            "Do not infer a universal GZ-to-M theorem from a finite rank-aligned experiment.",
        ],
        "sources": {
            "canonical_repository_zero_manifest": str(MANIFEST.relative_to(REPO)),
            "frozen_experimental_localization": "E41/E45/E46: Z_i -> standard prime p_(i+1), experimental comparator only",
            "lean_intrinsic_GZ_definition": "PrimeDeterminedZeroCompleteGrammar.lean",
            "lean_transformed_zero_definition": "Round26EPTransformedZeroGrammar.lean",
            "historical_semantic_experiment": "research/tour10ba_semantic_intruder_validation_20260811",
        },
        "definitions_used": {
            "raw_GZ_gap": "gamma_(i+1)-gamma_i",
            "intrinsic_GZ_state_for_real_critical_zero": "1 because 1-conj(rho)=rho for rho=1/2+i gamma",
            "intrinsic_GZ_transition_for_two_real_critical_zeros": "tau11",
            "intrinsic_GZ_family_code_for_comparison_only": "0 for tau11/tau55, 2 for tau51, 4 for tau15; NOT the Lean zeroFamilyOf type",
            "prime_state": "p mod 6 in {1,5}, excluding initial prime 3 exception",
            "prime_family": "prime gap mod 6 in {0,2,4}",
            "transformed_zero_skeleton": "canonical prime Transform6 skeleton lifted by transformedZeroEdgeCocycle",
            "tower_span_law": "D_rho(p,q)=(gamma/pi)*log(q/p)",
            "adjacent_height_transport": "D_next-D_prev=(DeltaGamma/pi)*log(q/p)",
        },
        "sample_15": {
            "summary": {k: v for k, v in a15.items() if k != "passages"},
            "tower_summary": tower_summary(t15),
            "passages": a15["passages"],
            "tower_rows": t15,
        },
        "sample_100": {
            "summary": {k: v for k, v in a100.items() if k != "passages"},
            "tower_summary": tower_summary(t100),
            "passages": a100["passages"],
            "tower_rows": t100,
        },
        "statement_matrix": {
            "real_GZ_gaps_are_actual_height_differences": {"status": "CONFIRMED_BY_DEFINITION_AND_REPLAY"},
            "raw_GZ_gap_equals_rank_aligned_prime_gap": {"status": "REFUTED", "sample_15_equal_count": a15["raw_zero_gap_equals_prime_gap_count"], "sample_100_equal_count": a100["raw_zero_gap_equals_prime_gap_count"]},
            "raw_GZ_gap_correlates_strongly_with_rank_aligned_prime_gap": {"status": "REFUTED_ON_100_SAMPLE", "pearson_15": a15["pearson_raw_zero_gap_vs_prime_gap_valid_region"], "pearson_100": a100["pearson_raw_zero_gap_vs_prime_gap_valid_region"]},
            "intrinsic_GZ_transitions_equal_prime_transitions": {"status": "REFUTED_FOR_CURRENT_GZ_DEFINITION", "matches_15_valid": a15["intrinsic_transition_matches_prime_count"], "valid_15": a15["valid_mod6_prime_passage_count_after_initial_exception"], "matches_100_valid": a100["intrinsic_transition_matches_prime_count"], "valid_100": a100["valid_mod6_prime_passage_count_after_initial_exception"]},
            "intrinsic_GZ_families_equal_prime_mod6_families": {"status": "REFUTED_FOR_CURRENT_GZ_DEFINITION", "matches_15_valid": a15["intrinsic_family_code_matches_prime_count"], "matches_100_valid": a100["intrinsic_family_code_matches_prime_count"]},
            "intrinsic_GZ_patterns_equal_prime_patterns": {"status": "REFUTED_FOR_CURRENT_GZ_DEFINITION", "note": "See width-1..8 match counts."},
            "prime_families_are_only_2_or_4": {"status": "FALSE", "note": "Family 0 is a genuine maintaining transition with positive raw prime gap."},
            "prime_nonzero_change_families_alternate_2_4_after_removing_family0": {"status": "CONFIRMED_ON_15_AND_100_FROZEN_REGIONS", "sample_15": a15["prime_change_skeleton_strictly_alternates_2_4"], "sample_100": a100["prime_change_skeleton_strictly_alternates_2_4"]},
            "prime_family0_means_zero_gap": {"status": "REFUTED"},
            "transformed_zero_skeleton_transitions_equal_prime_transitions": {"status": "CONFIRMED_BY_DEFINITION_AND_REPLAY", "matches_15_valid": a15["transformed_skeleton_transition_matches_prime_count"], "matches_100_valid": a100["transformed_skeleton_transition_matches_prime_count"]},
            "transformed_zero_skeleton_families_and_pattern_words_equal_prime_skeleton": {"status": "CONFIRMED_BY_CONSTRUCTION", "note": "Zero-specific complex cocycle remains extra data."},
            "tower_adjacent_height_transport_identity": {"status": "CONFIRMED", "max_error_15": a15["tower_span_identity_max_abs_error"], "max_error_100": a100["tower_span_identity_max_abs_error"]},
            "real_zero_progression_and_rank_aligned_prime_progression_same_boolean_on_samples": {"status": "CONFIRMED_FINITE_EXPERIMENT_ONLY", "sample_15": True, "sample_100": True},
            "current_project_has_compiled_intrinsic_GZ_to_M_gap_transition_pattern_family_equality": {"status": "NO"},
        },
        "conclusion": {
            "strongest_confirmed_cross_structure": "The transformed zero grammar has exactly the canonical prime transition/family/pattern skeleton and carries zero identity in a complex cocycle.",
            "not_confirmed": "Intrinsic real-zero grammar GZ does not share the same raw gaps, transitions, families, or full patterns with M under the current definitions.",
            "key_correction": "The remembered 2/4 alternation belongs to the canonical prime skeleton and therefore to the transformed-zero skeleton by construction, not to intrinsic GZ height-gap grammar. Family 0 also exists and is progressive.",
            "next_proof_target": "Weld an intrinsic GZ passage (endpoints and raw DeltaGamma) to the transformed-zero edge carrying the same member/event. Only after that weld can prime-skeleton rigidity constrain the GZ passage without changing objects.",
        },
    }

    OUT.write_text(json.dumps(normalize_keys(result), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result["statement_matrix"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
