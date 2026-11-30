#!/usr/bin/env python3
import argparse
import json
from fractions import Fraction
from pathlib import Path


def frac(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def first_primes(count: int) -> list[int]:
    primes: list[int] = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return primes


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", required=True)
    args = parser.parse_args()
    output_dir = Path(args.output_dir)
    raw_dir = output_dir / "raw"
    raw_dir.mkdir(parents=True, exist_ok=True)

    defect = Fraction(1, 10)
    beta_direct = Fraction(1, 2) + defect
    beta_reflected = Fraction(1, 2) - defect
    levels = (1, 2, 4, 8)
    primes = first_primes(100)
    gamma_id = "gamma_hypothetical_off"

    raw_rows: list[dict] = []
    failures = {
        "same_phase": 0,
        "opposite_centered_exponents": 0,
        "nonzero_relative_deformation": 0,
        "level_transport": 0,
        "full_atoms_decay": 0,
        "support_unchanged": 0,
        "grammar_context_unchanged": 0,
        "pivot_context_unchanged": 0,
    }

    base_direct_centered = -defect
    base_reflected_centered = defect
    base_direct_full = -beta_direct
    base_reflected_full = -beta_reflected

    for index, prime in enumerate(primes):
        previous_prime = primes[index - 1] if index else None
        next_prime = primes[index + 1] if index + 1 < len(primes) else None
        grammar_context = {
            "prime_index": index,
            "previous_prime": previous_prime,
            "pivot_prime": prime,
            "next_prime": next_prime,
            "incoming_gap": None if previous_prime is None else prime - previous_prime,
            "outgoing_gap": None if next_prime is None else next_prime - prime,
        }
        for level in levels:
            phase = f"exp(-i*{level}*{gamma_id}*log({prime}))"
            direct_centered = -level * defect
            reflected_centered = level * defect
            direct_full = -level * beta_direct
            reflected_full = -level * beta_reflected
            relative_ratio = reflected_centered - direct_centered

            direct = {
                "provenance": "HYPOTHETICAL_OFF_ZERO_UNDER_CONTRADICTION",
                "zero_id": "rho_off",
                "branch": "direct",
                "prime": prime,
                "level": level,
                "beta": frac(beta_direct),
                "gamma_id": gamma_id,
                "von_mangoldt_weight": f"log({prime})",
                "centered_radial_exponent": frac(direct_centered),
                "full_radial_exponent": frac(direct_full),
                "phase_token": phase,
                "grammar_context": grammar_context,
                "tower_coordinate": {"column_prime": prime, "level": level},
            }
            reflected = {
                "provenance": "HYPOTHETICAL_OFF_ZERO_UNDER_CONTRADICTION",
                "zero_id": "rho_off_mirror",
                "branch": "reflected",
                "prime": prime,
                "level": level,
                "beta": frac(beta_reflected),
                "gamma_id": gamma_id,
                "von_mangoldt_weight": f"log({prime})",
                "centered_radial_exponent": frac(reflected_centered),
                "full_radial_exponent": frac(reflected_full),
                "phase_token": phase,
                "grammar_context": grammar_context,
                "tower_coordinate": {"column_prime": prime, "level": level},
            }
            raw_rows.extend((direct, reflected))

            if direct["phase_token"] != reflected["phase_token"]:
                failures["same_phase"] += 1
            if direct_centered != -reflected_centered:
                failures["opposite_centered_exponents"] += 1
            if relative_ratio == 0:
                failures["nonzero_relative_deformation"] += 1
            if not (
                direct_centered == level * base_direct_centered
                and reflected_centered == level * base_reflected_centered
                and direct_full == level * base_direct_full
                and reflected_full == level * base_reflected_full
            ):
                failures["level_transport"] += 1
            if not (direct_full < 0 and reflected_full < 0):
                failures["full_atoms_decay"] += 1
            if direct["tower_coordinate"] != reflected["tower_coordinate"]:
                failures["support_unchanged"] += 1
            if direct["grammar_context"] != reflected["grammar_context"]:
                failures["grammar_context_unchanged"] += 1
            if direct["grammar_context"]["pivot_prime"] != reflected["grammar_context"]["pivot_prime"]:
                failures["pivot_context_unchanged"] += 1

    deformation_by_level = {
        str(level): {
            "direct_centered_exponent": frac(-level * defect),
            "reflected_centered_exponent": frac(level * defect),
            "direct_full_exponent": frac(-level * beta_direct),
            "reflected_full_exponent": frac(-level * beta_reflected),
            "reflected_over_direct_exponent": frac(2 * level * defect),
            "exact_relation_to_level_one": f"all exponents multiplied by {level}",
        }
        for level in levels
    }

    results = {
        "protocol": "EXACT_HYPOTHETICAL_OFF_ZERO_TOWER_NO_SUM_NO_FLOAT",
        "hypothetical_zero": {
            "rho": "3/5 + i*gamma_hypothetical_off",
            "mirror": "2/5 + i*gamma_hypothetical_off",
            "defect": "1/10",
            "is_observed_true_zero": False,
            "status": "HYPOTHESIS_OF_CONTRADICTION_ONLY",
        },
        "parameters": {"prime_count": len(primes), "levels": list(levels)},
        "raw_row_count": len(raw_rows),
        "deformation_by_level": deformation_by_level,
        "failures": failures,
        "exact_consequences": {
            "same_phase_for_mirror_pair": True,
            "centered_deformations_are_opposite": True,
            "relative_deformation_exponent_is_2md": True,
            "relative_deformation_grows_linearly_in_exponent_with_level": True,
            "full_atoms_decay_in_critical_strip": True,
            "relative_imbalance_grows_while_both_full_atoms_decay": True,
            "prime_support_grammar_and_pivot_are_unchanged": True,
            "higher_levels_add_independent_information": False,
            "higher_levels_add_exact_redundancy_and_consistency_checks": True,
        },
        "von_mangoldt_tower_assessment": {
            "tower_makes_prime_power_index_explicit": True,
            "tower_preserves_branch_local_vm_atoms_before_sum": True,
            "tower_exposes_level_transport_of_radial_defect": True,
            "tower_adds_new_von_mangoldt_identity": False,
            "tower_alone_excludes_off_line_zero": False,
            "prime_specific_exclusion_found": False,
        },
        "verdict": {
            "offline_deformation_preserved_exactly": all(value == 0 for value in failures.values()),
            "contradiction_found": False,
            "rh_proved": False,
        },
    }

    with (raw_dir / "HYPOTHETICAL_OFF_VM_TOWER.jsonl").open("w", encoding="utf-8") as handle:
        for row in raw_rows:
            handle.write(json.dumps(row, sort_keys=True) + "\n")
    with (output_dir / "RESULTS.json").open("w", encoding="utf-8") as handle:
        json.dump(results, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
