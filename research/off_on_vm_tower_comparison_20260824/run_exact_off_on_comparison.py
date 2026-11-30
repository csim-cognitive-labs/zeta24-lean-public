#!/usr/bin/env python3
import argparse
import gzip
import json
from fractions import Fraction
from pathlib import Path


def ftext(value: Fraction) -> str:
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

    gamma = "gamma_hypothetical_nonzero"
    levels = (1, 2, 4, 8)
    primes = first_primes(100)
    defect = Fraction(1, 10)

    scenarios = {
        "OFF_QUARTET": (
            ("rho", Fraction(3, 5), 1, 1),
            ("one_minus_conj_rho", Fraction(2, 5), 1, 1),
            ("conj_rho", Fraction(3, 5), -1, 1),
            ("one_minus_rho", Fraction(2, 5), -1, 1),
        ),
        "ON_SIMPLE_PAIR": (
            ("on_simple_pos", Fraction(1, 2), 1, 1),
            ("on_simple_neg", Fraction(1, 2), -1, 1),
        ),
        "ON_COLLAPSED_DOUBLE_PAIR": (
            ("on_double_pos", Fraction(1, 2), 1, 2),
            ("on_double_neg", Fraction(1, 2), -1, 2),
        ),
    }

    raw_path = raw_dir / "OFF_ON_VM_TOWER_COMPARISON.jsonl.gz"
    row_count = 0
    with gzip.open(raw_path, "wt", encoding="utf-8") as handle:
        for prime_index, prime in enumerate(primes):
            context = {"prime_index": prime_index, "prime": prime, "pivot_prime": prime}
            for level in levels:
                cell = {}
                for scenario, members in scenarios.items():
                    for member_id, beta, gamma_sign, multiplicity in members:
                        centered = beta - Fraction(1, 2)
                        vm_full_exponent = -level * beta
                        vm_centered_exponent = -level * centered
                        explicit_numerator_exponent = level * beta
                        explicit_centered_exponent = level * centered
                        vm_phase = (
                            f"exp(-i*{level}*{gamma}*log({prime}))"
                            if gamma_sign == 1
                            else f"exp(+i*{level}*{gamma}*log({prime}))"
                        )
                        explicit_phase = (
                            f"exp(+i*{level}*{gamma}*log({prime}))"
                            if gamma_sign == 1
                            else f"exp(-i*{level}*{gamma}*log({prime}))"
                        )
                        base = {
                            "scenario": scenario,
                            "member_id": member_id,
                            "beta": ftext(beta),
                            "gamma_sign": gamma_sign,
                            "gamma_token": gamma,
                            "support_multiplicity": multiplicity,
                            "principal_part_residue": -multiplicity,
                            "prime_context": context,
                            "level": level,
                            "von_mangoldt_weight": f"log({prime})",
                            "is_observed_true_zero": False,
                        }
                        vm_row = {
                            **base,
                            "channel": "PRIME_SIDE_LOG_DERIVATIVE_CELL",
                            "full_radial_exponent": ftext(vm_full_exponent),
                            "centered_radial_exponent": ftext(vm_centered_exponent),
                            "phase_token": vm_phase,
                            "expression_token": f"log({prime})*({prime}^{level})^(-s)",
                        }
                        explicit_row = {
                            **base,
                            "channel": "ZERO_SIDE_INDIVIDUAL_EXPLICIT_CONTRIBUTION",
                            "numerator_radial_exponent": ftext(explicit_numerator_exponent),
                            "centered_numerator_exponent": ftext(explicit_centered_exponent),
                            "phase_token": explicit_phase,
                            "denominator_token": f"({ftext(beta)} + i*{gamma_sign}*{gamma})",
                            "expression_token": f"-({prime}^{level})^rho/rho",
                        }
                        cell[(scenario, member_id, "vm")] = vm_row
                        cell[(scenario, member_id, "explicit")] = explicit_row

                off_rho_vm = cell[("OFF_QUARTET", "rho", "vm")]
                off_mirror_vm = cell[("OFF_QUARTET", "one_minus_conj_rho", "vm")]
                on_vm = cell[("ON_COLLAPSED_DOUBLE_PAIR", "on_double_pos", "vm")]
                assert Fraction(off_rho_vm["centered_radial_exponent"]) == -level * defect
                assert Fraction(off_mirror_vm["centered_radial_exponent"]) == level * defect
                assert Fraction(on_vm["centered_radial_exponent"]) == 0

                off_rho_exp = cell[("OFF_QUARTET", "rho", "explicit")]
                off_mirror_exp = cell[("OFF_QUARTET", "one_minus_conj_rho", "explicit")]
                on_exp = cell[("ON_COLLAPSED_DOUBLE_PAIR", "on_double_pos", "explicit")]
                assert Fraction(off_rho_exp["centered_numerator_exponent"]) == level * defect
                assert Fraction(off_mirror_exp["centered_numerator_exponent"]) == -level * defect
                assert Fraction(on_exp["centered_numerator_exponent"]) == 0

                assert cell[("ON_COLLAPSED_DOUBLE_PAIR", "on_double_pos", "vm")]["support_multiplicity"] == 2
                assert cell[("ON_SIMPLE_PAIR", "on_simple_pos", "vm")]["support_multiplicity"] == 1
                assert len(scenarios["OFF_QUARTET"]) == 4
                assert len(scenarios["ON_COLLAPSED_DOUBLE_PAIR"]) == 2

                for row in cell.values():
                    handle.write(json.dumps(row, sort_keys=True) + "\n")
                    row_count += 1

    results = {
        "protocol": "EXACT_OFF_ON_VON_MANGOLDT_AND_TOWER_COMPARISON_NO_SUM_NO_FLOAT",
        "raw_row_count_metadata_only": row_count,
        "branch_or_channel_summation_used": False,
        "load_bearing_aggregation_used": False,
        "controls": {
            "primary_on_control": "ON_COLLAPSED_DOUBLE_PAIR",
            "on_simple_pair_is_multiplicity_matched": False,
            "on_double_pair_preserves_collapse_multiplicity": True,
            "multiplicity_expanded_into_fake_support_points": False,
        },
        "hypothesis_verdicts": {
            "H30_A_prime_side_vm_cell_comparison": "CONFIRMED_EXACT",
            "H30_B_zero_side_explicit_contribution_comparison": "CONFIRMED_EXACT",
            "H30_C_multiplicity_matched_collapse": "CONFIRMED_EXACT_STRUCTURAL_CONTROL",
            "H30_D_tower_comparison": "CONFIRMED_EXACT_REDUNDANCY_NOT_INDEPENDENCE",
            "H30_E_comparison_yields_contradiction": "REFUTED_FOR_CURRENT_LAWS",
        },
        "exact_comparison": {
            "off_vm_centered_exponents": "-m*d and +m*d at each height",
            "on_vm_centered_exponent": "0",
            "off_explicit_centered_numerator_exponents": "+m*d and -m*d at each height",
            "on_explicit_centered_numerator_exponent": "0",
            "off_support_at_each_height": "two distinct simple points",
            "on_double_support_at_each_height": "one critical point of multiplicity two",
            "tower_levels": "exact multiples of level one",
        },
        "consequence": {
            "off_and_on_are_exactly_distinguishable": True,
            "difference_is_prime_specific_exclusion": False,
            "tower_adds_independent_constraint": False,
            "contradiction_found": False,
            "rh_proved": False,
        },
    }
    with (output_dir / "RESULTS.json").open("w", encoding="utf-8") as handle:
        json.dump(results, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
