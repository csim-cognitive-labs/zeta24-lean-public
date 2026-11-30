#!/usr/bin/env python3
import argparse
import gzip
import json
from fractions import Fraction
from pathlib import Path


def fraction_text(value: Fraction) -> str:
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

    beta_direct = Fraction(3, 5)
    beta_reflected = Fraction(2, 5)
    defect = Fraction(1, 10)
    multiplicity = 1
    global_log_derivative_residue = -multiplicity
    local_entire_cell_residue = 0
    gamma = "gamma_hypothetical_nonzero"
    levels = (1, 2, 4, 8)
    primes = first_primes(100)
    branches = (
        ("rho", beta_direct, 1, "one_minus_conj_rho", "conj_rho"),
        ("one_minus_conj_rho", beta_reflected, 1, "rho", "one_minus_rho"),
        ("conj_rho", beta_direct, -1, "one_minus_rho", "rho"),
        ("one_minus_rho", beta_reflected, -1, "conj_rho", "one_minus_conj_rho"),
    )

    raw_path = raw_dir / "QUARTET_ZEROHOOD_CARRIER_LANDINGS.jsonl.gz"
    row_count = 0
    with gzip.open(raw_path, "wt", encoding="utf-8") as handle:
        for prime_index, prime in enumerate(primes):
            previous_prime = primes[prime_index - 1] if prime_index else None
            next_prime = primes[prime_index + 1] if prime_index + 1 < len(primes) else None
            prime_context = {
                "prime_index": prime_index,
                "prime": prime,
                "previous_prime": previous_prime,
                "next_prime": next_prime,
                "incoming_gap": None if previous_prime is None else prime - previous_prime,
                "outgoing_gap": None if next_prime is None else next_prime - prime,
                "pivot_prime": prime,
            }
            for level in levels:
                cell = {}
                for branch_id, beta, gamma_sign, reflection_partner, conjugate_partner in branches:
                    full_exponent = -level * beta
                    centered_exponent = level * (Fraction(1, 2) - beta)
                    phase = (
                        f"exp(-i*{level}*{gamma}*log({prime}))"
                        if gamma_sign == 1
                        else f"exp(+i*{level}*{gamma}*log({prime}))"
                    )
                    carrier = {
                        "quartet_member_id": branch_id,
                        "beta": fraction_text(beta),
                        "gamma_sign": gamma_sign,
                        "gamma_token": gamma,
                        "multiplicity": multiplicity,
                        "principal_part_residue": global_log_derivative_residue,
                        "reflection_partner": reflection_partner,
                        "conjugate_partner": conjugate_partner,
                        "zerohood_source": "ASSUMED_TRUE_ZERO_PRINCIPAL_PART_UNDER_CONTRADICTION",
                    }
                    row = {
                        "carrier": carrier,
                        "prime_context": prime_context,
                        "level": level,
                        "von_mangoldt_weight": f"log({prime})",
                        "full_radial_exponent": fraction_text(full_exponent),
                        "centered_radial_exponent": fraction_text(centered_exponent),
                        "phase_token": phase,
                        "landing_coefficient": global_log_derivative_residue,
                        "local_entire_cell_residue": local_entire_cell_residue,
                        "global_principal_part_residue": global_log_derivative_residue,
                    }
                    cell[branch_id] = row

                assert len(cell) == 4
                assert all(row["carrier"]["principal_part_residue"] == -1 for row in cell.values())
                assert all(row["local_entire_cell_residue"] == 0 for row in cell.values())
                assert all(row["global_principal_part_residue"] == -1 for row in cell.values())
                assert cell["rho"]["full_radial_exponent"] != cell["one_minus_conj_rho"]["full_radial_exponent"]
                assert cell["conj_rho"]["full_radial_exponent"] != cell["one_minus_rho"]["full_radial_exponent"]
                assert Fraction(cell["one_minus_conj_rho"]["full_radial_exponent"]) - Fraction(cell["rho"]["full_radial_exponent"]) == 2 * level * defect
                assert Fraction(cell["one_minus_rho"]["full_radial_exponent"]) - Fraction(cell["conj_rho"]["full_radial_exponent"]) == 2 * level * defect
                assert cell["rho"]["phase_token"] == cell["one_minus_conj_rho"]["phase_token"]
                assert cell["conj_rho"]["phase_token"] == cell["one_minus_rho"]["phase_token"]
                assert cell["rho"]["phase_token"] != cell["conj_rho"]["phase_token"]

                for row in cell.values():
                    handle.write(json.dumps(row, sort_keys=True) + "\n")
                    row_count += 1

    results = {
        "protocol": "EXACT_QUARTET_ZEROHOOD_CARRIER_CONSUMPTION_AUDIT_NO_SUM_NO_FLOAT",
        "raw_row_count_metadata_only": row_count,
        "branch_summation_used": False,
        "load_bearing_aggregation_used": False,
        "hypothesis_verdicts": {
            "H29_A_carrier_completeness": "PASS_EXACT_ENRICHMENT",
            "H29_B_landing_preservation": "PASS_EXACT_TRANSPORT",
            "H29_C_equal_residues_force_equal_landings": "REFUTED_EXACT_COUNTERMODEL",
            "H29_D_termwise_residue_allocation": "REFUTED_ENTIRE_CELL_HAS_ZERO_RESIDUE",
            "H29_E_quartet_closure_excludes_off": "REFUTED_FOR_CURRENT_PREMISES",
        },
        "semantic_classification": {
            "carrier_plus_cell_record": "ATTACHMENT_NOT_CONSUMPTION",
            "principal_part_weighted_landing": "TRANSPORT_NOT_EXCLUSION",
            "equal_residue": "MULTIPLICITY_CONSTRAINT_NOT_RADIAL_CONSTRAINT",
            "quartet_closure": "STRUCTURAL_COHERENCE_NOT_EXCLUSION",
        },
        "exact_facts": {
            "global_log_derivative_residue_for_simple_zero": -1,
            "individual_entire_vm_cell_residue": 0,
            "mirror_landing_relative_exponent": "2*m*d",
            "same_residue_coexists_with_distinct_mirror_landings": True,
        },
        "consequence": {
            "current_candidate_consumption_law_found": False,
            "canonical_finite_prime_extraction_found": False,
            "prime_specific_exclusion_found": False,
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
