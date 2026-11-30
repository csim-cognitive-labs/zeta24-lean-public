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
    levels = (1, 2, 4, 8)
    primes = first_primes(100)
    gamma = "gamma_hypothetical_nonzero"
    raw_path = raw_dir / "FULL_OFFLINE_VM_QUARTET.jsonl.gz"

    branches = (
        ("rho", beta_direct, 1, "one_minus_conj_rho", "conj_rho"),
        ("one_minus_conj_rho", beta_reflected, 1, "rho", "one_minus_rho"),
        ("conj_rho", beta_direct, -1, "one_minus_rho", "rho"),
        ("one_minus_rho", beta_reflected, -1, "conj_rho", "one_minus_conj_rho"),
    )

    row_count = 0
    with gzip.open(raw_path, "wt", encoding="utf-8") as handle:
        for prime_index, prime in enumerate(primes):
            previous_prime = primes[prime_index - 1] if prime_index else None
            next_prime = primes[prime_index + 1] if prime_index + 1 < len(primes) else None
            context = {
                "prime_index": prime_index,
                "prime": prime,
                "previous_prime": previous_prime,
                "next_prime": next_prime,
                "incoming_gap": None if previous_prime is None else prime - previous_prime,
                "outgoing_gap": None if next_prime is None else next_prime - prime,
                "pivot_prime": prime,
            }
            for level in levels:
                cell_rows = []
                for branch_id, beta, gamma_sign, reflection_partner, conjugate_partner in branches:
                    centered = level * (Fraction(1, 2) - beta)
                    full = -level * beta
                    phase = (
                        f"exp(-i*{level}*{gamma}*log({prime}))"
                        if gamma_sign == 1
                        else f"exp(+i*{level}*{gamma}*log({prime}))"
                    )
                    row = {
                        "status": "FULL_HYPOTHETICAL_OFF_QUARTET_UNDER_CONTRADICTION",
                        "is_observed_true_zero": False,
                        "branch_id": branch_id,
                        "reflection_partner": reflection_partner,
                        "conjugate_partner": conjugate_partner,
                        "beta": fraction_text(beta),
                        "gamma_sign": gamma_sign,
                        "gamma_token": gamma,
                        "prime_context": context,
                        "level": level,
                        "von_mangoldt_weight": f"log({prime})",
                        "centered_radial_exponent": fraction_text(centered),
                        "full_radial_exponent": fraction_text(full),
                        "phase_token": phase,
                    }
                    cell_rows.append(row)

                by_id = {row["branch_id"]: row for row in cell_rows}
                assert len(by_id) == 4
                assert by_id["rho"]["phase_token"] == by_id["one_minus_conj_rho"]["phase_token"]
                assert by_id["conj_rho"]["phase_token"] == by_id["one_minus_rho"]["phase_token"]
                assert by_id["rho"]["phase_token"] != by_id["conj_rho"]["phase_token"]
                assert by_id["rho"]["full_radial_exponent"] == by_id["conj_rho"]["full_radial_exponent"]
                assert by_id["one_minus_conj_rho"]["full_radial_exponent"] == by_id["one_minus_rho"]["full_radial_exponent"]
                assert Fraction(by_id["rho"]["centered_radial_exponent"]) == -Fraction(by_id["one_minus_conj_rho"]["centered_radial_exponent"])
                assert Fraction(by_id["conj_rho"]["centered_radial_exponent"]) == -Fraction(by_id["one_minus_rho"]["centered_radial_exponent"])
                assert Fraction(by_id["one_minus_conj_rho"]["full_radial_exponent"]) - Fraction(by_id["rho"]["full_radial_exponent"]) == 2 * level * defect
                assert Fraction(by_id["one_minus_rho"]["full_radial_exponent"]) - Fraction(by_id["conj_rho"]["full_radial_exponent"]) == 2 * level * defect
                assert all(row["prime_context"] == context for row in cell_rows)

                for row in cell_rows:
                    handle.write(json.dumps(row, sort_keys=True) + "\n")
                    row_count += 1

    results = {
        "protocol": "EXACT_FULL_OFFLINE_VM_QUARTET_NO_SUM_NO_FLOAT",
        "quartet": {
            "rho": "3/5 + i*gamma",
            "one_minus_conj_rho": "2/5 + i*gamma",
            "conj_rho": "3/5 - i*gamma",
            "one_minus_rho": "2/5 - i*gamma",
            "gamma_is_symbolically_nonzero": True,
            "is_observed_true_zero_quartet": False,
        },
        "parameters": {"prime_count": len(primes), "levels": list(levels)},
        "raw_row_count_metadata_only": row_count,
        "branch_summation_used": False,
        "load_bearing_aggregation_used": False,
        "exact_gates": {
            "four_branches_retained_per_cell": True,
            "conjugation_closure": True,
            "functional_reflection_closure": True,
            "same_phase_within_fixed_height_pairs": True,
            "conjugate_phase_between_height_slices": True,
            "conjugates_have_equal_radial_exponents": True,
            "fixed_height_pairs_have_opposite_centered_exponents": True,
            "relative_exponent_in_each_height_slice_is_2md": True,
            "support_grammar_pivot_unchanged": True,
        },
        "audit_of_prior_experiments": {
            "e25_e26_object": "POSITIVE_HEIGHT_MIRROR_SLICE_ONLY",
            "e25_e26_summed_quartet_members": False,
            "e25_e26_full_constellation_complete": False,
            "e25_e26_positive_slice_radial_conclusions_survive": True,
        },
        "consequence": {
            "full_quartet_adds_conjugation_and_phase_closure": True,
            "full_quartet_adds_independent_radial_constraint": False,
            "quartet_closure_alone_excludes_off": False,
            "zerohood_preserving_prime_exclusion_found": False,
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
