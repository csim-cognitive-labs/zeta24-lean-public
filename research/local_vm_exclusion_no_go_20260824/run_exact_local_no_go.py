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

    primes = first_primes(100)
    levels = (1, 2, 4, 8)
    defects = (Fraction(1, 100), Fraction(1, 20), Fraction(1, 10), Fraction(1, 4))
    gamma_id = "gamma_hypothetical_off"
    raw_path = raw_dir / "LOCAL_VM_COUNTERMODELS.jsonl.gz"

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
                for defect in defects:
                    beta_direct = Fraction(1, 2) + defect
                    beta_reflected = Fraction(1, 2) - defect
                    direct_exponent = -level * beta_direct
                    reflected_exponent = -level * beta_reflected
                    ratio_exponent = reflected_exponent - direct_exponent
                    expected_ratio_exponent = 2 * level * defect

                    # Fail-fast exact assertions. No aggregate quantity is load-bearing.
                    assert defect != 0
                    assert direct_exponent != reflected_exponent
                    assert ratio_exponent == expected_ratio_exponent
                    assert direct_exponent == level * (-beta_direct)
                    assert reflected_exponent == level * (-beta_reflected)

                    row = {
                        "status": "EXACT_LOCAL_COUNTERMODEL_UNDER_OFF_HYPOTHESIS",
                        "is_observed_true_zero": False,
                        "prime_context": context,
                        "level": level,
                        "von_mangoldt_weight": f"log({prime})",
                        "phase_token": f"exp(-i*{level}*{gamma_id}*log({prime}))",
                        "defect": fraction_text(defect),
                        "direct_full_exponent": fraction_text(direct_exponent),
                        "reflected_full_exponent": fraction_text(reflected_exponent),
                        "reflected_over_direct_exponent": fraction_text(ratio_exponent),
                        "same_vm_weight": True,
                        "same_support_grammar_pivot": True,
                        "exact_tower_coherence": True,
                        "full_atoms_equal": False,
                    }
                    handle.write(json.dumps(row, sort_keys=True) + "\n")
                    row_count += 1

    results = {
        "protocol": "EXACT_LOCAL_VM_EXCLUSION_NO_GO_NO_SUM_NO_FLOAT",
        "parameters": {
            "prime_count": len(primes),
            "levels": list(levels),
            "defects": [fraction_text(d) for d in defects],
        },
        "raw_row_count_metadata_only": row_count,
        "load_bearing_reasoning_uses_aggregation": False,
        "exact_identity": {
            "direct_exponent": "-m*(1/2+d)",
            "reflected_exponent": "-m*(1/2-d)",
            "reflected_over_direct_exponent": "2*m*d",
        },
        "countermodel_verdicts": {
            "same_vm_weight_implies_same_full_atom": False,
            "same_support_grammar_pivot_implies_same_full_atom": False,
            "exact_tower_coherence_implies_same_full_atom": False,
        },
        "scope": {
            "local_p_m_context_only": True,
            "global_zerohood_channel_tested": False,
            "universal_exclusion_impossibility_claimed": False,
        },
        "consequence": {
            "local_prime_context_is_compatible_with_off": True,
            "zerohood_preserving_additional_law_required": True,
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
