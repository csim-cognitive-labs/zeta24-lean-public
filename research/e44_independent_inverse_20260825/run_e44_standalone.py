from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results.json"

# Fixed before data inspection. No prime, rank, pivot or contact-cell selector exists here.
STAGE = 1
BRANCH_INDEX = 0
ZERO_COUNT = 15
WORKING_DPS = 60


def forward_contacts(beta: mp.mpf, gamma: mp.mpf, stage: int, branch_index: int):
    """Forward model used ONLY to test the algebraic E44 inverse.

    This function reads beta and gamma, therefore any forward->inverse replay is ROUNDTRIP_ONLY.
    It is not an independent measurement of beta and is not RH evidence.
    """
    phase = mp.atan2(gamma, beta)
    left = mp.exp(stage * (phase + branch_index * mp.pi) / gamma)
    right = mp.exp(stage * (phase + (branch_index + 1) * mp.pi) / gamma)
    return left, right


def e44_inverse(left: mp.mpf, right: mp.mpf, stage: int):
    """E44 inverse. Inputs are exactly L, R, m."""
    gamma = mp.pi * stage / mp.log(right / left)
    beta = gamma / mp.tan(gamma * mp.log(left) / stage)
    return beta, gamma


def main() -> None:
    mp.mp.dps = WORKING_DPS

    rows = []
    for n in range(1, ZERO_COUNT + 1):
        rho = mp.zetazero(n)
        beta = mp.re(rho)
        gamma = mp.im(rho)

        left, right = forward_contacts(beta, gamma, STAGE, BRANCH_INDEX)
        recovered_beta, recovered_gamma = e44_inverse(left, right, STAGE)

        rows.append(
            {
                "zero_index_one_based": n,
                "source": "mpmath.zetazero; ordinate externally cross-checked against LMFDB/OEIS",
                "input_beta_for_forward_only": mp.nstr(beta, WORKING_DPS),
                "input_gamma_for_forward_only": mp.nstr(gamma, WORKING_DPS),
                "stage": STAGE,
                "branch_index_fixed_globally": BRANCH_INDEX,
                "left_contact": mp.nstr(left, WORKING_DPS),
                "right_contact": mp.nstr(right, WORKING_DPS),
                "recovered_beta_from_L_R_m_only": mp.nstr(recovered_beta, WORKING_DPS),
                "recovered_gamma_from_L_R_m_only": mp.nstr(recovered_gamma, WORKING_DPS),
                "beta_abs_error": mp.nstr(abs(recovered_beta - beta), 12),
                "gamma_abs_error": mp.nstr(abs(recovered_gamma - gamma), 12),
                "pivot": "NONE_E44_STANDALONE",
            }
        )

    max_beta_error = max(mp.mpf(row["beta_abs_error"]) for row in rows)
    max_gamma_error = max(mp.mpf(row["gamma_abs_error"]) for row in rows)

    result = {
        "experiment": "E44 standalone inverse replay on fifteen numerical zeta zeros",
        "scientific_scope": "ROUNDTRIP_ONLY",
        "e38_used": False,
        "prime_used": False,
        "rank_to_prime_mapping_used": False,
        "pivot_used": False,
        "prime_window_used": False,
        "branch_selected_from_prime_or_pivot": False,
        "stage_fixed_before_data": STAGE,
        "branch_index_fixed_before_data": BRANCH_INDEX,
        "zero_count": ZERO_COUNT,
        "working_dps": WORKING_DPS,
        "forward_reads_beta": True,
        "inverse_reads_beta": False,
        "inverse_inputs": ["left_contact", "right_contact", "stage"],
        "independent_beta_measurement": False,
        "rh_evidence": False,
        "external_zero_crosscheck": "LMFDB first positive critical-line zeros and OEIS table",
        "max_beta_abs_error": mp.nstr(max_beta_error, 12),
        "max_gamma_abs_error": mp.nstr(max_gamma_error, 12),
        "rows": rows,
    }

    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
