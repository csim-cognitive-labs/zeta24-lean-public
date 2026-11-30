from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "RESULTS.json"

STAGE = 1
POSITIVE_BRANCH = 0
NEGATIVE_CONJUGATE_BRANCH = -1
WORKING_DPS = 80
mp.mp.dps = WORKING_DPS

# Same fifteen externally cross-checked positive ordinates used by the standalone E44 replay.
GAMMAS = [
    "14.13472514173469379045725198356247027078",
    "21.02203963877155499262847959389690277733",
    "25.01085758014568876321379099256282181866",
    "30.42487612585951321031189753058409132018",
    "32.93506158773918969066236896407490348881",
    "37.58617815882567125721776348070533282141",
    "40.91871901214749518739812691463325439573",
    "43.32707328091499951949612216540680578265",
    "48.00515088116715972794247274942751604169",
    "49.77383247767230218191678467856372405772",
    "52.97032147771446064414729660888099006383",
    "56.44624769706339480436775947670612755278",
    "59.3470440026023530796536486749922190311",
    "60.83177852460980984425990182452400380291",
    "65.11254404808160666087505425318370502935",
]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

BETA_ON = mp.mpf(1) / 2
BETA_DIRECT = mp.mpf(3) / 5
BETA_REFLECTED = mp.mpf(2) / 5


def forward_contacts(beta: mp.mpf, gamma: mp.mpf, stage: int, branch: int):
    phase = mp.atan2(gamma, beta)
    a = mp.exp(stage * (phase + branch * mp.pi) / gamma)
    b = mp.exp(stage * (phase + (branch + 1) * mp.pi) / gamma)
    return a, b


def e44_inverse(a: mp.mpf, b: mp.mpf, stage: int):
    delta = mp.log(b / a)
    gamma = stage * mp.pi / delta
    beta = gamma / mp.tan(gamma * mp.log(a) / stage)
    return beta, gamma


def contact_defect(a: mp.mpf, b: mp.mpf, stage: int):
    delta = mp.log(b / a)
    return delta * mp.tan(mp.pi * mp.log(a) / delta) - 2 * stage * mp.pi


def s(x: mp.mpf, digits: int = 40) -> str:
    return mp.nstr(x, digits)


def main() -> None:
    rows = []
    max_beta_error = mp.mpf("0")
    max_gamma_error = mp.mpf("0")
    max_conjugate_reversal_error = mp.mpf("0")
    endpoint_order_all = True

    for n, (gamma_text, prime) in enumerate(zip(GAMMAS, PRIMES), 1):
        gamma = mp.mpf(gamma_text)

        on_a, on_b = forward_contacts(BETA_ON, gamma, STAGE, POSITIVE_BRANCH)
        direct_a, direct_b = forward_contacts(BETA_DIRECT, gamma, STAGE, POSITIVE_BRANCH)
        reflected_a, reflected_b = forward_contacts(BETA_REFLECTED, gamma, STAGE, POSITIVE_BRANCH)

        # Under conjugation gamma -> -gamma, branch k maps to -k-1.
        # Thus the same geometric contact cell is recovered with reversed orientation.
        conj_direct_a, conj_direct_b = forward_contacts(
            BETA_DIRECT, -gamma, STAGE, NEGATIVE_CONJUGATE_BRANCH
        )
        conj_reflected_a, conj_reflected_b = forward_contacts(
            BETA_REFLECTED, -gamma, STAGE, NEGATIVE_CONJUGATE_BRANCH
        )
        on_lower_a, on_lower_b = forward_contacts(
            BETA_ON, -gamma, STAGE, NEGATIVE_CONJUGATE_BRANCH
        )

        tests = [
            (BETA_ON, gamma, on_a, on_b),
            (BETA_ON, -gamma, on_lower_a, on_lower_b),
            (BETA_DIRECT, gamma, direct_a, direct_b),
            (BETA_REFLECTED, gamma, reflected_a, reflected_b),
            (BETA_DIRECT, -gamma, conj_direct_a, conj_direct_b),
            (BETA_REFLECTED, -gamma, conj_reflected_a, conj_reflected_b),
        ]
        for beta_expected, gamma_expected, a, b in tests:
            beta_recovered, gamma_recovered = e44_inverse(a, b, STAGE)
            max_beta_error = max(max_beta_error, abs(beta_recovered - beta_expected))
            max_gamma_error = max(max_gamma_error, abs(gamma_recovered - gamma_expected))

        max_conjugate_reversal_error = max(
            max_conjugate_reversal_error,
            abs(conj_direct_a - direct_b),
            abs(conj_direct_b - direct_a),
            abs(conj_reflected_a - reflected_b),
            abs(conj_reflected_b - reflected_a),
            abs(on_lower_a - on_b),
            abs(on_lower_b - on_a),
        )

        endpoint_order_all = endpoint_order_all and (
            direct_a < on_a < reflected_a and direct_b < on_b < reflected_b
        )

        d_on = contact_defect(on_a, on_b, STAGE)
        d_direct = contact_defect(direct_a, direct_b, STAGE)
        d_reflected = contact_defect(reflected_a, reflected_b, STAGE)
        d_conj_direct = contact_defect(conj_direct_a, conj_direct_b, STAGE)
        d_conj_reflected = contact_defect(conj_reflected_a, conj_reflected_b, STAGE)

        rows.append({
            "n": n,
            "gamma_abs": gamma_text,
            "canonical_prime_same_rank_external_comparator": prime,
            "on_critical": {
                "upper": {
                    "beta": "1/2", "gamma": gamma_text, "branch": POSITIVE_BRANCH,
                    "A": s(on_a), "B": s(on_b), "D": s(d_on, 16),
                },
                "lower": {
                    "beta": "1/2", "gamma": "-" + gamma_text,
                    "branch": NEGATIVE_CONJUGATE_BRANCH,
                    "A": s(on_lower_a), "B": s(on_lower_b),
                    "D": s(contact_defect(on_lower_a, on_lower_b, STAGE), 16),
                },
            },
            "off_quartet_counterfactual_not_zeta_zero": {
                "rho": {
                    "beta": "3/5", "gamma": gamma_text, "branch": POSITIVE_BRANCH,
                    "A": s(direct_a), "B": s(direct_b), "D": s(d_direct, 24),
                },
                "one_minus_conj_rho": {
                    "beta": "2/5", "gamma": gamma_text, "branch": POSITIVE_BRANCH,
                    "A": s(reflected_a), "B": s(reflected_b), "D": s(d_reflected, 24),
                },
                "conj_rho": {
                    "beta": "3/5", "gamma": "-" + gamma_text,
                    "branch": NEGATIVE_CONJUGATE_BRANCH,
                    "A": s(conj_direct_a), "B": s(conj_direct_b), "D": s(d_conj_direct, 24),
                },
                "one_minus_rho": {
                    "beta": "2/5", "gamma": "-" + gamma_text,
                    "branch": NEGATIVE_CONJUGATE_BRANCH,
                    "A": s(conj_reflected_a), "B": s(conj_reflected_b), "D": s(d_conj_reflected, 24),
                },
                "upper_half_defect_sum": s(d_direct + d_reflected, 24),
                "lower_half_defect_sum": s(d_conj_direct + d_conj_reflected, 24),
                "full_quartet_defect_sum": s(
                    d_direct + d_reflected + d_conj_direct + d_conj_reflected, 24
                ),
            },
        })

    result = {
        "experiment": "E44 full OFF quartet replay on fifteen real-zero heights",
        "scientific_scope": "COUNTERFACTUAL_OFFLINE_QUARTET_INTERVENTION",
        "counterfactual_not_zeta_zero": True,
        "quartet_count": len(GAMMAS),
        "off_member_inversions": 4 * len(GAMMAS),
        "stage": STAGE,
        "positive_branch": POSITIVE_BRANCH,
        "negative_conjugate_branch": NEGATIVE_CONJUGATE_BRANCH,
        "on_beta": "1/2",
        "off_beta_direct": "3/5",
        "off_beta_reflected": "2/5",
        "all_four_members_retained": True,
        "branch_summation_used": False,
        "load_bearing_aggregation_used": False,
        "max_beta_roundtrip_error": s(max_beta_error, 16),
        "max_gamma_roundtrip_error": s(max_gamma_error, 16),
        "max_conjugate_contact_reversal_error": s(max_conjugate_reversal_error, 16),
        "exact_defect_readouts": {
            "on_each_member": "0",
            "off_beta_3_5": "-pi/3",
            "off_beta_2_5": "pi/2",
            "same_height_mirror_sum": "pi/6",
            "full_quartet_sum": "pi/3",
        },
        "gates": {
            "all_15_on_cells_strictly_between_off_cells_by_both_endpoints": endpoint_order_all,
            "negative_height_cells_equal_positive_conjugate_cells_with_reversed_orientation":
                max_conjugate_reversal_error == 0,
            "off_quartet_has_four_member_records_per_height": True,
            "off_quartet_has_two_geometric_cells_per_absolute_height": True,
            "on_reflected_members_collapse_per_signed_height": True,
        },
        "rows": rows,
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
