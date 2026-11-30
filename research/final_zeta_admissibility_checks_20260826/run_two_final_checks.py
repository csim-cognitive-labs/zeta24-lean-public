from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / "RESULTS.json"
mp.mp.dps = 70

PROBE_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
BETAS = [("off_0_4", mp.mpf("0.4")), ("on_0_5", mp.mpf("0.5")), ("off_0_6", mp.mpf("0.6"))]


def e44_contacts(beta: mp.mpf, gamma: mp.mpf, m: int = 1, k: int = 0):
    phase = mp.atan2(gamma, beta)
    return (
        mp.exp(m * (phase + k * mp.pi) / gamma),
        mp.exp(m * (phase + (k + 1) * mp.pi) / gamma),
    )


def e44_inverse(left: mp.mpf, right: mp.mpf, m: int = 1):
    delta = mp.log(right / left)
    gamma = m * mp.pi / delta
    beta = m * mp.pi / (delta * mp.tan(mp.pi * mp.log(left) / delta))
    return beta, gamma


def e44_defect(left: mp.mpf, right: mp.mpf, m: int = 1):
    delta = mp.log(right / left)
    return delta * mp.tan(mp.pi * mp.log(left) / delta) - 2 * m * mp.pi


def perron_zero_term(beta: mp.mpf, gamma: mp.mpf, x: int):
    s = beta + 1j * gamma
    return -(mp.mpf(x) ** s) / (s * (s + 1))


def sieve(limit: int):
    s = bytearray(b"\x01") * (limit + 1)
    s[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if s[p]:
            s[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if s[i]]


PRIME_SCAN = np.asarray(sieve(300000)[:20001], dtype=float)


def synthetic_reflected_difference_threshold(beta: float, gamma: float):
    # Algebraic extension of the exact AV closed form to a synthetic OFF pair.
    b = float(beta)
    g = float(gamma)
    s = complex(b, g)
    sr = complex(1 - b, g)
    c = -1 / (s * (s + 1))
    cr = -1 / (sr * (sr + 1))
    # Common height phase has modulus one and cancels in the norm.
    vals = np.abs(c * PRIME_SCAN**b - cr * PRIME_SCAN ** (1 - b))
    failures = np.where(~(vals[:-1] < vals[1:]))[0]
    if len(failures):
        last = int(failures[-1])
        return {
            "failure_count": int(len(failures)),
            "last_failure_prime": int(PRIME_SCAN[last]),
            "first_prime_after_last_failure": int(PRIME_SCAN[last + 1]),
        }
    return {
        "failure_count": 0,
        "last_failure_prime": None,
        "first_prime_after_last_failure": 2,
    }


def main():
    rows = []
    for n, probe_prime in enumerate(PROBE_PRIMES, 1):
        gamma = mp.im(mp.zetazero(n))
        zeta_rows = {}
        for label, beta in BETAS:
            left, right = e44_contacts(beta, gamma)
            recovered_beta, recovered_gamma = e44_inverse(left, right)
            zeta_rows[label] = {
                "beta_recovered": mp.nstr(recovered_beta, 25),
                "gamma_recovered": mp.nstr(recovered_gamma, 25),
                "D1": mp.nstr(e44_defect(left, right), 15),
                "abs_zeta_at_recovered_point": mp.nstr(
                    abs(mp.zeta(recovered_beta + 1j * recovered_gamma)), 12
                ),
            }

        t04 = perron_zero_term(mp.mpf("0.4"), gamma, probe_prime)
        t05 = perron_zero_term(mp.mpf("0.5"), gamma, probe_prime)
        t06 = perron_zero_term(mp.mpf("0.6"), gamma, probe_prime)

        # Symmetry-complete, multiplicity-mass-preserving CONTROL:
        # OFF quartet (.4/.6 and conjugates) versus central pair counted twice.
        off_quartet = 2 * mp.re(t04 + t06)
        central_double = 4 * mp.re(t05)

        rows.append(
            {
                "n": n,
                "gamma": mp.nstr(gamma, 25),
                "probe_prime_not_pivot": probe_prime,
                "Lambda_probe": mp.nstr(mp.log(probe_prime), 12),
                "vm_q_abs_ratio_06_over_05": mp.nstr(
                    mp.mpf(probe_prime) ** (-mp.mpf("0.1")), 10
                ),
                "vm_q_abs_ratio_04_over_05": mp.nstr(
                    mp.mpf(probe_prime) ** mp.mpf("0.1"), 10
                ),
                "zero_residue_abs_ratio_06_over_05": mp.nstr(abs(t06) / abs(t05), 10),
                "zero_residue_abs_ratio_04_over_05": mp.nstr(abs(t04) / abs(t05), 10),
                "mass_preserving_symmetric_delta": mp.nstr(off_quartet - central_double, 10),
                "zeta_admissibility": zeta_rows,
                "synthetic_reflected_difference_threshold":
                    synthetic_reflected_difference_threshold(0.6, float(gamma)),
            }
        )

    near_zero_controls = {
        str(g): synthetic_reflected_difference_threshold(0.6, g)
        for g in [0.01, 0.1, 0.2, 0.5]
    }

    result = {
        "experiment": "Final checks: OFF insertion into von Mangoldt/Perron and zeta admissibility",
        "scope": "COUNTERFACTUAL_NUMERIC_PLUS_EXACT_REPOSITORY_IDENTITIES",
        "notes": {
            "probe_primes_are_not_pivots": True,
            "von_mangoldt_Lambda_itself_changes_under_OFF_insertion": False,
            "actual_explicit_formula_uses_pointwise_q_times_q_inverse_product": False,
            "trivial_zero_e44_finite_contact_possible": False,
            "trivial_zero_reason": "finite E44 contacts with m>0 imply gamma=m*pi/log(R/L) != 0, while trivial zeta zeros have gamma=0",
        },
        "near_zero_height_threshold_control": near_zero_controls,
        "rows": rows,
        "summary": {
            "all_15_off_04_rejected_by_zeta_at_same_true_heights": all(
                mp.mpf(r["zeta_admissibility"]["off_0_4"]["abs_zeta_at_recovered_point"])
                > mp.mpf("1e-20") for r in rows
            ),
            "all_15_off_06_rejected_by_zeta_at_same_true_heights": all(
                mp.mpf(r["zeta_admissibility"]["off_0_6"]["abs_zeta_at_recovered_point"])
                > mp.mpf("1e-20") for r in rows
            ),
            "all_15_on_05_numerically_zero": all(
                mp.mpf(r["zeta_admissibility"]["on_0_5"]["abs_zeta_at_recovered_point"])
                < mp.mpf("1e-50") for r in rows
            ),
            "all_15_synthetic_off_reflected_profiles_strict_from_prime_2_over_first_20000_steps": all(
                r["synthetic_reflected_difference_threshold"]["failure_count"] == 0
                for r in rows
            ),
            "universal_offline_exclusion_proved": False,
            "riemann_hypothesis_proved": False,
        },
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()
