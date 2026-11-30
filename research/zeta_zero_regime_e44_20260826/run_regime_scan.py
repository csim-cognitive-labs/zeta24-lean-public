from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp

HERE = Path(__file__).resolve().parent
OUT = HERE / "RESULTS.json"
mp.mp.dps = 80


def e44_contacts(beta: mp.mpf, gamma: mp.mpf, m: int = 1, k: int = 0):
    phase = mp.atan2(gamma, beta)
    return (
        mp.e ** (m * (phase + k * mp.pi) / gamma),
        mp.e ** (m * (phase + (k + 1) * mp.pi) / gamma),
    )


def chi(s: complex):
    return (2 ** s) * (mp.pi ** (s - 1)) * mp.sin(mp.pi * s / 2) * mp.gamma(1 - s)


def visible_trivial_count(x_min: int) -> int:
    return sum(1 for n in range(1, 10000) if x_min <= -2 * n < 0)


def main():
    viewport_tests = []
    for x_min in (-15, -17, -19, -21, -25):
        c = visible_trivial_count(x_min)
        viewport_tests.append({
            "x_min": x_min,
            "visible_trivial_count": c,
            "first_upper_nontrivial_visible_index": c + 1,
        })

    trivial_boundary = []
    for n in range(1, 9):
        beta = mp.mpf(-2 * n)
        L_limit = mp.e ** (-mp.mpf(1) / (2 * n))
        samples = []
        for gamma in (mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")):
            L, R = e44_contacts(beta, gamma, 1, -1)
            samples.append({
                "gamma_epsilon": mp.nstr(gamma, 8),
                "L": mp.nstr(L, 30),
                "L_error_to_limit": mp.nstr(abs(L - L_limit), 15),
                "log_R": mp.nstr(mp.log(R), 30),
            })
        trivial_boundary.append({
            "n": n,
            "beta": int(beta),
            "gamma": 0,
            "branch_limit": -1,
            "L_limit": mp.nstr(L_limit, 30),
            "R_limit": "Infinity",
            "samples": samples,
        })

    nontrivial = []
    for n in range(1, 16):
        z = mp.zetazero(n)
        gamma = mp.im(z)
        L, R = e44_contacts(mp.mpf("0.5"), gamma, 1, 0)
        nontrivial.append({
            "n": n,
            "beta_numeric": mp.nstr(mp.re(z), 30),
            "gamma": mp.nstr(gamma, 40),
            "abs_zeta": mp.nstr(abs(mp.zeta(z)), 15),
            "branch": 0,
            "L": mp.nstr(L, 30),
            "R": mp.nstr(R, 30),
            "phase_fraction": mp.nstr(mp.atan2(gamma, mp.mpf("0.5")) / mp.pi, 30),
            "abs_chi": mp.nstr(abs(chi(z)), 20),
        })

    counting = []
    for T in (0, 5, 10, 13, 14, 14.13, 14.1347, 14.14, 15, 20, 21, 21.03):
        counting.append({
            "T": str(T),
            "N_nontrivial_positive_ordinate": int(mp.nzeros(T)),
        })

    radial = []
    beta_grid = [mp.mpf("0.02") + i * mp.mpf("0.005") for i in range(193)]
    gamma_grid = [0, 2, 4, 6, 8, 10, 12, 13, 14, mp.im(mp.zetazero(1)), mp.mpf("14.5"), 15]
    for gamma in gamma_grid:
        vals = [abs(mp.zeta(beta + 1j * gamma)) for beta in beta_grid]
        j = min(range(len(vals)), key=lambda i: vals[i])
        radial.append({
            "gamma": mp.nstr(gamma, 25),
            "beta_grid_min": mp.nstr(beta_grid[j], 12),
            "min_abs_zeta_grid": mp.nstr(vals[j], 15),
            "abs_zeta_at_beta_half": mp.nstr(abs(mp.zeta(mp.mpf("0.5") + 1j * gamma)), 15),
        })

    result = {
        "experiment": "Zeta zero regime / E44 boundary and beta-gamma scan",
        "date": "2026-08-26",
        "image_observation": {
            "visible_trivial_dots": 8,
            "first_positive_nontrivial_dot_visual_index": 9,
            "interpretation": "viewport-dependent visible index, not global zero index",
        },
        "viewport_index_test": viewport_tests,
        "trivial_family": {
            "exact_locus": "s=-2n, n>=1; beta=-2n; gamma=0",
            "beta_is_function_of_gamma": False,
            "reason": "all trivial zeros share gamma=0 but have infinitely many beta values",
            "e44_boundary": trivial_boundary,
        },
        "nontrivial_known_controls": {"first_15": nontrivial},
        "first_nontrivial_height_scan": {
            "counting": counting,
            "radial_grid": radial,
        },
        "functional_equation_regime": {
            "trivial": "negative-even zeros arise from the explicit sine-side zero in the functional equation",
            "critical_strip": "the elementary completed-zeta prefactors are nonzero; zerohood is carried by the zeta factor and reflected zero",
            "functional_equation_alone_forces_beta_half": False,
        },
        "e44_regime_model": {
            "trivial_boundary_limit": "gamma->0+, beta=-2n, k=-1 gives L->exp(-m/(2n)), R->Infinity",
            "finite_nontrivial_cell": "gamma!=0 gives finite log-width delta=m*pi/gamma",
            "normalized_contact_phase_relation": "beta = gamma*cot(pi*u), u=(log L/log(R/L)) mod 1",
            "search_target": "derive an independent zerohood constraint on u and gamma; height alone cannot determine beta on the union of trivial and nontrivial zeros",
        },
        "scientific_status": {
            "visual_ninth_transition_intrinsic": False,
            "visual_ninth_transition_explained_by_eight_visible_trivial_zeros": True,
            "real_zero_mechanism_regime_change": True,
            "e44_trivial_boundary_extension_candidate": True,
            "height_alone_determines_beta_for_all_zeta_zeros": False,
            "universal_nontrivial_beta_half_proved": False,
        },
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["scientific_status"], indent=2))


if __name__ == "__main__":
    main()
