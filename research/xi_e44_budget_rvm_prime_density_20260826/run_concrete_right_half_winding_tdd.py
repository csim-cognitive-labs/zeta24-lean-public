from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / "CONCRETE_RIGHT_HALF_WINDING_TDD.json"
mp.mp.dps = 25

HEIGHTS = [20, 30, 40, 60, 80]
SIGMA_RIGHT = 0.9995
SIGMA_CENTER_LEFT = 0.4995
SIGMA_CENTER_RIGHT = 0.5005
T0 = 0.2
TOP_OFFSET = 0.137
BASE_STEP = 0.06
ZERO_WINDOW = 0.02
FINE_STEP = 0.0002
HORIZONTAL_SAMPLES = 160


def rvm_main(T: float) -> float:
    return T / (2 * math.pi) * math.log(T / (2 * math.pi)) - T / (2 * math.pi) + 7 / 8


def inverse_e44_central_jacobian(T: float) -> float:
    phase = math.atan(2 * T)
    L = math.exp(phase / T)
    return L * math.sin(phase) ** 2 / (math.pi * T * T)


def t_grid(t0: float, t1: float) -> list[float]:
    pts = list(np.arange(t0, t1, BASE_STEP))
    n = 1
    while True:
        gamma = float(mp.im(mp.zetazero(n)))
        if gamma > t1:
            break
        if gamma >= t0:
            pts.extend(
                np.arange(
                    max(t0, gamma - ZERO_WINDOW),
                    min(t1, gamma + ZERO_WINDOW),
                    FINE_STEP,
                )
            )
        n += 1
    pts.append(t1)
    return sorted(set(round(float(x), 12) for x in pts))


def contour_points(a: float, b: float, t0: float, t1: float) -> list[complex]:
    sigmas = np.linspace(a, b, HORIZONTAL_SAMPLES, endpoint=False)
    ts = t_grid(t0, t1)
    pts: list[complex] = [complex(sigma, t0) for sigma in sigmas]
    pts += [complex(b, t) for t in ts[:-1]]
    pts += [complex(sigma, t1) for sigma in np.linspace(b, a, HORIZONTAL_SAMPLES, endpoint=False)]
    pts += [complex(a, t) for t in reversed(ts[1:])]
    return pts


def zeta_winding(a: float, b: float, t0: float, t1: float) -> dict:
    pts = contour_points(a, b, t0, t1)
    vals = [complex(mp.zeta(z)) for z in pts]
    total = 0.0
    max_phase_increment = 0.0
    for i, value in enumerate(vals):
        ratio = vals[(i + 1) % len(vals)] / value
        angle = math.atan2(ratio.imag, ratio.real)
        total += angle
        max_phase_increment = max(max_phase_increment, abs(angle))
    winding = total / (2 * math.pi)
    return {
        "raw_winding": winding,
        "nearest_integer": int(round(winding)),
        "distance_to_integer": abs(winding - round(winding)),
        "max_phase_increment": max_phase_increment,
        "min_abs_zeta_on_sampled_boundary": min(abs(v) for v in vals),
        "sample_count": len(vals),
    }


def main() -> None:
    rows = []
    for T in HEIGHTS:
        top = T + TOP_OFFSET
        center_crossing = zeta_winding(SIGMA_CENTER_LEFT, SIGMA_RIGHT, T0, top)
        strict_right = zeta_winding(SIGMA_CENTER_RIGHT, SIGMA_RIGHT, T0, top)

        Ndy = rvm_main(2 * T) - rvm_main(T)
        density = 1 / math.log(T)
        inv_jac = inverse_e44_central_jacobian(T)
        rvm_cancelled = abs(Ndy / (T * math.log(T)) - 1 / (2 * math.pi))
        rvm_cancelled_density = rvm_cancelled * density
        positive_degree = center_crossing["nearest_integer"]

        rows.append(
            {
                "T": T,
                "top": top,
                "center_crossing_control": center_crossing,
                "strict_right_half_target": strict_right,
                "candidate_scales": {
                    "prime_density": density,
                    "inverse_e44_central_jacobian": inv_jac,
                    "rvm_leading_cancelled_relative_remainder": rvm_cancelled,
                    "rvm_cancelled_times_prime_density": rvm_cancelled_density,
                },
                "fixed_C_required_to_bound_positive_control": {
                    "prime_density": positive_degree / density,
                    "inverse_e44_central_jacobian": positive_degree / inv_jac,
                    "rvm_leading_cancelled_relative_remainder": positive_degree / rvm_cancelled,
                    "rvm_cancelled_times_prime_density": positive_degree / rvm_cancelled_density,
                },
            }
        )

    result = {
        "experiment": "Concrete zeta right-half winding TDD",
        "date": "2026-08-26",
        "basis": "real riemann zeta only; no synthetic OFF zero",
        "protocol": {
            "heights": HEIGHTS,
            "right_boundary": SIGMA_RIGHT,
            "center_crossing_left_boundary": SIGMA_CENTER_LEFT,
            "strict_right_left_boundary": SIGMA_CENTER_RIGHT,
            "bottom": T0,
            "top_offset": TOP_OFFSET,
            "adaptive_sampling_note": "sampling is refined around the real numerical ordinates returned by mpmath.zetazero so phase increments remain well below pi; this is a numerical control, not interval certification",
        },
        "rows": rows,
        "verdicts": {
            "positive_control_windings": [r["center_crossing_control"]["nearest_integer"] for r in rows],
            "strict_right_target_windings": [r["strict_right_half_target"]["nearest_integer"] for r in rows],
            "strict_right_zero_all_tested": all(r["strict_right_half_target"]["nearest_integer"] == 0 for r in rows),
            "positive_control_nonzero_all_tested": all(r["center_crossing_control"]["nearest_integer"] > 0 for r in rows),
            "max_observed_phase_increment": max(
                max(r["center_crossing_control"]["max_phase_increment"], r["strict_right_half_target"]["max_phase_increment"])
                for r in rows
            ),
            "target_label_identifiability": "DEGENERATE_ZERO_ONLY: all observed strict-right degrees are zero, so no positive constant C can be learned from degree/remainder ratios on real target data",
            "generic_decaying_scale_test": "REFUTED_AS_GENERIC_CONTOUR_BOUND: on the center-crossing positive control, the fixed C required for every tested decaying candidate grows rapidly with T",
            "inverse_e44_jacobian_as_degree_shrinker": "REJECTED_CONCEPTUALLY: topological degree/count is coordinate invariant; a decaying Jacobian can scale a density, not the raw integer count",
            "rvm_relative_remainder_as_raw_degree_bound": "NOT_SUPPORTED: it decays by leading-term normalization but is not a boundary observable",
            "new_tdd_target": "derive a bound for the raw concrete counter rightHalfMultiplicityNat(T), equivalently for the exact right-half argument-principle contour integral, from an independently controlled right-half-specific boundary cancellation",
            "riemann_hypothesis_proved": False,
        },
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["verdicts"], indent=2))


if __name__ == "__main__":
    main()
