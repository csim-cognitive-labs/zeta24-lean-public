#!/usr/bin/env python3
"""Round-6 pair-first completion: curvature, half-window comparison, and
growing/decaying branch decomposition for the full mirror pair.

EXPERIMENT ONLY. Reuses the exact demodulation instrument and Perron kernel
from run_pair_first_audit.py (row_coeff = -1/(rho(rho+1))).
"""
from __future__ import annotations

import cmath
import json
import math
from pathlib import Path

import numpy as np

GAMMA_STAR = 27.5
DELTAS = (0.02, 0.05, 0.10, 0.20)

U_MIN, U_MAX = math.log(1e4), math.log(1e8)
NU = 2**14
UG = np.linspace(U_MIN, U_MAX, NU)
W_WIDTH = 6.0
N_WGRID = 4096
N_UCENTERS = 40
VGRID = np.linspace(-W_WIDTH / 2.0, W_WIDTH / 2.0, N_WGRID)
DV = VGRID[1] - VGRID[0]
WV = 0.5 * (1.0 + np.cos(2.0 * math.pi * VGRID / W_WIDTH))
U_CENTERS = np.linspace(
    U_MIN + W_WIDTH / 2.0 + 0.1, U_MAX - W_WIDTH / 2.0 - 0.1, N_UCENTERS
)


def row_coeff(rho: complex) -> complex:
    return -1.0 / (rho * (rho + 1.0))


def normalized_single_signal(beta: float, gamma: float) -> np.ndarray:
    rho = complex(beta, gamma)
    d = beta - 0.5
    z = row_coeff(rho) * np.exp((d + 1j * gamma) * UG)
    return 2.0 * np.real(z)


def normalized_pair_signal(beta: float, gamma: float) -> np.ndarray:
    rho = complex(beta, gamma)
    mirror = complex(1.0 - beta, gamma)
    d = beta - 0.5
    z = (
        row_coeff(rho) * np.exp((d + 1j * gamma) * UG)
        + row_coeff(mirror) * np.exp((-d + 1j * gamma) * UG)
    )
    return 2.0 * np.real(z)


def log_abs_W(F: np.ndarray, tau: float, centers: np.ndarray) -> np.ndarray:
    out = []
    for U in centers:
        Fv = np.interp(U + VGRID, UG, F)
        Wc = complex(np.sum(Fv * WV * np.exp(-1j * tau * VGRID)) * DV)
        out.append(abs(Wc))
    return np.log(np.maximum(np.asarray(out), 1e-300))


def fit_line(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    A = np.column_stack([np.ones(len(x)), x])
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    return float(coef[0]), float(coef[1])


def fit_quadratic(x: np.ndarray, y: np.ndarray) -> tuple[float, float, float]:
    A = np.column_stack([np.ones(len(x)), x, x**2])
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    return float(coef[0]), float(coef[1]), float(coef[2])


def main() -> None:
    rows = []
    half = N_UCENTERS // 2
    for delta in DELTAS:
        beta = 0.5 + delta
        for kind, sig_fn in (("single", normalized_single_signal), ("pair", normalized_pair_signal)):
            F = sig_fn(beta, GAMMA_STAR)
            logW = log_abs_W(F, GAMMA_STAR, U_CENTERS)
            _, slope_full = fit_line(U_CENTERS, logW)
            c0, c1, c2 = fit_quadratic(U_CENTERS, logW)
            _, slope_first = fit_line(U_CENTERS[:half], logW[:half])
            _, slope_second = fit_line(U_CENTERS[half:], logW[half:])

            # growing (rho) vs decaying (mirror) branch magnitude at window edges
            rho = complex(beta, GAMMA_STAR)
            mirror = complex(1.0 - beta, GAMMA_STAR)
            d = beta - 0.5
            growing_edge0 = abs(row_coeff(rho)) * math.exp(d * U_CENTERS[0])
            growing_edge1 = abs(row_coeff(rho)) * math.exp(d * U_CENTERS[-1])
            decaying_edge0 = abs(row_coeff(mirror)) * math.exp(-d * U_CENTERS[0])
            decaying_edge1 = abs(row_coeff(mirror)) * math.exp(-d * U_CENTERS[-1])

            rows.append({
                "delta": delta,
                "branch": kind,
                "slope_full_window": slope_full,
                "quadratic_curvature_coeff": c2,
                "slope_first_half": slope_first,
                "slope_second_half": slope_second,
                "half_window_delta_slope": slope_second - slope_first,
                "growing_branch_magnitude_at_Umin": growing_edge0,
                "growing_branch_magnitude_at_Umax": growing_edge1,
                "decaying_branch_magnitude_at_Umin": decaying_edge0,
                "decaying_branch_magnitude_at_Umax": decaying_edge1,
                "growing_over_decaying_at_Umin": growing_edge0 / decaying_edge0,
                "growing_over_decaying_at_Umax": growing_edge1 / decaying_edge1,
            })

    result = {
        "experiment": "ROUND6_PAIR_FIRST_COMPLETION",
        "proof_premise": False,
        "gamma_star": GAMMA_STAR,
        "window_width_u": W_WIDTH,
        "rows": rows,
        "reading": (
            "the full-pair signal is the sum of a branch growing as exp(+d*u) at rho "
            "and a branch decaying as exp(-d*u) at the mirror; their magnitude ratio "
            "grows monotonically with u by construction (exp(2 d u)), so any apparent "
            "slope of log|W| for the pair mixes the two branches until the growing one "
            "dominates near U_max; this is why single-branch Round-6 systematically "
            "overstates delta_hat for small delta and short windows"
        ),
    }
    out = Path(__file__).with_name("round6_pair_extended_results.json")
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
