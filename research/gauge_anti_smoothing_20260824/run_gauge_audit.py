#!/usr/bin/env python3
"""Finite gauge audit for the OFF mirror-pair transport.

No zeta sums, no asymptotics, no fitted parameters.  The experiment only evaluates
exact formulas already represented in Lean:

    T_d(R) = [[0, R**(-d)], [R**d, 0]]

and the oriented basis reweighting

    G_lambda = diag(lambda, lambda**(-1)).

It tests whether OFF can be hidden by a per-block gauge versus a single global gauge.
Numerical output is only a replay/control; the identities are algebraic.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
DS = [1e-6, 1e-3, 1e-2, 5e-2, 1e-1, 2.5e-1, 4.9e-1]
TOL = 1e-12


def blocks():
    out = []
    for i in range(len(PRIMES) - 1):
        out.append((f"{PRIMES[i]}->{PRIMES[i+1]}", PRIMES[i+1] / PRIMES[i]))
    for i in range(len(PRIMES) - 2):
        out.append((f"{PRIMES[i]}->{PRIMES[i+2]}", PRIMES[i+2] / PRIMES[i]))
    return out


def oriented_ratio(R: float, d: float) -> float:
    # T_01 / T_10
    return R ** (-2.0 * d)


def gauged_ratio(R: float, d: float, lam: float) -> float:
    # G T G^{-1} multiplies T_01/T_10 by lambda^4.
    return lam**4 * oriented_ratio(R, d)


def flattening_gauge(R: float, d: float) -> float:
    # lambda^4 R^{-2d} = 1
    return R ** (d / 2.0)


def main() -> None:
    B = blocks()
    anchor_name = "5->11"
    anchor_R = 11.0 / 5.0
    report = {
        "formula": {
            "T_d": "[[0,R^(-d)],[R^d,0]]",
            "single_block_flattening_lambda": "R^(d/2)",
            "global_gauge_ratio": "lambda^4 R^(-2d)",
            "two_block_cross_ratio": "(R1/R2)^(-2d)",
        },
        "block_count": len(B),
        "anchor": {"name": anchor_name, "ratio": anchor_R},
        "runs": [],
    }

    for d in DS:
        # Experiment A: independent gauge for every block.
        independent_failures = 0
        for _, R in B:
            lam_i = flattening_gauge(R, d)
            if abs(math.log(gauged_ratio(R, d, lam_i))) > TOL:
                independent_failures += 1

        # Experiment B: one gauge, calibrated once on 5->11, reused everywhere.
        lam = flattening_gauge(anchor_R, d)
        global_rows = []
        for name, R in B:
            g = gauged_ratio(R, d, lam)
            residual = abs(math.log(g))
            global_rows.append(
                {"block": name, "R": R, "gauged_ratio": g, "abs_log_residual": residual}
            )
        nonzero = sum(r["abs_log_residual"] > TOL for r in global_rows)

        # Experiment C: gauge-invariant two-block cross-ratio under ONE global gauge.
        R1, R2 = 7.0 / 5.0, 11.0 / 7.0
        cross = (R1 / R2) ** (-2.0 * d)

        report["runs"].append(
            {
                "d": d,
                "per_block_gauge_flattened": len(B) - independent_failures,
                "per_block_gauge_total": len(B),
                "global_lambda_from_5_to_11": lam,
                "global_nonzero_residual_blocks": nonzero,
                "global_total_blocks": len(B),
                "global_max_abs_log_residual": max(r["abs_log_residual"] for r in global_rows),
                "edge_cross_ratio_5_7_vs_7_11": cross,
                "edge_cross_ratio_abs_log": abs(math.log(cross)),
                "sample": [
                    r
                    for r in global_rows
                    if r["block"] in {"5->7", "7->11", "5->11", "11->13"}
                ],
            }
        )

    out = Path(__file__).resolve().parent / "RESULTS.json"
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
