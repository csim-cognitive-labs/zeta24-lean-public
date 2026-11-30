from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / "RADIAL_MONOTONICITY_RESULTS.json"

mp.mp.dps = 50


def xi(s: mp.mpc) -> mp.mpc:
    return (
        mp.mpf("0.5")
        * s
        * (s - 1)
        * mp.power(mp.pi, -s / 2)
        * mp.gamma(s / 2)
        * mp.zeta(s)
    )


def modulus_sq(x: float | mp.mpf, t: float | mp.mpf) -> mp.mpf:
    s = mp.mpf("0.5") + mp.mpf(str(x)) + 1j * mp.mpf(str(t))
    return abs(xi(s)) ** 2


def radial_derivative_y_fd(x: float, t: float, hx: float = 1e-4) -> mp.mpf:
    """Finite-difference estimate of d/dy |xi|^2, y=x^2.

    For x>hx, use d/dy=(1/(2x))*d/dx and a centered x-difference.
    At the central edge, use a forward difference in y with dy=hx^2.
    """
    xx = mp.mpf(str(x))
    tt = mp.mpf(str(t))
    h = mp.mpf(str(hx))
    if xx > h:
        return (modulus_sq(xx + h, tt) - modulus_sq(xx - h, tt)) / (4 * xx * h)
    return (modulus_sq(h, tt) - modulus_sq(0, tt)) / (h * h)


def radial_derivative_y_exact(x: float, t: float) -> mp.mpf:
    """Derivative computed from xi and its complex derivatives.

    For x>0:
      M_y = Re(conj(xi(s))*xi'(s))/x.

    At x=0 the removable limit is
      |xi'(s)|^2 + Re(conj(xi(s))*xi''(s)).
    """
    xx = mp.mpf(str(x))
    tt = mp.mpf(str(t))
    s = mp.mpf("0.5") + xx + 1j * tt
    f = xi(s)
    fp = mp.diff(xi, s)
    if xx != 0:
        return mp.re(mp.conj(f) * fp) / xx
    fpp = mp.diff(xi, s, 2)
    return abs(fp) ** 2 + mp.re(mp.conj(f) * fpp)


def run_grid(xs: list[float], t0: float, t1: float, step: float) -> dict:
    ts = np.arange(t0, t1 + 0.5 * step, step)
    count = 0
    negative = []
    min_value = None
    min_point = None
    for x in xs:
        for t in ts:
            value = radial_derivative_y_fd(x, float(t))
            count += 1
            if min_value is None or value < min_value:
                min_value = value
                min_point = [x, float(t)]
            if value < 0:
                negative.append({"x": x, "t": float(t), "value": mp.nstr(value, 25)})
    return {
        "point_count": count,
        "x_grid": xs,
        "t_range": [t0, t1, step],
        "negative_count": len(negative),
        "negative_examples": negative[:20],
        "minimum_sampled_value": mp.nstr(min_value, 25),
        "minimum_sampled_point": min_point,
    }


def crosscheck(points: list[tuple[float, float]]) -> list[dict]:
    rows = []
    for x, t in points:
        exact = radial_derivative_y_exact(x, t)
        fd = radial_derivative_y_fd(x, t, 1e-5)
        rel = abs(exact - fd) / (abs(exact) + mp.mpf("1e-1000"))
        rows.append({
            "x": x,
            "t": t,
            "exact": mp.nstr(exact, 25),
            "finite_difference": mp.nstr(fd, 25),
            "relative_difference": mp.nstr(rel, 12),
        })
    return rows


def main() -> None:
    xs = [0, 0.001, 0.005, 0.01, 0.025, 0.05, 0.1, 0.2, 0.3, 0.4, 0.475, 0.49, 0.499]

    result = {
        "precision_decimal_digits": mp.mp.dps,
        "quantity": "d/dy |xi(1/2+sqrt(y)+it)|^2",
        "interpretation": "negative value is a necessary local signature immediately left of any strict-right OFF zero",
        "certified_interval_arithmetic": False,
        "grid_10_250_step_2": run_grid(xs, 10, 250, 2),
        "grid_10_1000_step_5": run_grid(xs, 10, 1000, 5),
        "analytic_derivative_crosscheck": crosscheck([
            (0.0, 10.0),
            (0.001, 14.134725141734693),
            (0.1, 15.58),
            (0.3, 100.0),
            (0.499, 250.0),
            (0.49, 1000.0),
        ]),
        "proof_claim": False,
        "riemann_hypothesis_proved": False,
    }

    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
