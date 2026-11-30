"""Tour 10X — pre-registered synthetic calibration (PREREGISTRATION.md §4, §5).

Runs BEFORE any real signal. If these controls fail, the verdict is B and the real
signal is never touched.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

import complex_pole_recovery as cpr

HERE = Path(__file__).resolve().parent

# Tour 10T ladder parameters, verbatim (run_recovery.LADDER_PARAMS).
LADDER = {
    5: dict(sigma=0.075, du=0.0142, order=40, band=(0.0, 40.0)),
    10: dict(sigma=0.050, du=0.0098, order=70, band=(0.0, 60.0)),
    25: dict(sigma=0.028, du=0.0056, order=150, band=(0.0, 100.0)),
}

NEAR_COLLISION_SEPARATIONS = (0.05, 0.02, 0.005)

U_LO = 1.0
U_HI = 16.0  # same window scale as the Tour 10T R5 grid

# Pre-registered a priori acceptance thresholds (PREREGISTRATION.md §4).
ANGLE_TOL_RAD = 1e-6  # AMENDEMENT 1: pole-precision scale, not a physical scale
MODULUS_REL_TOL = 0.25          # of |delta*du|
RECIPROCITY_TOL = 1e-3          # |product of moduli - 1|
HEIGHT_TOL = 1e-3


def u_grid(du: float) -> np.ndarray:
    return np.arange(U_LO, U_HI, du)


def analyse(members, sigma, du, order, band, use_longdouble=False):
    u = u_grid(du)
    y = cpr.synthetic_O(u, members, sigma)
    poles, sv = cpr.esprit_complex_poles(y, order=order, use_longdouble=use_longdouble)
    recs = cpr.poles_to_records(poles, du, band=band)
    recs = cpr.dedup_complex(recs)
    recs, resid = cpr.amplitude_and_residual(u, y, recs, sigma)
    groups = cpr.group_by_angle(recs, du, angle_tol_rad=ANGLE_TOL_RAD)
    return u, y, recs, groups, resid


def group_near(groups, gamma, du):
    """The recovered angle-group closest to the true height gamma."""
    if not groups:
        return None
    target = gamma * du
    return min(groups, key=lambda g: abs(g["angle"] - target))


def case_online_single(sigma, du, order, band, gamma=14.13, delta_ref=0.03):
    members = [(gamma, 0.0, 1.0)]
    u, y, recs, groups, resid = analyse(members, sigma, du, order, band)
    g = group_near(groups, gamma, du)
    sep = abs(delta_ref * du)  # the off-line separation this must NOT fabricate
    ok = (
        g is not None
        and g["multiplicity"] == 1
        and abs(g["height"] - gamma) <= HEIGHT_TOL
        and g["max_abs_log_modulus"] <= MODULUS_REL_TOL * sep
    )
    return dict(
        case="CONTROL_ONLINE_SINGLE", gamma=gamma, delta=0.0, passed=bool(ok),
        multiplicity=(g["multiplicity"] if g else 0),
        height=(g["height"] if g else None),
        height_error=(abs(g["height"] - gamma) if g else None),
        moduli=(g["moduli"] if g else []),
        max_abs_log_modulus=(g["max_abs_log_modulus"] if g else None),
        allowed_max_abs_log_modulus=MODULUS_REL_TOL * sep,
        n_poles_in_band=len(recs), residual=resid,
    )


def case_offline_pair(sigma, du, order, band, gamma=14.13, delta=0.03):
    members = [(gamma, delta, 1.0)]
    u, y, recs, groups, resid = analyse(members, sigma, du, order, band)
    g = group_near(groups, gamma, du)
    expected_log = delta * du
    ok = False
    detail = {}
    if g is not None and g["multiplicity"] >= 2:
        logs = sorted(math.log(m) for m in g["moduli"])
        lo, hi = logs[0], logs[-1]
        detail = dict(log_modulus_low=lo, log_modulus_high=hi,
                      expected_log_modulus=expected_log)
        ok = (
            hi > 0 > lo
            and abs(hi - expected_log) <= MODULUS_REL_TOL * expected_log
            and abs(lo + expected_log) <= MODULUS_REL_TOL * expected_log
            and abs(g["modulus_product"] - 1.0) <= RECIPROCITY_TOL
            and abs(g["height"] - gamma) <= HEIGHT_TOL
        )
    return dict(
        case="CONTROL_OFFLINE_PAIR", gamma=gamma, delta=delta, passed=bool(ok),
        multiplicity=(g["multiplicity"] if g else 0),
        height=(g["height"] if g else None),
        height_error=(abs(g["height"] - gamma) if g else None),
        moduli=(g["moduli"] if g else []),
        modulus_product=(g["modulus_product"] if g else None),
        n_poles_in_band=len(recs), residual=resid, **detail,
    )


def case_two_distinct_heights(sigma, du, order, band, g1=14.13, g2=21.02):
    members = [(g1, 0.0, 1.0), (g2, 0.0, 1.0)]
    u, y, recs, groups, resid = analyse(members, sigma, du, order, band)
    a = group_near(groups, g1, du)
    b = group_near(groups, g2, du)
    ok = (
        a is not None and b is not None
        and a is not b
        and a["multiplicity"] == 1 and b["multiplicity"] == 1
        and abs(a["height"] - g1) <= HEIGHT_TOL
        and abs(b["height"] - g2) <= HEIGHT_TOL
    )
    return dict(
        case="CONTROL_TWO_DISTINCT_HEIGHTS", gammas=[g1, g2], passed=bool(ok),
        multiplicities=[a["multiplicity"] if a else 0, b["multiplicity"] if b else 0],
        heights=[a["height"] if a else None, b["height"] if b else None],
        n_poles_in_band=len(recs), residual=resid,
    )


def assert_preregistration_consistent(du: float, min_sep: float) -> None:
    """A tolerance coarser than the separation under test can never be met.

    AMENDEMENT 1: this assertion makes a self-contradictory pre-registration
    impossible; it runs before any computation.
    """
    limit = 0.25 * min_sep * du
    assert ANGLE_TOL_RAD < limit, (
        f"inconsistent pre-registration: ANGLE_TOL_RAD={ANGLE_TOL_RAD} "
        f"must be < {limit} (0.25 * min height separation {min_sep} * du {du})"
    )


def case_near_collision(sigma, du, order, band, gamma=14.13, sep=0.05):
    """Two DIFFERENT heights, very close, both on the line.

    Must not be reported as one height carrying two members: that is the exact
    confusion which would invalidate the cardinal reading.
    """
    members = [(gamma, 0.0, 1.0), (gamma + sep, 0.0, 1.0)]
    u, y, recs, groups, resid = analyse(members, sigma, du, order, band)
    a = group_near(groups, gamma, du)
    b = group_near(groups, gamma + sep, du)
    ok = (
        a is not None and b is not None and a is not b
        and a["multiplicity"] == 1 and b["multiplicity"] == 1
        and abs(a["height"] - gamma) <= HEIGHT_TOL
        and abs(b["height"] - (gamma + sep)) <= HEIGHT_TOL
    )
    return dict(
        case="CONTROL_NEAR_COLLISION", separation=sep,
        gammas=[gamma, gamma + sep], passed=bool(ok),
        distinct_groups=bool(a is not None and b is not None and a is not b),
        multiplicities=[a["multiplicity"] if a else 0, b["multiplicity"] if b else 0],
        heights=[a["height"] if a else None, b["height"] if b else None],
        n_poles_in_band=len(recs), residual=resid,
    )


def main() -> None:
    results = {"ladder": {}, "thresholds": dict(
        angle_tol_rad=ANGLE_TOL_RAD, modulus_rel_tol=MODULUS_REL_TOL,
        reciprocity_tol=RECIPROCITY_TOL, height_tol=HEIGHT_TOL,
        u_lo=U_LO, u_hi=U_HI)}

    for rung, p in LADDER.items():
        sigma, du, order, band = p["sigma"], p["du"], p["order"], p["band"]
        assert_preregistration_consistent(du, min(NEAR_COLLISION_SEPARATIONS))
        block = {"params": p, "cases": []}
        block["cases"].append(case_online_single(sigma, du, order, band))
        for delta in (0.03, 0.05, 0.10):
            block["cases"].append(case_offline_pair(sigma, du, order, band, delta=delta))
            block["cases"].append(
                case_offline_pair(sigma, du, order, band, gamma=21.02, delta=delta))
        block["cases"].append(case_two_distinct_heights(sigma, du, order, band))
        for sep in NEAR_COLLISION_SEPARATIONS:
            block["cases"].append(case_near_collision(sigma, du, order, band, sep=sep))
        block["all_passed"] = all(c["passed"] for c in block["cases"])
        results["ladder"][str(rung)] = block

    results["SYNTHETIC_ONLINE_SINGLE_PASS"] = all(
        c["passed"] for b in results["ladder"].values()
        for c in b["cases"] if c["case"] == "CONTROL_ONLINE_SINGLE")
    results["SYNTHETIC_OFFLINE_PAIR_PASS"] = all(
        c["passed"] for b in results["ladder"].values()
        for c in b["cases"] if c["case"] == "CONTROL_OFFLINE_PAIR")
    results["SYNTHETIC_TWO_HEIGHTS_PASS"] = all(
        c["passed"] for b in results["ladder"].values()
        for c in b["cases"] if c["case"] == "CONTROL_TWO_DISTINCT_HEIGHTS")
    results["SYNTHETIC_NEAR_COLLISION_PASS"] = all(
        c["passed"] for b in results["ladder"].values()
        for c in b["cases"] if c["case"] == "CONTROL_NEAR_COLLISION")

    out = HERE / "synthetic_calibration.json"
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")

    for rung, b in results["ladder"].items():
        print(f"--- R{rung} (sigma={b['params']['sigma']}, du={b['params']['du']}) ---")
        for c in b["cases"]:
            tag = "PASS" if c["passed"] else "FAIL"
            extra = ""
            if c["case"] == "CONTROL_OFFLINE_PAIR":
                extra = (f" delta={c['delta']} gamma={c['gamma']} mult={c['multiplicity']}"
                         f" moduli={[round(m,7) for m in c['moduli']]}")
            elif c["case"] == "CONTROL_ONLINE_SINGLE":
                extra = (f" mult={c['multiplicity']}"
                         f" |log|mod||={c['max_abs_log_modulus']}")
            else:
                sep = c.get("separation")
                extra = f" mult={c.get('multiplicities')}" + (f" sep={sep}" if sep else "")
            print(f"  {tag} {c['case']}{extra}")
    print()
    for k in ("SYNTHETIC_ONLINE_SINGLE_PASS", "SYNTHETIC_OFFLINE_PAIR_PASS",
              "SYNTHETIC_TWO_HEIGHTS_PASS", "SYNTHETIC_NEAR_COLLISION_PASS"):
        print(f"{k} = {results[k]}")
    print(f"\nwritten: {out}")


if __name__ == "__main__":
    main()
