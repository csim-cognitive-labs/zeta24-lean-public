from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np


HERE = Path(__file__).resolve().parent
RESULTS_OUT = HERE / "RESULTS.json"
TDD_OUT = HERE / "TDD_RESULTS.json"
CHECKPOINT_OUT = HERE / "NUMERIC_CHECKPOINT.json"
PREREG = json.loads((HERE / "PREREGISTRATION.json").read_text(encoding="utf-8"))

mp.mp.dps = 38


def xi_s(s: mp.mpc) -> mp.mpc:
    return (
        mp.mpf("0.5")
        * s
        * (s - 1)
        * mp.power(mp.pi, -s / 2)
        * mp.gamma(s / 2)
        * mp.zeta(s)
    )


def xi_xt(x: mp.mpf, t: mp.mpf) -> mp.mpc:
    return xi_s(mp.mpf("0.5") + x + 1j * t)


def A(x: mp.mpf, t: mp.mpf) -> mp.mpf:
    return mp.re(xi_xt(x, t))


def G(x: mp.mpf, t: mp.mpf) -> mp.mpf:
    if x == 0:
        return -mp.diff(lambda u: mp.re(xi_xt(mp.mpf("0"), u)), t)
    return mp.im(xi_xt(x, t)) / x


def h(t: mp.mpf) -> mp.mpf:
    return mp.re(xi_xt(mp.mpf("0"), t))


def bisect_root(f, a: float, b: float, iterations: int = 34) -> float:
    aa, bb = mp.mpf(a), mp.mpf(b)
    fa = f(aa)
    for _ in range(iterations):
        mid = (aa + bb) / 2
        fm = f(mid)
        if fa * fm <= 0:
            bb = mid
        else:
            aa, fa = mid, fm
    return float((aa + bb) / 2)


def roots_by_sign(x: float, kind: str, lo: float, hi: float, step: float) -> list[float]:
    xx = mp.mpf(str(x))
    f = (lambda t: A(xx, t)) if kind == "A" else (lambda t: G(xx, t))
    roots: list[float] = []
    a = lo
    fa = f(mp.mpf(str(a)))
    while a + step <= hi + 1e-12:
        b = min(hi, a + step)
        fb = f(mp.mpf(str(b)))
        if fa == 0:
            root = a
        elif fa * fb < 0:
            root = bisect_root(f, a, b)
        else:
            root = None
        if root is not None and (not roots or abs(root - roots[-1]) > 1e-7):
            roots.append(float(root))
        a, fa = b, fb
        if b == hi:
            break
    return roots


def rvm_spacing(t: float) -> float:
    return 2 * math.pi / math.log(t / (2 * math.pi))


def xi_derivatives(x: float, t: float) -> tuple[mp.mpc, mp.mpc, mp.mpc]:
    s = mp.mpf("0.5") + mp.mpf(str(x)) + 1j * mp.mpf(str(t))
    return xi_s(s), mp.diff(xi_s, s), mp.diff(xi_s, s, 2)


def differential_observables(x: float, t: float) -> dict[str, float]:
    xx = mp.mpf(str(x))
    f, fp, fpp = xi_derivatives(x, t)
    aval = mp.re(f)
    gval = mp.im(f) / xx
    ay = mp.re(fp) / (2 * xx)
    at = -mp.im(fp)
    gy = (xx * mp.im(fp) - mp.im(f)) / (2 * xx**3)
    gt = mp.re(fp) / xx
    jac = ay * gt - at * gy
    phase_speed_t = aval * gt - gval * at
    ayy = mp.re(fpp) / (4 * xx**2) - mp.re(fp) / (4 * xx**3)
    ayt = -mp.im(fpp) / (2 * xx)
    att = -mp.re(fpp)
    n = xx * mp.im(fp) - mp.im(f)
    gyy = mp.im(fpp) / (4 * xx**3) - 3 * n / (4 * xx**5)
    gyt = (xx * mp.re(fpp) - mp.re(fp)) / (2 * xx**3)
    gtt = -mp.im(fpp) / xx
    return {
        "A": float(aval),
        "G": float(gval),
        "Ay": float(ay),
        "At": float(at),
        "Gy": float(gy),
        "Gt": float(gt),
        "J": float(jac),
        "phase_speed_t": float(phase_speed_t),
        "Ayy": float(ayy),
        "Ayt": float(ayt),
        "Att": float(att),
        "Gyy": float(gyy),
        "Gyt": float(gyt),
        "Gtt": float(gtt),
    }


def implicit_geometry(kind: str, x: float, t: float) -> dict[str, float | None]:
    d = differential_observables(x, t)
    if kind == "A":
        fy, ft, fyy, fyt, ftt = d["Ay"], d["At"], d["Ayy"], d["Ayt"], d["Att"]
    else:
        fy, ft, fyy, fyt, ftt = d["Gy"], d["Gt"], d["Gyy"], d["Gyt"], d["Gtt"]
    if abs(ft) < 1e-300:
        return {"dt_dy": None, "d2t_dy2": None}
    velocity = -fy / ft
    curvature = -(fyy + 2 * fyt * velocity + ftt * velocity * velocity) / ft
    return {"dt_dy": velocity, "d2t_dy2": curvature}


def run_ag_scan() -> tuple[list[dict], dict]:
    cfg = PREREG["holdout"]
    rows = []
    curvature_samples = []
    wronskian_signs: set[int] = set()
    global_mid_phase_min = math.inf
    for x in cfg["AG_radial_x_grid"]:
        ar = roots_by_sign(x, "A", cfg["AG_height_domain"][0], cfg["AG_height_domain"][1], cfg["AG_scan_step"])
        gr = roots_by_sign(x, "G", cfg["AG_height_domain"][0], cfg["AG_height_domain"][1], cfg["AG_scan_step"])
        merged = sorted([(t, "A") for t in ar] + [(t, "G") for t in gr])
        strict = all(merged[i][1] != merged[i + 1][1] for i in range(len(merged) - 1))
        adjacent = []
        phase_speeds = []
        for i in range(len(merged) - 1):
            if merged[i][1] == merged[i + 1][1]:
                continue
            tmid = (merged[i][0] + merged[i + 1][0]) / 2
            gap = merged[i + 1][0] - merged[i][0]
            ratio = gap / rvm_spacing(tmid)
            adjacent.append((gap, ratio))
            phase_speeds.append(differential_observables(x, tmid)["phase_speed_t"])
        if phase_speeds:
            global_mid_phase_min = min(global_mid_phase_min, min(phase_speeds))
        for t in np.linspace(12, 248, 25):
            j = differential_observables(x, float(t))["J"]
            wronskian_signs.add(0 if abs(j) < 1e-30 else (1 if j > 0 else -1))
        if x in (0.1, 0.3, 0.49):
            for kind, roots in (("A", ar[:4]), ("G", gr[:4])):
                for root in roots:
                    curvature_samples.append({
                        "kind": kind,
                        "x": x,
                        "t": root,
                        **implicit_geometry(kind, x, root),
                    })
        rows.append({
            "x": x,
            "A_root_count": len(ar),
            "G_root_count": len(gr),
            "strict_interlacing": strict,
            "min_adjacent_gap": min(v[0] for v in adjacent),
            "min_gap_over_RvM_spacing": min(v[1] for v in adjacent),
            "max_gap_over_RvM_spacing": max(v[1] for v in adjacent),
            "midpoint_phase_speed_min": min(phase_speeds),
            "midpoint_phase_speed_max": max(phase_speeds),
        })
    diagnostics = {
        "curvature_samples": curvature_samples,
        "curvature_signs_A": sorted({0 if r["d2t_dy2"] is None or abs(r["d2t_dy2"]) < 1e-20 else (1 if r["d2t_dy2"] > 0 else -1) for r in curvature_samples if r["kind"] == "A"}),
        "curvature_signs_G": sorted({0 if r["d2t_dy2"] is None or abs(r["d2t_dy2"]) < 1e-20 else (1 if r["d2t_dy2"] > 0 else -1) for r in curvature_samples if r["kind"] == "G"}),
        "global_J_signs_on_grid": sorted(wronskian_signs),
        "global_midpoint_phase_speed_min": global_mid_phase_min,
    }
    return rows, diagnostics


def run_jet_holdout() -> dict:
    cfg = PREREG["holdout"]
    gammas = [mp.im(mp.zetazero(n)) for n in range(61, 121)]
    xgrid = [mp.mpf(str(x)) for x in cfg["jet_x_grid"]]
    rows = []
    derivative_cache = []
    for t in gammas:
        derivative_cache.append([mp.diff(h, t, 2 * j + 1) for j in range(5)])
    for order in cfg["jet_orders"]:
        sign_errors = 0
        max_relative_error = 0.0
        worst = None
        for idx, t in enumerate(gammas):
            for x in xgrid:
                y = x * x
                approx = mp.fsum(
                    (-1) ** (j + 1) * derivative_cache[idx][j] * y**j / mp.factorial(2 * j + 1)
                    for j in range(order + 1)
                )
                exact = G(x, t)
                bad = int(mp.sign(approx) != mp.sign(exact))
                rel = float(abs(approx - exact) / (abs(exact) + mp.mpf("1e-80")))
                sign_errors += bad
                if rel > max_relative_error:
                    max_relative_error = rel
                    worst = {"rank": idx + 61, "x": float(x), "gamma": float(t)}
        rows.append({
            "N": order,
            "sign_errors": sign_errors,
            "max_relative_error": max_relative_error,
            "worst_case": worst,
        })
    return {
        "ranks": "61..120",
        "x_grid": cfg["jet_x_grid"],
        "orders": rows,
        "H35_pass": rows[2]["sign_errors"] == 0 and rows[2]["max_relative_error"] < 1e-3,
        "analytic_uniform_tail_proved": False,
    }


ZERO_ORDINATES = [float(mp.im(mp.zetazero(n))) for n in range(1, 140)]


def contour_t_grid(t0: float, t1: float) -> list[float]:
    pts = list(np.arange(t0, t1, 0.08))
    for gamma in ZERO_ORDINATES:
        if gamma > t1:
            break
        if gamma >= t0:
            pts.extend(np.arange(max(t0, gamma - 0.012), min(t1, gamma + 0.012), 0.00025))
    pts.append(t1)
    return sorted(set(round(float(x), 12) for x in pts))


def winding_from_values(vals: list[complex], ranges: dict[str, tuple[int, int]]) -> dict:
    increments = []
    for i, value in enumerate(vals):
        ratio = vals[(i + 1) % len(vals)] / value
        increments.append(math.atan2(ratio.imag, ratio.real))
    left_start, left_end = ranges["left"]
    return {
        "raw_winding": sum(increments) / (2 * math.pi),
        "nearest_integer": int(round(sum(increments) / (2 * math.pi))),
        "distance_to_integer": abs(sum(increments) / (2 * math.pi) - round(sum(increments) / (2 * math.pi))),
        "max_phase_increment": max(abs(v) for v in increments),
        "min_abs_zeta_on_sampled_boundary": min(abs(v) for v in vals),
        "sample_count": len(vals),
        "left_edge_phase_flux": sum(increments[left_start:left_end]) / (2 * math.pi),
    }


def run_contours() -> dict:
    cfg = PREREG["holdout"]
    tops = [height + cfg["contour_top_offset"] for height in cfg["new_contour_heights"]]
    master_ts = contour_t_grid(cfg["contour_bottom"], max(tops))
    master_ts = sorted(set(master_ts + tops))
    sigmas = [cfg["center_control_left_boundary"], cfg["strict_right_left_boundary"], cfg["right_boundary"]]
    with mp.workdps(25):
        vertical_values = {
            sigma: {t: complex(mp.zeta(complex(sigma, t))) for t in master_ts}
            for sigma in sigmas
        }

    def cached_winding(a: float, t1: float) -> dict:
        ts = [t for t in master_ts if t <= t1]
        if ts[-1] != t1:
            ts.append(t1)
        bottom_sigmas = list(np.linspace(a, cfg["right_boundary"], 120, endpoint=False))
        top_sigmas = list(np.linspace(cfg["right_boundary"], a, 120, endpoint=False))
        with mp.workdps(25):
            bottom = [complex(mp.zeta(complex(s, cfg["contour_bottom"]))) for s in bottom_sigmas]
            top = [complex(mp.zeta(complex(s, t1))) for s in top_sigmas]
        vals: list[complex] = []
        ranges = {}
        start = len(vals); vals += bottom; ranges["bottom"] = (start, len(vals))
        start = len(vals); vals += [vertical_values[cfg["right_boundary"]][t] for t in ts[:-1]]; ranges["right"] = (start, len(vals))
        start = len(vals); vals += top; ranges["top"] = (start, len(vals))
        start = len(vals); vals += [vertical_values[a][t] for t in reversed(ts[1:])]; ranges["left"] = (start, len(vals))
        return winding_from_values(vals, ranges)

    rows = []
    flux_residuals = []
    for height in cfg["new_contour_heights"]:
        top = height + cfg["contour_top_offset"]
        control = cached_winding(cfg["center_control_left_boundary"], top)
        strict = cached_winding(cfg["strict_right_left_boundary"], top)
        residual = control["left_edge_phase_flux"] - strict["left_edge_phase_flux"] - control["nearest_integer"]
        flux_residuals.append(residual)
        rows.append({"T": height, "top": top, "center_control": control, "strict_right": strict, "H39_flux_residual": residual})
    return {
        "rows": rows,
        "control_windings": [r["center_control"]["nearest_integer"] for r in rows],
        "strict_right_windings": [r["strict_right"]["nearest_integer"] for r in rows],
        "max_phase_increment": max(max(r["center_control"]["max_phase_increment"], r["strict_right"]["max_phase_increment"]) for r in rows),
        "H39_residual_range": [min(flux_residuals), max(flux_residuals)],
        "interval_certified": False,
    }


def synthetic_controls() -> dict:
    cfg = PREREG["synthetic_controls"]
    rows = []
    convexity_signs: set[int] = set()
    h38_distinguishes = True
    for gamma in cfg["gammas"]:
        center_recip = None
        for beta in cfg["betas"]:
            x = beta - 0.5
            s = mp.mpf(str(beta)) + 1j * mp.mpf(str(gamma))
            value = xi_s(s)
            radial_second = 4 * x * x
            discrim = -16 * x * x * gamma * gamma
            reciprocal_square_sum = 4 * ((x * x - gamma * gamma) / ((x * x + gamma * gamma) ** 2))
            if x == 0:
                center_recip = reciprocal_square_sum
                radial_logabs_second = None
            else:
                radial_logabs_second = float(mp.diff(lambda u: mp.log(abs(xi_xt(u, mp.mpf(str(gamma))))), mp.mpf(str(x)), 2))
                convexity_signs.add(0 if abs(radial_logabs_second) < 1e-15 else (1 if radial_logabs_second > 0 else -1))
                if center_recip is not None and math.copysign(1, reciprocal_square_sum) != math.copysign(1, center_recip):
                    h38_distinguishes = h38_distinguishes and True
            mirror_beta = 1 - beta
            mirror_value = xi_s(mp.mpf(str(mirror_beta)) + 1j * mp.mpf(str(gamma)))
            scale_ratios = []
            for scale in cfg["scales"]:
                rho = complex(beta, gamma)
                sigma = complex(1 - beta, gamma)
                own = abs(complex(scale) ** rho / (rho * (rho + 1)))
                mir = abs(complex(scale) ** sigma / (sigma * (sigma + 1)))
                scale_ratios.append(own / mir)
            rows.append({
                "classification": cfg["classification"],
                "beta": beta,
                "mirror_beta": mirror_beta,
                "gamma": gamma,
                "abs_xi": float(abs(value)),
                "mirror_conjugation_residual": float(abs(mirror_value - mp.conj(value))),
                "radial_second_moment": radial_second,
                "quartet_discriminant": discrim,
                "quartet_reciprocal_square_sum_real": reciprocal_square_sum,
                "radial_log_abs_second_derivative": radial_logabs_second,
                "mirror_row_amplitude_ratios_by_scale": scale_ratios,
                "amplitude_ratio_strictly_monotone": all(scale_ratios[i + 1] > scale_ratios[i] for i in range(len(scale_ratios) - 1)) or all(scale_ratios[i + 1] < scale_ratios[i] for i in range(len(scale_ratios) - 1)),
            })
    off_rows = [r for r in rows if r["beta"] != 0.5]
    center_signs = {math.copysign(1, r["quartet_reciprocal_square_sum_real"]) for r in rows if r["beta"] == 0.5}
    off_signs = {math.copysign(1, r["quartet_reciprocal_square_sum_real"]) for r in off_rows}
    h38_distinguishes = center_signs.isdisjoint(off_signs)
    return {
        "rows": rows,
        "all_points_explicitly_synthetic": True,
        "radial_log_abs_convexity_signs": sorted(convexity_signs),
        "H30_fixed_convexity_survives": len(convexity_signs) <= 1,
        "H26_amplitude_ratio_monotone_all_OFF": all(r["amplitude_ratio_strictly_monotone"] for r in off_rows),
        "H38_sign_distinguishes_center_from_OFF": h38_distinguishes,
        "H34_uniform_radial_cost_possible": False,
        "H34_obstruction": "4*x^2 tends to zero for synthetic OFF controls as x tends to zero",
    }


def main() -> None:
    if CHECKPOINT_OUT.exists():
        checkpoint = json.loads(CHECKPOINT_OUT.read_text(encoding="utf-8"))
        ag_rows = checkpoint["ag_rows"]
        differential = checkpoint["differential"]
        jet = checkpoint["jet"]
    else:
        ag_rows, differential = run_ag_scan()
        jet = run_jet_holdout()
        CHECKPOINT_OUT.write_text(json.dumps({
            "protocol_source": "PREREGISTRATION.json",
            "ag_rows": ag_rows,
            "differential": differential,
            "jet": jet,
        }, indent=2), encoding="utf-8")
    contours = run_contours()
    synth = synthetic_controls()
    h36_pass = all(r["midpoint_phase_speed_min"] > 0 for r in ag_rows)
    h37_pass = all(r["strict_interlacing"] and r["min_gap_over_RvM_spacing"] >= 0.12 for r in ag_rows)
    results = {
        "campaign": PREREG["campaign"],
        "protocol_source": "PREREGISTRATION.json",
        "scientific_classification": "NUMERIC_EXPERIMENT_UNLESS_EXPLICITLY_MARKED_EXACT",
        "AG_holdout": {
            "rows": ag_rows,
            "all_sections_strict_interlacing": all(r["strict_interlacing"] for r in ag_rows),
            "global_min_gap": min(r["min_adjacent_gap"] for r in ag_rows),
            "global_min_gap_over_RvM_spacing": min(r["min_gap_over_RvM_spacing"] for r in ag_rows),
            "H36_pass": h36_pass,
            "H37_pass": h37_pass,
        },
        "differential_diagnostics": differential,
        "jet_holdout": jet,
        "right_half_contours": contours,
        "synthetic_controls": synth,
        "pre_registered_new_hypothesis_verdicts": {
            "H35": "PASS_NUMERIC" if jet["H35_pass"] else "REFUTED",
            "H36": "PASS_NUMERIC" if h36_pass else "REFUTED",
            "H37": "PASS_NUMERIC" if h37_pass else "REFUTED",
            "H38": "PASS_NUMERIC" if synth["H38_sign_distinguishes_center_from_OFF"] else "REFUTED",
            "H39": "OPEN_NUMERIC_DIAGNOSTIC",
        },
        "hypothesis_statuses": {
            "LEAN_PROVED": ["H10", "H11", "H20", "H21"],
            "PAPER_PROVED": ["H5"],
            "NUMERIC_SUPPORTED": ["H2", "H3", "H4", "H6", "H7", "H14", "H35", "H36", "H37"],
            "OPEN": ["H9", "H13", "H28", "H39"],
            "TARGET_STRENGTH": ["H1", "H12", "H29"],
            "RH_HARD_EQUIVALENT": ["H22", "H25", "H33"],
            "REFUTED": ["H8", "H23", "H24", "H30", "H32", "H34", "H38"],
            "CLOSED_NEGATIVE": ["H26", "H27", "H31"],
        },
        "summary": {
            "hypotheses_tested": 34,
            "hypotheses_proved": 5,
            "hypotheses_refuted_or_closed_negative": 10,
            "hypotheses_target_strength": 3,
            "hypotheses_numeric_only": 9,
            "hypotheses_open": 4,
        },
        "best_surviving_route": "H2 preserved strict A/G interlacing",
        "formal_interface": "H12 concrete rightHalfMultiplicityNat",
        "first_exact_missing_theorem": "independent raw strict-right rectangle count bound by a remainder tending to zero",
        "riemann_hypothesis_proved": False,
    }
    tdd = {
        "jet_holdout": jet,
        "AG_H36_H37": results["AG_holdout"],
        "contour_holdout": contours,
        "synthetic_controls": synth,
        "candidate_retained_as_theorem": False,
        "reason": "No numeric candidate supplies an independent uniform analytic theorem excluding all OFF zeros or bounding rightHalfMultiplicityNat.",
    }
    RESULTS_OUT.write_text(json.dumps(results, indent=2), encoding="utf-8")
    TDD_OUT.write_text(json.dumps(tdd, indent=2), encoding="utf-8")
    print(json.dumps({
        "AG_sections": len(ag_rows),
        "AG_all_interlace": results["AG_holdout"]["all_sections_strict_interlacing"],
        "min_gap_ratio": results["AG_holdout"]["global_min_gap_over_RvM_spacing"],
        "H35": results["pre_registered_new_hypothesis_verdicts"]["H35"],
        "H36": results["pre_registered_new_hypothesis_verdicts"]["H36"],
        "H37": results["pre_registered_new_hypothesis_verdicts"]["H37"],
        "H38": results["pre_registered_new_hypothesis_verdicts"]["H38"],
        "strict_right_windings": contours["strict_right_windings"],
    }, indent=2))


if __name__ == "__main__":
    main()
