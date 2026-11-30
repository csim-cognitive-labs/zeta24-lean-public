"""Tour 10X — complex-pole recovery on the REAL prime-only signal.

PURITY: primes only. This script never imports a zeta-zero routine, never reads a
zero manifest and never reads any file with a `gamma` column. Validation against
certified heights happens in a SEPARATE script, after sealing.
"""

from __future__ import annotations

import hashlib
import json
import platform
import sys
import time
from pathlib import Path

import numpy as np

import complex_pole_recovery as cpr
from complex_pole_recovery import pzr

HERE = Path(__file__).resolve().parent

LADDER = {
    5: dict(sigma=0.075, du=0.0142, order=40, band=(0.0, 40.0)),
    10: dict(sigma=0.050, du=0.0098, order=70, band=(0.0, 60.0)),
    25: dict(sigma=0.028, du=0.0056, order=150, band=(0.0, 100.0)),
}

# Same grouping rule as the (amended) synthetic calibration.
ANGLE_TOL_RAD = 1e-6


def build_signal(sigma: float, du: float):
    primes = pzr.load_primes()
    x_max = int(primes[-1])
    u_hi_full = float(np.log(x_max))
    u_hi_eff = u_hi_full - 10.0 * sigma
    u_grid = np.arange(1.0, u_hi_eff, du)

    n_arr, lam_arr = pzr.build_von_mangoldt(primes, x_max)
    log_n = np.log(n_arr)
    weight = lam_arr / np.sqrt(n_arr)

    pole = pzr.pole_of_u(u_grid, sigma)
    arch = pzr.arch_of_u(u_grid, sigma)
    D = pzr.compute_D(u_grid, log_n, weight, sigma, du)
    O = pole + arch - D
    return u_grid, O, dict(x_max=x_max, u_hi_full=u_hi_full, u_hi_eff=u_hi_eff,
                           n_samples=int(len(u_grid)))


def run_rung(rung: int):
    p = LADDER[rung]
    sigma, du, order, band = p["sigma"], p["du"], p["order"], p["band"]
    t0 = time.time()
    u, O, meta = build_signal(sigma, du)

    growth_ceiling = 50.0 * (0.03 / sigma)
    bounded = pzr.self_check_bounded(u, O, max_growth=growth_ceiling)

    poles, sv = cpr.esprit_complex_poles(O, order=order)
    recs = cpr.poles_to_records(poles, du, band=band)
    recs = cpr.dedup_complex(recs)
    recs, resid = cpr.amplitude_and_residual(u, O, recs, sigma)
    groups = cpr.group_by_angle(recs, du, angle_tol_rad=ANGLE_TOL_RAD)

    # Stability: neighbouring ESPRIT order and neighbouring Hankel window.
    stability = {}
    for label, o2 in (("order_minus", max(order - 5, 5)), ("order_plus", order + 5)):
        p2, _ = cpr.esprit_complex_poles(O, order=o2)
        r2 = cpr.dedup_complex(cpr.poles_to_records(p2, du, band=band))
        g2 = cpr.group_by_angle(r2, du, angle_tol_rad=ANGLE_TOL_RAD)
        stability[label] = dict(
            order=o2, n_poles=len(r2), n_groups=len(g2),
            n_multi_groups=sum(1 for g in g2 if g["multiplicity"] >= 2),
        )

    multi = [g for g in groups if g["multiplicity"] >= 2]
    return dict(
        rung=rung, params=p, meta=meta, bounded=bool(bounded),
        elapsed_s=round(time.time() - t0, 1),
        n_poles_in_band=len(recs),
        n_angle_groups=len(groups),
        n_same_angle_multi_groups=len(multi),
        residual_rel=resid,
        singular_values_head=[float(x) for x in sv[:10]],
        groups=[dict(height=g["height"], multiplicity=g["multiplicity"],
                     moduli=g["moduli"], modulus_product=g["modulus_product"],
                     max_abs_log_modulus=g["max_abs_log_modulus"])
                for g in groups],
        poles=recs,
        stability=stability,
    )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    rungs = [int(a) for a in sys.argv[1:]] or [5]
    all_results = {}
    for rung in rungs:
        print(f"=== R{rung} ===", flush=True)
        res = run_rung(rung)
        all_results[str(rung)] = res
        print(f"  samples={res['meta']['n_samples']} bounded={res['bounded']} "
              f"poles={res['n_poles_in_band']} groups={res['n_angle_groups']} "
              f"same-angle-multi={res['n_same_angle_multi_groups']} "
              f"resid={res['residual_rel']:.3e} ({res['elapsed_s']}s)", flush=True)

    # ---- sealing: unvalidated artefacts written and hashed BEFORE validation ----
    csv_path = HERE / "unvalidated_complex_poles.csv"
    cols = ["rung", "pole_real", "pole_imag", "pole_argument", "pole_modulus",
            "log_pole_modulus", "frequency", "transverse_parameter", "amplitude"]
    lines = [",".join(cols)]
    for rung, res in all_results.items():
        for rec in res["poles"]:
            lines.append(",".join(
                [rung] + [repr(rec.get(c, "")) for c in cols[1:]]))
    csv_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    runtime = dict(
        python=sys.version, platform=platform.platform(),
        numpy=np.__version__,
        angle_tol_rad=ANGLE_TOL_RAD,
        note="primes only; no zeta-zero routine, no zero manifest, no gamma column",
    )
    (HERE / "runtime.json").write_text(json.dumps(runtime, indent=2), encoding="utf-8")

    summary_path = HERE / "unvalidated_summary.json"
    summary_path.write_text(json.dumps(all_results, indent=2), encoding="utf-8")

    seal = dict(
        sealed_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        unvalidated_complex_poles_csv_sha256=sha256_file(csv_path),
        unvalidated_summary_json_sha256=sha256_file(summary_path),
        runtime_json_sha256=sha256_file(HERE / "runtime.json"),
        preregistration_md_sha256=sha256_file(HERE / "PREREGISTRATION.md"),
        complex_pole_recovery_py_sha256=sha256_file(HERE / "complex_pole_recovery.py"),
        synthetic_calibration_json_sha256=sha256_file(HERE / "synthetic_calibration.json"),
    )
    (HERE / "recovery_seal.json").write_text(json.dumps(seal, indent=2), encoding="utf-8")
    print("\nSEALED:")
    for k, v in seal.items():
        print(f"  {k} = {v}")


if __name__ == "__main__":
    main()
