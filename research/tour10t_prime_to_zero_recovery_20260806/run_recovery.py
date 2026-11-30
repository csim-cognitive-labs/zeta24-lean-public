#!/usr/bin/env python
"""
Tour 10T recovery CLI. PURITY: this file must never import/call any
zeta-evaluating routine and must never read the zero manifest. See
tests/test_tour10t_prime_to_zero_recovery.py for the enforced checks.
"""
import argparse
import hashlib
import json
import math
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_zero_recovery as pzr

HERE = os.path.dirname(os.path.abspath(__file__))

STAGE_PARAMS = {
    5: dict(sigma=0.03, n_target=5, order=160, band=(0.0, 80.0)),
    100: dict(sigma=0.004, n_target=100, order=1500, band=(0.0, 250.0)),
}

# Corrective-round ladder: sigma/du/order/band preregistered in
# PREREGISTRATION.md section 11.4 via the a priori tail-budget criterion
# (tail_mass/target_mass < 0.05, from the classical Riemann-von Mangoldt
# density alone) BEFORE any of these rungs were run.
LADDER_PARAMS = {
    5:   dict(sigma=0.075, du=0.0142, order=40,  band=(0.0, 40.0)),
    10:  dict(sigma=0.050, du=0.0098, order=70,  band=(0.0, 60.0)),
    25:  dict(sigma=0.028, du=0.0056, order=150, band=(0.0, 100.0)),
    50:  dict(sigma=0.017, du=0.0029, order=350, band=(0.0, 160.0)),
    100: dict(sigma=0.010, du=0.0020, order=600, band=(0.0, 260.0)),
}


def build_u_grid(sigma, x_max, u_lo=1.0, margin_sigmas=10.0, du=None):
    u_hi_full = math.log(x_max)
    u_hi_eff = u_hi_full - margin_sigmas * sigma
    if du is None:
        du = sigma / 8.0
    u_grid = np.arange(u_lo, u_hi_eff, du)
    return u_grid, du, u_hi_full, u_hi_eff


def run_stage(stage, corrupt=None, drop_prime_powers=False, out_prefix="",
              census_path=None, x_max=15485863):
    params = STAGE_PARAMS[stage]
    sigma = params["sigma"]
    n_target = params["n_target"]
    order = params["order"]
    band = params["band"]

    t_start = time.time()
    primes = pzr.load_primes(census_path or pzr.DEFAULT_CENSUS_PATH)

    corruption_log = {}
    if corrupt is not None:
        primes, corruption_log = corrupt(primes)

    n_arr, lam_arr = pzr.build_von_mangoldt(list(primes), x_max)
    if drop_prime_powers:
        mask = n_arr.astype(np.int64) == np.round(n_arr).astype(np.int64)
        # keep only n that are themselves prime (k=1): n in primes set
        prime_set = np.asarray(sorted(primes), dtype=np.int64)
        is_prime_mask = np.isin(n_arr.astype(np.int64), prime_set)
        n_arr = n_arr[is_prime_mask]
        lam_arr = lam_arr[is_prime_mask]

    log_n = np.log(n_arr)
    weight = lam_arr / np.sqrt(n_arr)

    u_grid, du, u_hi_full, u_hi_eff = build_u_grid(sigma, x_max)

    def compute_O(dtype):
        pole = pzr.pole_of_u(u_grid, sigma)
        arch = pzr.arch_of_u(u_grid, sigma)
        bin_refine = 128 if stage == 100 else 64
        D = pzr.compute_D(u_grid, log_n, weight, sigma, du, dtype=dtype,
                           bin_refine=bin_refine)
        return pole + arch - D.astype(np.float64)

    O64 = compute_O(np.float64)
    # The self-check growth ceiling scales with how many zeros survive the
    # Gaussian damping (roughly 1/sigma): a smaller sigma (stage 100) lets
    # many more zeros contribute undamped, raising the genuine O(1)-ish
    # oscillation envelope without it being exponential blow-up. This scaling
    # is fixed from sigma alone, never from the observed O(u) values.
    growth_ceiling = 50.0 * (0.03 / sigma)
    bounded = pzr.self_check_bounded(u_grid, O64, max_growth=growth_ceiling)

    O128 = compute_O(np.longdouble)

    # --- ESPRIT candidate extraction (on the float64 signal) ---
    esprit_raw = pzr.esprit_frequencies(O64, du, order=order, band=band)
    esprit_raw = pzr.cluster_and_select(esprit_raw, n_target=len(esprit_raw), band=band)
    genuine, genuine_amp = pzr.select_genuine_candidates(
        u_grid, O64, esprit_raw, sigma, amp_threshold=0.3
    )
    n_genuine_found = len(genuine)
    # NEVER pad with synthetic/evenly-spaced guesses: a candidate is only
    # ever reported if ESPRIT + amplitude filtering actually found it in the
    # data. If n_genuine_found < n_target, the CSV honestly contains only
    # n_genuine_found rows (the largest exact prefix actually obtained).
    candidates = genuine[:n_target]
    assert len(candidates) <= n_genuine_found, (
        "internal invariant violated: output rows exceed genuine candidates found"
    )

    max_nfev = 60 if stage == 5 else 6
    gammas_ref, coef, resid, opt_result = pzr.refine_frequencies_vp(
        u_grid, O64, candidates, sigma, max_nfev=max_nfev
    )
    gammas_ref = np.sort(np.abs(gammas_ref))

    # --- stability run on longdouble D(u) precision ---
    gammas_ref_128, coef_128, resid_128, _ = pzr.refine_frequencies_vp(
        u_grid, O128.astype(np.float64), gammas_ref, sigma, max_nfev=6
    )
    gammas_ref_128 = np.sort(np.abs(gammas_ref_128))

    n_common = min(len(gammas_ref), len(gammas_ref_128))
    stability = np.abs(gammas_ref[:n_common] - gammas_ref_128[:n_common])

    internal_residual = float(np.sqrt(np.mean(resid ** 2)))

    elapsed = time.time() - t_start

    out_dir = os.path.join(HERE)
    csv_name = f"recovered_zeros_unvalidated{out_prefix}.csv"
    csv_path = os.path.join(out_dir, csv_name)
    with open(csv_path, "w") as f:
        f.write("recovered_rank,recovered_gamma,internal_residual,stability_across_precisions\n")
        for i, g in enumerate(gammas_ref):
            stab = stability[i] if i < n_common else float("nan")
            f.write(f"{i+1},{g:.10f},{internal_residual:.10f},{stab:.10f}\n")

    sha256 = hashlib.sha256(open(csv_path, "rb").read()).hexdigest()

    seal = {
        "stage": stage,
        "csv_file": csv_name,
        "sha256": sha256,
        "params": {
            "sigma": sigma,
            "u_lo": 1.0,
            "u_hi_full": u_hi_full,
            "u_hi_eff": u_hi_eff,
            "du": du,
            "n_target": n_target,
            "esprit_order": order,
            "band": band,
            "x_max": x_max,
            "bin_refine": 128 if stage == 100 else 64,
            "max_nfev": max_nfev,
            "corruption_log": corruption_log,
            "drop_prime_powers": drop_prime_powers,
        },
        "diagnostics": {
            "O_bounded_self_check": bounded,
            "O_min": float(O64.min()),
            "O_max": float(O64.max()),
            "internal_residual": internal_residual,
            "n_genuine_esprit_candidates_found": int(n_genuine_found),
            "n_von_mangoldt_entries": int(len(n_arr)),
            "elapsed_seconds": elapsed,
        },
    }
    seal_name = f"recovery_seal{out_prefix}.json"
    with open(os.path.join(out_dir, seal_name), "w") as f:
        json.dump(seal, f, indent=2)

    return seal, gammas_ref, csv_path


def run_ladder_rung(target, deflate_from=None, deflate_freqs=None,
                     x_max=15485863, max_nfev=8, stability_max_nfev=3,
                     out_prefix=None):
    """
    One rung of the corrective-round ladder. Parameters come ONLY from
    LADDER_PARAMS[target] (preregistered a priori, PREREGISTRATION.md
    section 11). No padding, ever: assert len(output) <= n_genuine_found.

    Optional banded deflation: if `deflate_freqs` (already-recovered lower
    frequencies, refined at THIS rung's own sigma) is given, their fitted
    contribution is subtracted from O(u) before ESPRIT runs on the residual,
    so a smaller-sigma / higher band extraction is not fighting already-known
    low-frequency structure. This uses no manifest.
    """
    params = LADDER_PARAMS[target]
    sigma, du, order, band = params["sigma"], params["du"], params["order"], params["band"]
    out_prefix = out_prefix if out_prefix is not None else f"_ladder_R{target}"

    t_start = time.time()
    primes = pzr.load_primes()
    n_arr, lam_arr = pzr.build_von_mangoldt(list(primes), x_max)
    log_n = np.log(n_arr)
    weight = lam_arr / np.sqrt(n_arr)

    u_grid, du_used, u_hi_full, u_hi_eff = build_u_grid(sigma, x_max, du=du)

    pole = pzr.pole_of_u(u_grid, sigma)
    arch = pzr.arch_of_u(u_grid, sigma)
    D = pzr.compute_D(u_grid, log_n, weight, sigma, du_used, dtype=np.float64,
                       bin_refine=64)
    O64 = pole + arch - D.astype(np.float64)

    deflated_note = None
    O_for_esprit = O64
    if deflate_freqs is not None and len(deflate_freqs) > 0:
        # re-fit the already-known low-band frequencies at THIS sigma's
        # damping, then subtract their contribution (manifest-free: uses
        # only the previously recovered gammas and this stage's own O(u)).
        coef_low, pred_low, _ = pzr.linear_amplitude_fit(u_grid, O64, deflate_freqs, sigma)
        O_for_esprit = O64 - pred_low
        deflated_note = {
            "n_deflated_freqs": int(len(deflate_freqs)),
            "deflated_freqs": [float(x) for x in deflate_freqs],
        }

    esprit_raw = pzr.esprit_frequencies(O_for_esprit, du_used, order=order, band=band)
    esprit_raw = pzr.cluster_and_select(esprit_raw, n_target=len(esprit_raw), band=band)
    genuine, genuine_amp = pzr.select_genuine_candidates(
        u_grid, O_for_esprit, esprit_raw, sigma, amp_threshold=0.3
    )
    n_genuine_found = len(genuine)
    candidates = genuine[:target]
    assert len(candidates) <= n_genuine_found, (
        "internal invariant violated: output rows exceed genuine candidates found"
    )

    if len(candidates) == 0:
        gammas_ref = np.array([])
        internal_residual = float(np.sqrt(np.mean(O_for_esprit ** 2)))
        stability = np.array([])
    else:
        gammas_ref, coef, resid, _ = pzr.refine_frequencies_vp(
            u_grid, O_for_esprit, candidates, sigma, max_nfev=max_nfev
        )
        gammas_ref = np.sort(np.abs(gammas_ref))
        internal_residual = float(np.sqrt(np.mean(resid ** 2)))

        D128 = pzr.compute_D(u_grid, log_n, weight, sigma, du_used,
                              dtype=np.longdouble, bin_refine=64)
        O128 = (pole + arch - D128.astype(np.float64))
        if deflate_freqs is not None and len(deflate_freqs) > 0:
            coef_low128, pred_low128, _ = pzr.linear_amplitude_fit(u_grid, O128, deflate_freqs, sigma)
            O128 = O128 - pred_low128
        gammas_ref_128, _, _, _ = pzr.refine_frequencies_vp(
            u_grid, O128, gammas_ref, sigma, max_nfev=stability_max_nfev
        )
        gammas_ref_128 = np.sort(np.abs(gammas_ref_128))
        n_common = min(len(gammas_ref), len(gammas_ref_128))
        stability = np.abs(gammas_ref[:n_common] - gammas_ref_128[:n_common])

    elapsed = time.time() - t_start

    csv_name = f"recovered_zeros_unvalidated{out_prefix}.csv"
    csv_path = os.path.join(HERE, csv_name)
    with open(csv_path, "w") as f:
        f.write("recovered_rank,recovered_gamma,internal_residual,stability_across_precisions\n")
        for i, g in enumerate(gammas_ref):
            stab = stability[i] if i < len(stability) else float("nan")
            f.write(f"{i+1},{g:.10f},{internal_residual:.10f},{stab:.10f}\n")

    sha256 = hashlib.sha256(open(csv_path, "rb").read()).hexdigest()
    seal = {
        "stage": f"ladder_R{target}",
        "target": target,
        "csv_file": csv_name,
        "sha256": sha256,
        "params": {
            "sigma": sigma, "u_lo": 1.0, "u_hi_full": u_hi_full,
            "u_hi_eff": u_hi_eff, "du": du_used, "n_target": target,
            "esprit_order": order, "band": band, "x_max": x_max,
            "bin_refine": 64, "max_nfev": max_nfev,
            "deflated": deflated_note,
        },
        "diagnostics": {
            "internal_residual": internal_residual,
            "n_genuine_esprit_candidates_found": int(n_genuine_found),
            "n_von_mangoldt_entries": int(len(n_arr)),
            "elapsed_seconds": elapsed,
        },
    }
    seal_name = f"recovery_seal{out_prefix}.json"
    with open(os.path.join(HERE, seal_name), "w") as f:
        json.dump(seal, f, indent=2)

    return seal, gammas_ref, csv_path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", type=int, choices=[5, 100], required=True)
    ap.add_argument("--out-prefix", default="")
    args = ap.parse_args()

    seal, gammas, csv_path = run_stage(args.stage, out_prefix=args.out_prefix)
    print(json.dumps(seal, indent=2))
    print("recovered gammas:", gammas.tolist())


if __name__ == "__main__":
    main()
