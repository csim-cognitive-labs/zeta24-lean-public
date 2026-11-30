#!/usr/bin/env python3
"""Tour 10BE — prime interval -> five zero ordinates -> four zero gaps.

RECOVERY PURITY RULE:
- prime census + prime powers only;
- no zero manifest;
- no zeta / zetazero evaluator;
- no certified gamma literal;
- no a-posteriori rank permutation.

Validation is performed by validate_results.py only after SHA256 sealing.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
TOUR10T = REPO / "research" / "tour10t_prime_to_zero_recovery_20260806"
PZR_PATH = TOUR10T / "prime_zero_recovery.py"

XMAX_RUNGS = [1_000, 10_000, 100_000, 1_000_000, 5_000_000, 15_485_863]
SIGMA = 0.075
DU = 0.0142
ORDER = 40
BAND = (0.0, 40.0)
TARGET = 5
U_LO = 1.0
MARGIN_SIGMAS = 10.0


def load_pzr():
    spec = importlib.util.spec_from_file_location("tour10t_pzr", PZR_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {PZR_PATH}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_u_grid(x_max: int) -> np.ndarray:
    u_hi_eff = math.log(x_max) - MARGIN_SIGMAS * SIGMA
    if u_hi_eff <= U_LO:
        raise ValueError(f"x_max={x_max} leaves no usable u-window")
    return np.arange(U_LO, u_hi_eff, DU)


def run_rung(pzr, primes, x_max: int, output_dir: Path) -> dict[str, object]:
    n_arr, lam_arr = pzr.build_von_mangoldt(list(primes), x_max)
    log_n = np.log(n_arr)
    weight = lam_arr / np.sqrt(n_arr)
    u = build_u_grid(x_max)

    pole = pzr.pole_of_u(u, SIGMA)
    arch = pzr.arch_of_u(u, SIGMA)
    d64 = pzr.compute_D(u, log_n, weight, SIGMA, DU, dtype=np.float64, bin_refine=64)
    signal = pole + arch - d64.astype(np.float64)

    raw = pzr.esprit_frequencies(signal, DU, order=ORDER, band=BAND)
    raw = pzr.cluster_and_select(raw, n_target=len(raw), band=BAND)
    genuine, amps = pzr.select_genuine_candidates(
        u, signal, raw, SIGMA, amp_threshold=0.3
    )
    candidates = genuine[:TARGET]
    if len(candidates):
        gammas, coef, resid, result = pzr.refine_frequencies_vp(
            u, signal, candidates, SIGMA, max_nfev=60
        )
        gammas = np.sort(np.abs(gammas))
        residual_rms = float(np.sqrt(np.mean(resid ** 2)))
    else:
        gammas = np.array([], dtype=float)
        residual_rms = float(np.sqrt(np.mean(signal ** 2)))

    gaps = np.diff(gammas) if len(gammas) >= 2 else np.array([], dtype=float)

    height_csv = output_dir / f"unvalidated_heights_X{x_max}.csv"
    with height_csv.open("w", encoding="utf-8", newline="\n") as f:
        f.write("recovered_rank,recovered_gamma\n")
        for i, gamma in enumerate(gammas, 1):
            f.write(f"{i},{gamma:.12f}\n")

    gap_csv = output_dir / f"unvalidated_gaps_X{x_max}.csv"
    with gap_csv.open("w", encoding="utf-8", newline="\n") as f:
        f.write("gap_rank,left_recovered_rank,right_recovered_rank,recovered_gap\n")
        for i, gap in enumerate(gaps, 1):
            f.write(f"{i},{i},{i+1},{gap:.12f}\n")

    seal = {
        "status": "sealed_unvalidated_prime_only",
        "x_max": x_max,
        "prime_count_used": int(np.searchsorted(np.asarray(primes), x_max, side="right")),
        "n_von_mangoldt_entries": int(len(n_arr)),
        "params": {
            "sigma": SIGMA,
            "du": DU,
            "order": ORDER,
            "band": list(BAND),
            "target": TARGET,
            "u_lo": U_LO,
            "u_hi_eff": float(u[-1]) if len(u) else None,
        },
        "diagnostics": {
            "n_raw_candidates": int(len(raw)),
            "n_genuine_candidates": int(len(genuine)),
            "n_reported_heights": int(len(gammas)),
            "n_reported_gaps": int(len(gaps)),
            "internal_residual_rms": residual_rms,
        },
        "files": {
            "heights": height_csv.name,
            "heights_sha256": sha256_of(height_csv),
            "gaps": gap_csv.name,
            "gaps_sha256": sha256_of(gap_csv),
        },
    }
    seal_path = output_dir / f"seal_X{x_max}.json"
    seal_path.write_text(json.dumps(seal, indent=2) + "\n", encoding="utf-8")
    return seal


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--census", default=None)
    ap.add_argument("--output-dir", type=Path, default=HERE / "results")
    ap.add_argument("--xmax", type=int, nargs="*", default=XMAX_RUNGS)
    args = ap.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)

    pzr = load_pzr()
    primes = pzr.load_primes(args.census or pzr.DEFAULT_CENSUS_PATH)

    run_summary = {
        "status": "sealed_unvalidated_prime_only",
        "recovery_reads_zero_manifest": False,
        "target_heights": TARGET,
        "rungs": [],
    }
    for x_max in args.xmax:
        if x_max > primes[-1]:
            raise ValueError(f"x_max={x_max} exceeds census last prime {primes[-1]}")
        seal = run_rung(pzr, primes, x_max, args.output_dir)
        run_summary["rungs"].append(seal)

    (args.output_dir / "unvalidated_run_summary.json").write_text(
        json.dumps(run_summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(run_summary, indent=2))


if __name__ == "__main__":
    main()
