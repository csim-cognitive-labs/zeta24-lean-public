#!/usr/bin/env python3
"""Tour 10BE validator.

This is the ONLY file in Tour 10BE allowed to open the certified zero manifest.
It verifies SHA256 seals first, then validates heights and successive gaps by rank.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST_PATH = Path(
    "/opt/NeuroSymbolicModel/validation/riemann_zeta_alignment_p4/"
    "ZETA_ZERO_MANIFEST.json"
)


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def matching_decimals(error: float, max_digits: int = 12) -> int:
    if error == 0:
        return max_digits
    d = 0
    while d < max_digits and error < 0.5 * (10 ** (-(d + 1))):
        d += 1
    return d


def read_heights(path: Path) -> list[float]:
    with path.open(newline="", encoding="utf-8") as f:
        return [float(row["recovered_gamma"]) for row in csv.DictReader(f)]


def read_gaps(path: Path) -> list[float]:
    with path.open(newline="", encoding="utf-8") as f:
        return [float(row["recovered_gap"]) for row in csv.DictReader(f)]


def rms(xs: list[float]) -> float | None:
    if not xs:
        return None
    return math.sqrt(sum(x * x for x in xs) / len(xs))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--results-dir", type=Path, default=HERE / "results")
    ap.add_argument("--manifest", type=Path, default=MANIFEST_PATH)
    args = ap.parse_args()

    seals = sorted(args.results_dir.glob("seal_X*.json"), key=lambda p: int(p.stem.split("X")[-1]))
    if not seals:
        raise SystemExit("no seal_X*.json files found")

    # Only after all seals and hashes are checked do we open the manifest.
    checked: list[tuple[dict, Path, Path]] = []
    for seal_path in seals:
        seal = json.loads(seal_path.read_text(encoding="utf-8"))
        heights_path = args.results_dir / seal["files"]["heights"]
        gaps_path = args.results_dir / seal["files"]["gaps"]
        if sha256_of(heights_path) != seal["files"]["heights_sha256"]:
            raise SystemExit(f"height seal mismatch: {heights_path}")
        if sha256_of(gaps_path) != seal["files"]["gaps_sha256"]:
            raise SystemExit(f"gap seal mismatch: {gaps_path}")
        checked.append((seal, heights_path, gaps_path))

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    zeros = sorted(manifest["zeros"], key=lambda z: z["zero_index"])
    true_heights = [float(z["gamma"]) for z in zeros[:5]]
    true_gaps = [true_heights[i + 1] - true_heights[i] for i in range(4)]

    all_results = []
    for seal, heights_path, gaps_path in checked:
        rec_h = read_heights(heights_path)
        rec_g = read_gaps(gaps_path)
        h_n = min(len(rec_h), 5)
        g_n = min(len(rec_g), 4)
        h_err = [abs(rec_h[i] - true_heights[i]) for i in range(h_n)]
        g_err = [abs(rec_g[i] - true_gaps[i]) for i in range(g_n)]

        row = {
            "x_max": seal["x_max"],
            "prime_count_used": seal["prime_count_used"],
            "n_heights": h_n,
            "n_gaps": g_n,
            "heights": [
                {
                    "rank": i + 1,
                    "recovered": rec_h[i],
                    "certified": true_heights[i],
                    "abs_error": h_err[i],
                    "matching_decimals": matching_decimals(h_err[i]),
                }
                for i in range(h_n)
            ],
            "gaps": [
                {
                    "rank": i + 1,
                    "recovered": rec_g[i],
                    "certified": true_gaps[i],
                    "abs_error": g_err[i],
                    "matching_decimals": matching_decimals(g_err[i]),
                }
                for i in range(g_n)
            ],
            "height_max_abs_error": max(h_err) if h_err else None,
            "height_median_abs_error": sorted(h_err)[len(h_err)//2] if h_err else None,
            "height_rms_error": rms(h_err),
            "gap_max_abs_error": max(g_err) if g_err else None,
            "gap_median_abs_error": sorted(g_err)[len(g_err)//2] if g_err else None,
            "gap_rms_error": rms(g_err),
            "five_heights_recovered": h_n == 5,
            "four_gaps_recovered": g_n == 4,
            "height_all_within_1e-3": h_n == 5 and max(h_err) < 1e-3,
            "gap_all_within_1e-3": g_n == 4 and max(g_err) < 1e-3,
            "exact_real_recovery_proved": False,
        }
        all_results.append(row)

    out = {
        "status": "validated_after_seal",
        "validation_by_rank_only": True,
        "exact_real_recovery_proved": False,
        "rungs": all_results,
    }
    (args.results_dir / "VALIDATED_RESULTS.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )

    with (args.results_dir / "VALIDATED_SUMMARY.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([
            "x_max", "prime_count_used", "n_heights", "n_gaps",
            "height_max_abs_error", "height_median_abs_error", "height_rms_error",
            "gap_max_abs_error", "gap_median_abs_error", "gap_rms_error",
            "five_heights_recovered", "four_gaps_recovered",
            "height_all_within_1e-3", "gap_all_within_1e-3",
        ])
        for r in all_results:
            writer.writerow([
                r["x_max"], r["prime_count_used"], r["n_heights"], r["n_gaps"],
                r["height_max_abs_error"], r["height_median_abs_error"], r["height_rms_error"],
                r["gap_max_abs_error"], r["gap_median_abs_error"], r["gap_rms_error"],
                r["five_heights_recovered"], r["four_gaps_recovered"],
                r["height_all_within_1e-3"], r["gap_all_within_1e-3"],
            ])

    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
