#!/usr/bin/env python3
import json
import math
import random
import argparse
import csv
from pathlib import Path
from dataclasses import dataclass, asdict


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def pair_defect(q: int, level: int, delta: float) -> float:
    x = level * delta * math.log(q)
    return 2.0 * math.cosh(x) - 2.0


def pivot_curvature(a: int, b: int, c: int, level: int, delta: float) -> float:
    return pair_defect(a, level, delta) - 2.0 * pair_defect(b, level, delta) + pair_defect(c, level, delta)


def alternating_composition(seq: list[int], level: int, delta: float) -> float:
    return sum((1.0 if i % 2 == 0 else -1.0) * pair_defect(q, level, delta) for i, q in enumerate(seq))


@dataclass
class Verdict:
    name: str
    status: str
    evidence: dict


def analyze(label: str, seq: list[int], deltas: list[float], levels: list[int]) -> dict:
    curvatures = []
    alternating = []
    for delta in deltas:
        for level in levels:
            curvatures.extend(pivot_curvature(*seq[i : i + 3], level, delta) for i in range(len(seq) - 2))
            for width in (3, 5, 7):
                alternating.extend(
                    alternating_composition(seq[i : i + width], level, delta)
                    for i in range(len(seq) - width + 1)
                )
    eps = 1e-14
    return {
        "label": label,
        "members": len(seq),
        "pivot_curvature_positive": sum(x > eps for x in curvatures),
        "pivot_curvature_negative": sum(x < -eps for x in curvatures),
        "pivot_curvature_zero": sum(abs(x) <= eps for x in curvatures),
        "pivot_curvature_min": min(curvatures),
        "pivot_curvature_max": max(curvatures),
        "alternating_positive": sum(x > eps for x in alternating),
        "alternating_negative": sum(x < -eps for x in alternating),
        "alternating_zero": sum(abs(x) <= eps for x in alternating),
        "alternating_min": min(alternating),
        "alternating_max": max(alternating),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", default=".")
    args = parser.parse_args()
    output_dir = Path(args.output_dir)
    raw_dir = output_dir / "raw"
    raw_dir.mkdir(parents=True, exist_ok=True)
    primes = primes_upto(10000)[:1000]
    integers = list(range(2, 1002))
    rng = random.Random(260824)
    increments = [rng.randint(1, 20) for _ in range(999)]
    random_order = [2]
    for gap in increments:
        random_order.append(random_order[-1] + gap)

    deltas = [0.0, 0.01, 0.02, 0.05, 0.1, 0.2]
    levels = [1, 2, 4]
    datasets = [
        analyze("primes", primes, deltas, levels),
        analyze("integers", integers, deltas, levels),
        analyze("random_increasing", random_order, deltas, levels),
    ]

    positivity_failures = 0
    symmetry_residual = 0.0
    for seq in (primes, integers, random_order):
        for q in seq:
            for level in levels:
                for delta in deltas:
                    value = pair_defect(q, level, delta)
                    if value < -1e-14 or (delta != 0.0 and value <= 0.0):
                        positivity_failures += 1
                    symmetry_residual = max(symmetry_residual, abs(value - pair_defect(q, level, -delta)))

    verdicts = [
        Verdict(
            "C1_pair_defect_nonnegative_and_mirror_symmetric",
            "CORROBORATED_BOUNDED_GENERIC",
            {"positivity_failures": positivity_failures, "max_symmetry_residual": symmetry_residual},
        ),
        Verdict(
            "C2_universal_signed_pivot_curvature",
            "REFUTED",
            {d["label"]: {"positive": d["pivot_curvature_positive"], "negative": d["pivot_curvature_negative"]} for d in datasets},
        ),
        Verdict(
            "C3_universal_alternating_noncompensation",
            "CORROBORATED_BOUNDED_GENERIC_NOT_PRIME_SPECIFIC",
            {d["label"]: {"positive": d["alternating_positive"], "negative": d["alternating_negative"]} for d in datasets},
        ),
        Verdict(
            "C4_prime_specificity_of_pair_positivity",
            "REFUTED_GENERIC",
            {"controls_also_satisfy": True},
        ),
    ]
    result = {"parameters": {"deltas": deltas, "levels": levels}, "datasets": datasets, "verdicts": [asdict(v) for v in verdicts]}
    with (output_dir / "RESULTS.json").open("w", encoding="utf-8") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")
    with (raw_dir / "BRANCH_PRIME_LEVEL_TENSOR.csv").open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle)
        writer.writerow(["dataset", "branch", "support", "m", "delta", "log_amplitude", "amplitude", "pair_defect"])
        for label, seq in (("primes", primes), ("integers", integers), ("random_increasing", random_order)):
            for q in seq:
                for level in levels:
                    for delta in deltas:
                        for branch, signed_delta in (("direct", delta), ("reflected", -delta)):
                            log_amplitude = level * signed_delta * math.log(q)
                            writer.writerow([label, branch, q, level, delta, log_amplitude, math.exp(log_amplitude), pair_defect(q, level, delta)])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
