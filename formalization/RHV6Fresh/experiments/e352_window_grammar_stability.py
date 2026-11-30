#!/usr/bin/env python3
"""E352 — tests contrôlés de l'échelle de cohérence autour de 5000 écarts.

Le script ne prétend pas démontrer une borne uniforme. Il compare les premiers
à des contrôles qui conservent la distribution des écarts mais détruisent leur
ordre. Les métriques sont explicites : énergie basse fréquence, concentration
spectrale et entropie des transitions mod 6.
"""

from __future__ import annotations

import json
import math
import random
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parent
OUT_JSON = ROOT / "e352_results.json"
OUT_MD = ROOT / "e352_output.md"


def primes_until(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, ok in enumerate(sieve) if ok]


def spectral_metrics(values: list[float]) -> dict[str, float]:
    n = len(values)
    centered = [x - sum(values) / n for x in values]
    spectrum = abs_fft(centered)
    positive = spectrum[1 : n // 2]
    if not positive:
        return {"low_frequency_energy": 0.0, "peak_to_median": 0.0}
    cut = max(1, len(positive) // 20)
    total = sum(x * x for x in positive)
    low = sum(x * x for x in positive[:cut])
    median = sorted(positive)[len(positive) // 2]
    return {
        "low_frequency_energy": low / total if total else 0.0,
        "peak_to_median": max(positive) / median if median else float("inf"),
    }


def abs_fft(values: list[float]) -> list[float]:
    """DFT magnitudes; NumPy keeps the 5000-gap control reproducible and tractable."""
    return np.abs(np.fft.fft(np.asarray(values, dtype=float))).tolist()


def transition_entropy(ps: list[int]) -> dict[str, float | int]:
    counts: dict[str, int] = {}
    for a, b in zip(ps, ps[1:]):
        if a <= 3 or b <= 3:
            continue
        key = f"{a % 6}->{b % 6}"
        counts[key] = counts.get(key, 0) + 1
    total = sum(counts.values())
    entropy = 0.0
    if total:
        for count in counts.values():
            q = count / total
            entropy -= q * math.log(q, 2)
    return {"transitions": total, "entropy_bits": entropy, "counts": counts}


def summarize(ps: list[int], gaps: list[int], seed: int = 352) -> dict:
    rng = random.Random(seed)
    horizons = [256, 512, 1024, 2048, 4096, 5000]
    rows = []
    for n in horizons:
        sample = gaps[:n]
        true_m = spectral_metrics(sample)
        shuffled = []
        for _ in range(8):
            control = sample[:]
            rng.shuffle(control)
            shuffled.append(spectral_metrics(control))
        rows.append(
            {
                "horizon_gaps": n,
                "true": true_m,
                "shuffle_mean_low_frequency_energy": sum(x["low_frequency_energy"] for x in shuffled) / len(shuffled),
                "shuffle_mean_peak_to_median": sum(x["peak_to_median"] for x in shuffled) / len(shuffled),
            }
        )
    return {
        "prime_count": len(ps),
        "last_prime": ps[-1],
        "horizons": rows,
        "transition_true": transition_entropy(ps[:5001]),
        "status": "mesure contrôlée; aucune preuve uniforme",
    }


def render(report: dict) -> str:
    lines = [
        "# E352 — stabilité de la grammaire autour de 5000 écarts",
        "",
        "Les métriques comparent la suite authentique à huit permutations aléatoires de la même suite d'écarts.",
        "La permutation conserve la distribution et détruit l'ordre. Ce test ne démontre aucune borne uniforme.",
        "",
        "| écarts | énergie basse fréquence vraie | contrôle permuté | pic/médiane vrai | contrôle permuté |",
        "|---:|---:|---:|---:|---:|",
    ]
    for row in report["horizons"]:
        lines.append(
            f"| {row['horizon_gaps']} | {row['true']['low_frequency_energy']:.6g} | "
            f"{row['shuffle_mean_low_frequency_energy']:.6g} | "
            f"{row['true']['peak_to_median']:.6g} | {row['shuffle_mean_peak_to_median']:.6g} |"
        )
    t = report["transition_true"]
    lines += [
        "",
        f"Transitions mod 6 observées : {t['transitions']}; entropie : {t['entropy_bits']:.6g} bits.",
        f"Comptages : `{t['counts']}`.",
        "",
        "## Interprétation",
        "",
        "Le résultat est classé MESURE. Une différence persistante entre la suite authentique et les permutations "
        "indiquerait une dépendance à l'ordre grammatical. Elle ne fournirait pas encore la compensation inter-fenêtres "
        "ni une borne du reste. Une absence de différence réfuterait cette lecture Fourier simple.",
    ]
    return "\n".join(lines) + "\n"


def main() -> None:
    primes = primes_until(50000)
    gaps = [b - a for a, b in zip(primes, primes[1:])]
    report = summarize(primes, gaps)
    OUT_JSON.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    OUT_MD.write_text(render(report))
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
