#!/usr/bin/env python3
"""Tour 10BD — contribution marginale ordonnée des paires zéro.

Expérience numérique non probante. Elle prolonge Tour 10BC sans utiliser le
premier mismatch comme critère d'arrêt.

Objet : reconstruction Riemann-J tronquée + inversion de Möbius, avec fond J0
et ajout cumulatif des cinq premières paires conjuguées dans l'ordre canonique
de hauteur. On mesure explicitement le passage K-1 -> K et on compare l'ordre
canonique aux 120 permutations des cinq paires.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from itertools import permutations
from pathlib import Path

import mpmath as mp
import numpy as np
import pandas as pd
from scipy import special
from sympy import mobius

HERE = Path(__file__).resolve().parent

GAMMAS_STR = [
    "14.134725141734693790457251983562470270784257115699",
    "21.022039638771554992628479593896902777334340524903",
    "25.010857580145688763213790992562821818659549672558",
    "30.424876125859513210311897530584091320181560023715",
    "32.935061587739189690662368964074903488812715603517",
]
GAMMAS = np.array([float(x) for x in GAMMAS_STR], dtype=float)
DEFAULT_RUNGS = [200, 1000, 5000, 10000, 20000, 50000]


def prime_sieve(n: int) -> tuple[np.ndarray, list[int]]:
    is_prime = np.ones(n + 1, dtype=bool)
    is_prime[:2] = False
    for p in range(2, int(math.isqrt(n)) + 1):
        if is_prime[p]:
            is_prime[p * p : n + 1 : p] = False
    counts = np.cumsum(is_prime.astype(int))
    primes = np.flatnonzero(is_prime).astype(int).tolist()
    return counts, primes


def j0_fast(x: float) -> float:
    """Zero-free Riemann-J background.

    Historical code used
      int_x^inf dt/(t(t^2-1)log t).
    For x>1, expand 1/(t(t^2-1)) = sum_{m>=1} t^(-2m-1), hence the
    correction is exactly sum_{m>=1} E1(2m log x). This equivalent series is
    much faster and is cross-checked at high precision below.
    """
    u = math.log(x)
    correction = 0.0
    m = 1
    while True:
        term = float(special.exp1(2.0 * m * u))
        correction += term
        if abs(term) < 1e-16:
            break
        m += 1
    return float(special.expi(u) - math.log(2.0) + correction)


def compute_components(event_max: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, list[int]]:
    xs = np.arange(2, event_max + 1, dtype=int)
    prime_counts, primes = prime_sieve(event_max)
    actual = prime_counts[xs]
    base = np.zeros(len(xs), dtype=float)
    pair = np.zeros((5, len(xs)), dtype=float)
    max_k = int(math.floor(math.log(event_max + 0.5, 2)))
    mus = {k: int(mobius(k)) for k in range(1, max_k + 1)}

    for ix, n in enumerate(xs):
        x = float(n) + 0.5
        cutoff = int(math.floor(math.log(x, 2)))
        b = 0.0
        ps = np.zeros(5, dtype=float)
        for k in range(1, cutoff + 1):
            mu = mus[k]
            if mu == 0:
                continue
            y = x ** (1.0 / k)
            coeff = mu / k
            b += coeff * j0_fast(y)
            z = (0.5 + 1j * GAMMAS) * math.log(y)
            ps += coeff * (-2.0 * np.real(special.expi(z)))
        base[ix] = b
        pair[:, ix] = ps
    return xs, actual, base, pair, primes


def rounded_for_subset(base: np.ndarray, pair: np.ndarray, subset: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
    raw = base.copy()
    if subset:
        raw += pair[list(subset), :].sum(axis=0)
    return raw, np.rint(raw).astype(int)


def predicted_events(xs: np.ndarray, rounded: np.ndarray) -> list[int]:
    out: list[int] = []
    previous = 0
    for n, count in zip(xs.tolist(), rounded.tolist()):
        if count > previous:
            out.extend([int(n)] * (int(count) - int(previous)))
        previous = int(count)
    return out


def event_exact_flags(predicted: list[int], primes: list[int]) -> list[bool]:
    length = max(len(predicted), len(primes))
    return [
        (predicted[i] if i < len(predicted) else None)
        == (primes[i] if i < len(primes) else None)
        for i in range(length)
    ]


def family_for_event_rank(primes: list[int], rank0: int) -> str:
    if rank0 <= 1 or primes[rank0 - 1] < 5:
        return "initial"
    return str((primes[rank0] - primes[rank0 - 1]) % 6)


def prefix_length(flags: list[bool]) -> int:
    out = 0
    for flag in flags:
        if not flag:
            break
        out += 1
    return out


def high_precision_pi(n: int, cumulative_k: int, dps: int = 60) -> mp.mpf:
    mp.mp.dps = dps
    gammas = [mp.mpf(x) for x in GAMMAS_STR[:cumulative_k]]
    x = mp.mpf(n) + mp.mpf("0.5")
    cutoff = int(mp.floor(mp.log(x, 2)))
    total = mp.mpf("0")
    for k in range(1, cutoff + 1):
        mu = int(mobius(k))
        if mu == 0:
            continue
        y = x ** (mp.mpf(1) / k)
        u = mp.log(y)
        corr = mp.mpf("0")
        for m in range(1, 10000):
            term = mp.e1(2 * m * u)
            corr += term
            if abs(term) < mp.mpf("1e-55"):
                break
        j = mp.ei(u) - mp.log(2) + corr
        for gamma in gammas:
            rho = mp.mpf("0.5") + 1j * gamma
            j -= 2 * mp.re(mp.ei(rho * u))
        total += mp.mpf(mu) / k * j
    return total


def analyze_rung(rung: int) -> tuple[list[dict], list[dict], dict, list[dict]]:
    xs, actual, base, pair, primes = compute_components(rung)
    rows: list[dict] = []
    family_rows: list[dict] = []
    prev_err = None
    prev_rounded = None
    prev_flags = None

    cumulative_exact_counts: list[int] = []
    closest_checks: list[dict] = []

    for k in range(0, 6):
        raw, rounded = rounded_for_subset(base, pair, tuple(range(k)))
        err = rounded - actual
        pred = predicted_events(xs, rounded)
        flags = event_exact_flags(pred, primes)
        exact_count = int(np.sum(err == 0))
        if k > 0:
            cumulative_exact_counts.append(exact_count)

        frac = raw - np.floor(raw)
        margins = np.abs(frac - 0.5)
        idx = int(np.argmin(margins))
        closest_checks.append({
            "rung": rung,
            "cumulative_k": k,
            "x": int(xs[idx]),
            "double_value": float(raw[idx]),
            "rounding_margin": float(margins[idx]),
        })

        row = {
            "rung": rung,
            "cumulative_k": k,
            "points": len(xs),
            "exact_count_points": exact_count,
            "exact_count_fraction": exact_count / len(xs),
            "mean_abs_count_error": float(np.mean(np.abs(err))),
            "max_abs_count_error": int(np.max(np.abs(err))),
            "event_initial_exact_prefix": prefix_length(flags),
            "event_exact_rank_matches": int(sum(flags)),
            "predicted_event_count": len(pred),
            "count_error_distribution": json.dumps({
                str(int(a)): int(b) for a, b in sorted(Counter(err.tolist()).items())
            }, sort_keys=True),
        }

        if prev_err is not None and prev_rounded is not None and prev_flags is not None:
            repairs = (prev_err != 0) & (err == 0)
            damages = (prev_err == 0) & (err != 0)
            changed = rounded != prev_rounded
            improve_abs = np.abs(err) < np.abs(prev_err)
            worsen_abs = np.abs(err) > np.abs(prev_err)
            row.update({
                "repairs_to_exact": int(np.sum(repairs)),
                "damages_from_exact": int(np.sum(damages)),
                "net_exact_gain": int(np.sum(repairs) - np.sum(damages)),
                "abs_error_improvements": int(np.sum(improve_abs)),
                "abs_error_worsenings": int(np.sum(worsen_abs)),
                "changed_count_points": int(np.sum(changed)),
                "corrective_fraction_when_changed": float(np.sum(improve_abs & changed) / max(1, np.sum(changed))),
            })

            length = max(len(prev_flags), len(flags))
            before = prev_flags + [False] * (length - len(prev_flags))
            after = flags + [False] * (length - len(flags))
            gains = [i for i, (a, b) in enumerate(zip(before, after)) if (not a and b)]
            losses = [i for i, (a, b) in enumerate(zip(before, after)) if (a and not b)]
            row["event_exact_gains"] = len(gains)
            row["event_exact_losses"] = len(losses)
            row["event_exact_net"] = len(gains) - len(losses)
            fam = Counter(family_for_event_rank(primes, i) for i in gains if i < len(primes))
            for family in ["initial", "0", "2", "4"]:
                family_rows.append({
                    "rung": rung,
                    "added_pair": k,
                    "family": family,
                    "gained_exact_event_ranks": int(fam.get(family, 0)),
                })

        rows.append(row)
        prev_err = err
        prev_rounded = rounded
        prev_flags = flags

    permutation_rows: list[dict] = []
    for perm in permutations(range(5)):
        cumulative: list[int] = []
        values: list[int] = []
        for p in perm:
            cumulative.append(p)
            _, rounded = rounded_for_subset(base, pair, tuple(cumulative))
            values.append(int(np.sum(rounded == actual)))
        score = int(sum(values))
        permutation_rows.append({
            "rung": rung,
            "order_1_based": "-".join(str(x + 1) for x in perm),
            "exact_counts_by_k": "-".join(str(x) for x in values),
            "score_sum_exact_counts": score,
            "strictly_improves_each_addition": all(b > a for a, b in zip(values, values[1:])),
        })

    permutation_rows.sort(key=lambda r: (r["score_sum_exact_counts"], r["exact_counts_by_k"]), reverse=True)
    canonical_key = "1-2-3-4-5"
    canonical_rank = 1 + next(i for i, r in enumerate(permutation_rows) if r["order_1_based"] == canonical_key)
    order_summary = {
        "rung": rung,
        "canonical_exact_counts_by_k": cumulative_exact_counts,
        "canonical_score": sum(cumulative_exact_counts),
        "canonical_rank_among_120": canonical_rank,
        "canonical_strictly_improves_each_addition": all(b > a for a, b in zip(cumulative_exact_counts, cumulative_exact_counts[1:])),
        "strictly_improving_permutation_count": sum(bool(r["strictly_improves_each_addition"]) for r in permutation_rows),
        "best_order": permutation_rows[0]["order_1_based"],
        "best_score": permutation_rows[0]["score_sum_exact_counts"],
        "best_exact_counts_by_k": permutation_rows[0]["exact_counts_by_k"],
    }
    return rows, family_rows, order_summary, closest_checks + permutation_rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rungs", nargs="+", type=int, default=DEFAULT_RUNGS)
    ap.add_argument("--output-dir", type=Path, default=HERE)
    ap.add_argument("--high-precision-check-count", type=int, default=6)
    args = ap.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)

    marginal_rows: list[dict] = []
    family_rows: list[dict] = []
    order_summaries: list[dict] = []
    permutation_rows: list[dict] = []
    check_candidates: dict[tuple[int, int], dict] = {}

    for rung in args.rungs:
        rows, fam, order, mixed = analyze_rung(rung)
        marginal_rows.extend(rows)
        family_rows.extend(fam)
        order_summaries.append(order)
        for item in mixed:
            if "rounding_margin" in item:
                key = (item["x"], item["cumulative_k"])
                if key not in check_candidates or item["rounding_margin"] < check_candidates[key]["rounding_margin"]:
                    check_candidates[key] = item
            else:
                permutation_rows.append(item)

    checks = sorted(check_candidates.values(), key=lambda x: x["rounding_margin"])[: args.high_precision_check_count]
    for check in checks:
        hp = high_precision_pi(check["x"], check["cumulative_k"])
        check["high_precision_value"] = mp.nstr(hp, 30)
        check["double_minus_high_precision"] = float(mp.mpf(check["double_value"]) - hp)
        check["rounding_decision_matches"] = round(check["double_value"]) == round(float(hp))

    pd.DataFrame(marginal_rows).to_csv(args.output_dir / "MARGINAL_STEPS.csv", index=False)
    pd.DataFrame(family_rows).to_csv(args.output_dir / "EVENT_GAIN_FAMILIES.csv", index=False)
    pd.DataFrame(permutation_rows).to_csv(args.output_dir / "ORDER_PERMUTATION_CONTROL.csv", index=False)
    pd.DataFrame(order_summaries).to_csv(args.output_dir / "ORDER_SUMMARY.csv", index=False)
    pd.DataFrame(checks).to_csv(args.output_dir / "NUMERIC_STABILITY_CHECKS.csv", index=False)

    result = {
        "status": "experimental_non_probative",
        "rungs": args.rungs,
        "gammas": GAMMAS_STR,
        "object": "J0 plus cumulative conjugate-pair corrections, Mobius inversion, rounded prime-count trajectory",
        "marginal_definition": "compare cumulative K-1 with cumulative K in canonical height order",
        "permutation_control_count_per_rung": 120,
        "high_precision_checks": checks,
        "order_summaries": order_summaries,
    }
    (args.output_dir / "RESULTS.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
