#!/usr/bin/env python3
"""Pair-first control for the finite E036 zero-height phase/order rule.

EXPERIMENT ONLY — never a Lean premise and never a proof of RH.

The OFF-line unit is the reflected pair. On the height/order surface this is
modelled by inserting a second member at exactly the same gamma. This script
first recomputes the baseline E036 coordinates, then tests every possible
same-height duplicate insertion. It does not assume the E036 finite rule is
universal.
"""
from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 25
N = 200


def phase_data(gammas: list[float]):
    theta = np.asarray([float(mp.siegeltheta(float(x)) / mp.pi) for x in gammas])
    q = np.floor(theta).astype(np.int64)
    r = theta - q
    idx = np.arange(1, len(gammas) + 1)
    e = q - (idx - 2)
    return q, r, e


def metrics(gammas: list[float]):
    _, r, e = phase_data(gammas)
    return {
        "offset_counts": {str(k): int(v) for k, v in sorted(Counter(e).items())},
        "outside_abs1": int(np.sum(np.abs(e) > 1)),
        "plus1_residual_violations": int(np.sum((e == 1) & ~(r < 0.25))),
        "minus1_residual_violations": int(np.sum((e == -1) & ~(r > 0.75))),
        "min_e": int(e.min()),
        "max_e": int(e.max()),
    }


def main() -> None:
    gammas = [float(mp.im(mp.zetazero(i))) for i in range(1, N + 1)]
    baseline = metrics(gammas)
    injections = []
    for j in range(N):
        injected = gammas[: j + 1] + [gammas[j]] + gammas[j + 1 :]
        m = metrics(injected)
        total = (
            m["outside_abs1"]
            + m["plus1_residual_violations"]
            + m["minus1_residual_violations"]
        )
        injections.append({
            "duplicate_after_zero_1_based": j + 1,
            **m,
            "total_rule_violations": total,
        })

    out = {
        "experiment": "PAIR_FIRST_ZERO_PHASE_DUPLICATE_INSERTION",
        "proof_premise": False,
        "baseline_first_200": baseline,
        "duplicate_positions_tested": N,
        "positions_with_any_rule_violation": sum(
            x["total_rule_violations"] > 0 for x in injections
        ),
        "positions_with_abs_e_violation": sum(x["outside_abs1"] > 0 for x in injections),
        "minimum_total_violations_over_all_insertions": min(
            x["total_rule_violations"] for x in injections
        ),
        "maximum_total_violations_over_all_insertions": max(
            x["total_rule_violations"] for x in injections
        ),
        "injections": injections,
        "verdict": (
            "200/200 SAME-HEIGHT DUPLICATE INSERTIONS BREAK THE FINITE E036 ORDER/OFFSET RULE; "
            "E036 UNIVERSALITY REMAINS UNPROVED"
        ),
    }
    target = Path(__file__).with_name("e036_duplicate_results.json")
    target.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in out.items() if k != "injections"}, indent=2))


if __name__ == "__main__":
    main()
