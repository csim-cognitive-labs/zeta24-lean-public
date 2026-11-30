#!/usr/bin/env python3
"""Tour 10BC — continue the five-zero truncated reconstruction past first mismatch.

This is an experimental fidelity audit only. It does not prove RH.

It deliberately fixes two weaknesses of the historical summary:
1. it exports the FULL event trajectory instead of stopping the reported metric at the
   first mismatch;
2. it adds the zero-free J0 baseline, so gains cannot be attributed to a zero pair when
   they were already present in the background term.

The numerical object remains the historical truncated Riemann-J reconstruction plus
Möbius inversion. One supplied positive ordinate always represents its conjugate pair
through 2*Re(Ei(rho log x)).
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from collections import Counter
from pathlib import Path

import mpmath as mp
import pandas as pd
import sympy as sp

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BASE_PATH = REPO / "research" / "five_zero_local_to_global_order_experiment_20260801" / "run_five_zero_order_experiment.py"

HIGH_PRECISION_GAMMAS = [
    "14.134725141734693790457251983562470270784257115699",
    "21.022039638771554992628479593896902777334340524903",
    "25.010857580145688763213790992562821818659549672558",
    "30.424876125859513210311897530584091320181560023715",
    "32.935061587739189690662368964074903488812715603517",
]


def load_base():
    spec = importlib.util.spec_from_file_location("five_zero_base", BASE_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {BASE_PATH}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def config_sets(gammas):
    configs = [("zero_free_J0", [])]
    configs += [(f"isolated_pair_{i+1}", [g]) for i, g in enumerate(gammas)]
    configs += [(f"cumulative_{k}_pairs", gammas[:k]) for k in range(1, len(gammas) + 1)]
    return configs


def event_rows(base, event_max: int, name: str, gammas):
    df = base.event_rows(event_max, gammas).copy()
    df.insert(0, "configuration", name)
    df["event_position_error"] = df.apply(
        lambda r: None if pd.isna(r.predicted_event) or pd.isna(r.actual_prime)
        else int(r.predicted_event) - int(r.actual_prime), axis=1
    )
    return df


def count_rows(base, event_max: int, name: str, gammas):
    rows = []
    for n in range(2, event_max + 1):
        raw = float(base.pi_truncated(mp.mpf(n) + mp.mpf("0.5"), gammas))
        rounded = round(raw)
        actual = int(sp.primepi(n))
        rows.append({
            "configuration": name,
            "x": n,
            "raw_count_estimate": raw,
            "rounded_count_estimate": rounded,
            "actual_prime_count": actual,
            "rounded_count_error": rounded - actual,
            "raw_count_error": raw - actual,
        })
    return pd.DataFrame(rows)


def summarize(events: pd.DataFrame, counts: pd.DataFrame) -> dict[str, object]:
    exact_flags = events["exact"].astype(bool).tolist()
    prefix = 0
    for flag in exact_flags:
        if not flag:
            break
        prefix += 1
    errors = Counter(int(v) for v in counts["rounded_count_error"].tolist())
    return {
        "initial_exact_event_prefix": prefix,
        "actual_prime_events_in_range": int(events["actual_prime"].notna().sum()),
        "predicted_events_in_range": int(events["predicted_event"].notna().sum()),
        "exact_event_rank_matches_total": int(events["exact"].astype(bool).sum()),
        "exact_event_rank_matches_after_first_error": int(sum(exact_flags[prefix + 1 :])),
        "integer_count_points": int(len(counts)),
        "rounded_count_exact_points": int(errors.get(0, 0)),
        "rounded_count_within_abs_1": int(sum(v for k, v in errors.items() if abs(k) <= 1)),
        "max_abs_rounded_count_error": int(max(abs(k) for k in errors)),
        "rounded_count_error_distribution": {str(k): int(v) for k, v in sorted(errors.items())},
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--event-max", type=int, default=200)
    ap.add_argument("--dps", type=int, default=40)
    ap.add_argument("--output-dir", type=Path, default=HERE / "results")
    args = ap.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    mp.mp.dps = args.dps

    base = load_base()
    mp.mp.dps = args.dps
    gammas = [mp.mpf(x) for x in HIGH_PRECISION_GAMMAS]

    event_frames = []
    count_frames = []
    summary = {
        "status": "experimental_non_probative",
        "event_max": args.event_max,
        "dps": args.dps,
        "single_complex_zero_tested": False,
        "isolated_object": "conjugate_pair_plus_zero_free_J0_background",
        "configurations": {},
    }
    for name, gs in config_sets(gammas):
        events = event_rows(base, args.event_max, name, gs)
        counts = count_rows(base, args.event_max, name, gs)
        event_frames.append(events)
        count_frames.append(counts)
        summary["configurations"][name] = summarize(events, counts)

    pd.concat(event_frames, ignore_index=True).to_csv(
        args.output_dir / "full_event_trajectories.csv", index=False
    )
    pd.concat(count_frames, ignore_index=True).to_csv(
        args.output_dir / "full_count_trajectories.csv", index=False
    )
    (args.output_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
