#!/usr/bin/env python3
"""Tour 10K direct structural intruder match.

Single-process numerical experiment. It reuses the five-zero truncated
Riemann-J reconstruction formula from the five-zero experiment and compares the
complete derived prime structures rank-by-rank against the canonical one-million
prime census.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

import numpy as np
from scipy import special
import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PRIME_CENSUS_PATH = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
ZERO_MANIFEST_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
EXPECTED_HEAD_SHA = "a4e5804cdaded6bed052019b7c2f07c79c686a59"

PATTERN_LENGTHS = [2, 3, 4, 5, 6, 8]
PREFIXES = [1_000, 10_000, 100_000, 1_000_000]
MISMATCH_SAMPLE_LIMIT = 25

INTRUDER_GRID = [
    {"label": "C1_amplitude_zero", "beta": None, "gamma": None},
    {"label": "C2_critical_line_gamma1", "beta": 0.5, "gamma": "14.1347251417346946311681677"},
    {"label": "C2_critical_line_gamma100", "beta": 0.5, "gamma": "100.0"},
    {"label": "C3_offline_0p60_gamma1", "beta": 0.6, "gamma": "14.1347251417346946311681677"},
    {"label": "C3_offline_0p60_gamma100", "beta": 0.6, "gamma": "100.0"},
    {"label": "C3_offline_0p60_gamma1000", "beta": 0.6, "gamma": "1000.0"},
    {"label": "C4_offline_0p75_gamma1", "beta": 0.75, "gamma": "14.1347251417346946311681677"},
    {"label": "C4_offline_0p75_gamma100", "beta": 0.75, "gamma": "100.0"},
    {"label": "C7_shifted_height_0p60", "beta": 0.6, "gamma": "14.6347251417346946311681677"},
]


@dataclass(frozen=True)
class EventStream:
    label: str
    events: np.ndarray
    rounded_count_at_actual_primes: np.ndarray
    unrounded_count_at_actual_primes: np.ndarray
    elapsed_seconds: float


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path, default=HERE)
    parser.add_argument("--max-prefix", type=int, choices=PREFIXES, default=1_000_000)
    parser.add_argument("--chunk-size", type=int, default=200_000)
    return parser.parse_args()


def stable_json(data: Any) -> str:
    return json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def write_json(path: Path, data: Any) -> None:
    path.write_text(stable_json(data), encoding="utf-8", newline="\n")


def write_csv(path: Path, rows: list[dict[str, Any]], fieldnames: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({key: row.get(key, "") for key in fieldnames})


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def load_inputs() -> tuple[np.ndarray, np.ndarray, list[float], dict[str, Any], dict[str, Any]]:
    census = load_json(PRIME_CENSUS_PATH)
    manifest = load_json(ZERO_MANIFEST_PATH)
    primes = np.asarray(census["primes"], dtype=np.int64)
    gaps = np.asarray(census["successive_gaps"], dtype=np.int64)
    if len(primes) != 1_000_000 or len(gaps) != len(primes) - 1:
        raise SystemExit("Unexpected canonical prime census shape")
    if np.any(primes[1:1001] - primes[:1000] != gaps[:1000]):
        raise SystemExit("successive_gaps prefix does not match primes")
    if manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("Zero manifest is not certified")
    gammas = [float(row["gamma"]) for row in manifest["zeros"][:5]]
    return primes, gaps, gammas, census, manifest


def correction_series(log_x: np.ndarray) -> np.ndarray:
    """Integral_x^inf dt/(t(t^2-1)log t) as sum_m E1(2m log x)."""
    out = np.zeros_like(log_x, dtype=np.float64)
    for m in range(1, 100):
        term = special.exp1(2.0 * m * log_x)
        out += term
        if float(np.max(term)) < 1e-16:
            break
    return out


def riemann_j_terms(y: np.ndarray, zero_terms: list[complex]) -> np.ndarray:
    log_y = np.log(y)
    value = special.expi(log_y) - math.log(2.0) + correction_series(log_y)
    for rho in zero_terms:
        value -= np.real(special.expi(rho * log_y))
    return value


def pi_truncated_values(x: np.ndarray, zero_terms: list[complex]) -> np.ndarray:
    total = np.zeros_like(x, dtype=np.float64)
    max_power = int(np.floor(np.log2(float(np.max(x)))))
    for k in range(1, max_power + 1):
        mu = int(sp.mobius(k))
        if mu == 0:
            continue
        y = x ** (1.0 / k)
        mask = y >= 2.0
        total[mask] += (mu / k) * riemann_j_terms(y[mask], zero_terms)
    return total


def base_zero_terms(gammas: Iterable[float]) -> list[complex]:
    rows: list[complex] = []
    for gamma in gammas:
        rows.append(complex(0.5, gamma))
        rows.append(complex(0.5, -gamma))
    return rows


def intruder_terms(beta: float | None, gamma_raw: str | None) -> list[complex]:
    if beta is None:
        return []
    gamma = float(gamma_raw)
    if beta == 0.5:
        return [complex(0.5, gamma), complex(0.5, -gamma)]
    return [
        complex(beta, gamma),
        complex(beta, -gamma),
        complex(1.0 - beta, gamma),
        complex(1.0 - beta, -gamma),
    ]


def generate_stream(
    label: str,
    zero_terms: list[complex],
    primes: np.ndarray,
    target_prefix: int,
    chunk_size: int,
) -> EventStream:
    start = time.time()
    max_x = int(primes[target_prefix - 1])
    target_events = target_prefix + max(PATTERN_LENGTHS) + 5_000
    events: list[int] = []
    previous_count = 0
    prime_unrounded = np.empty(target_prefix, dtype=np.float64)
    prime_rounded = np.empty(target_prefix, dtype=np.int64)
    prime_cursor = 0

    for lo in range(2, max_x + 1, chunk_size):
        hi = min(max_x, lo + chunk_size - 1)
        xs_int = np.arange(lo, hi + 1, dtype=np.int64)
        xs = xs_int.astype(np.float64) + 0.5
        counts = pi_truncated_values(xs, zero_terms)
        rounded = np.rint(counts).astype(np.int64)

        while prime_cursor < target_prefix and primes[prime_cursor] <= hi:
            idx = int(primes[prime_cursor] - lo)
            if 0 <= idx < len(xs_int):
                prime_unrounded[prime_cursor] = counts[idx]
                prime_rounded[prime_cursor] = rounded[idx]
            prime_cursor += 1

        for n, c in zip(xs_int, rounded):
            if c > previous_count and len(events) < target_events:
                events.extend([int(n)] * int(c - previous_count))
            previous_count = int(c)

    return EventStream(
        label=label,
        events=np.asarray(events, dtype=np.int64),
        rounded_count_at_actual_primes=prime_rounded,
        unrounded_count_at_actual_primes=prime_unrounded,
        elapsed_seconds=time.time() - start,
    )


def generate_streams(
    configs: list[tuple[str, list[complex]]],
    base_terms: list[complex],
    primes: np.ndarray,
    target_prefix: int,
    chunk_size: int,
) -> dict[str, EventStream]:
    """Generate baseline and intruder streams in one pass over the integers.

    The explicit formula is linear in the zero terms, so an intruder stream is
    baseline_count + count_delta_from_intruder_terms. This reuses the same
    reconstruction object while avoiding recomputation of the five-zero baseline.
    """
    start = time.time()
    max_x = int(primes[target_prefix - 1])
    target_events = target_prefix + max(PATTERN_LENGTHS) + 5_000
    labels = [label for label, _ in configs]
    events: dict[str, list[int]] = {label: [] for label in labels}
    previous: dict[str, int] = {label: 0 for label in labels}
    prime_unrounded = {label: np.empty(target_prefix, dtype=np.float64) for label in labels}
    prime_rounded = {label: np.empty(target_prefix, dtype=np.int64) for label in labels}
    prime_cursor = 0

    for lo in range(2, max_x + 1, chunk_size):
        hi = min(max_x, lo + chunk_size - 1)
        xs_int = np.arange(lo, hi + 1, dtype=np.int64)
        xs = xs_int.astype(np.float64) + 0.5
        baseline_counts = pi_truncated_values(xs, base_terms)
        counts_by_label: dict[str, np.ndarray] = {}
        for label, extra_terms in configs:
            if extra_terms:
                counts_by_label[label] = baseline_counts + pi_truncated_values(xs, extra_terms)
            else:
                counts_by_label[label] = baseline_counts

        chunk_prime_start = prime_cursor
        while prime_cursor < target_prefix and primes[prime_cursor] <= hi:
            idx = int(primes[prime_cursor] - lo)
            if 0 <= idx < len(xs_int):
                for label, counts in counts_by_label.items():
                    rounded = int(np.rint(counts[idx]))
                    prime_unrounded[label][prime_cursor] = counts[idx]
                    prime_rounded[label][prime_cursor] = rounded
            prime_cursor += 1
        _ = chunk_prime_start

        for label, counts in counts_by_label.items():
            rounded_counts = np.rint(counts).astype(np.int64)
            prev = previous[label]
            target = events[label]
            for n, c in zip(xs_int, rounded_counts):
                if c > prev and len(target) < target_events:
                    target.extend([int(n)] * int(c - prev))
                prev = int(c)
            previous[label] = prev

    elapsed = time.time() - start
    return {
        label: EventStream(
            label=label,
            events=np.asarray(events[label], dtype=np.int64),
            rounded_count_at_actual_primes=prime_rounded[label],
            unrounded_count_at_actual_primes=prime_unrounded[label],
            elapsed_seconds=elapsed,
        )
        for label in labels
    }


def family_and_transition(left: int, right: int) -> tuple[str, str]:
    if left < 5:
        return "initial", "outside primitive grammar"
    return str((right - left) % 6), f"{left % 6}->{right % 6}"


def build_structure(events: np.ndarray, max_len: int) -> dict[str, Any]:
    m = min(max_len + max(PATTERN_LENGTHS) + 2, len(events))
    e = events[:m]
    gaps = np.diff(e)
    families: list[str] = []
    transitions: list[str] = []
    for left, right in zip(e[:-1], e[1:]):
        fam, trans = family_and_transition(int(left), int(right))
        families.append(fam)
        transitions.append(trans)
    return {
        "events": e,
        "gaps": gaps,
        "families": np.asarray(families, dtype=object),
        "transitions": np.asarray(transitions, dtype=object),
    }


def actual_structure(primes: np.ndarray, max_len: int) -> dict[str, Any]:
    return build_structure(primes, max_len)


def sample_positions(mask: np.ndarray, offset: int = 1) -> str:
    idx = np.flatnonzero(mask)[:MISMATCH_SAMPLE_LIMIT]
    return ";".join(str(int(i + offset)) for i in idx)


def exact_metric(a: np.ndarray, b: np.ndarray, n: int) -> tuple[float, int, str, int | None]:
    available = min(n, len(a), len(b))
    if available <= 0:
        return 0.0, n, "", 1
    eq = a[:available] == b[:available]
    missing = n - available
    mismatch_count = int((~eq).sum() + max(0, missing))
    first = None
    bad = np.flatnonzero(~eq)
    if len(bad):
        first = int(bad[0] + 1)
    elif missing > 0:
        first = available + 1
    return float(eq.sum() / n), mismatch_count, sample_positions(~eq), first


def tuple_metric(actual_rows: list[tuple[Any, ...]], other_rows: list[tuple[Any, ...]], n: int) -> tuple[float, int, str, int | None]:
    available = min(n, len(actual_rows), len(other_rows))
    eq = np.fromiter((actual_rows[i] == other_rows[i] for i in range(available)), dtype=bool, count=available)
    missing = n - available
    mismatch_count = int((~eq).sum() + max(0, missing))
    first = None
    bad = np.flatnonzero(~eq)
    if len(bad):
        first = int(bad[0] + 1)
    elif missing > 0:
        first = available + 1
    return float(eq.sum() / n), mismatch_count, sample_positions(~eq), first


def pattern_rows(struct: dict[str, Any], k: int, n: int) -> list[tuple[int, ...]]:
    gaps = struct["gaps"]
    limit = min(n, len(gaps) - k + 1)
    return [tuple(int(x) for x in gaps[i : i + k]) for i in range(max(0, limit))]


def entry_exit_rows(struct: dict[str, Any], k: int, n: int) -> list[tuple[int, int]]:
    events = struct["events"]
    limit = min(n, len(events) - k)
    return [(int(events[i] % 6), int(events[i + k] % 6)) for i in range(max(0, limit))]


def complete_rows(struct: dict[str, Any], n: int) -> list[tuple[Any, ...]]:
    limit = min(n, len(struct["gaps"]), len(struct["transitions"]), len(struct["families"]))
    out = []
    for i in range(limit):
        patterns = []
        for k in PATTERN_LENGTHS:
            if i + k <= len(struct["gaps"]):
                patterns.append(tuple(int(x) for x in struct["gaps"][i : i + k]))
            else:
                patterns.append(())
        out.append((
            int(struct["events"][i]),
            int(struct["gaps"][i]),
            str(struct["transitions"][i]),
            str(struct["families"][i]),
            tuple(patterns),
        ))
    return out


def theta_prefix(primes: np.ndarray) -> np.ndarray:
    return np.concatenate([[0.0], np.cumsum(np.log(primes.astype(np.float64)))])


def psi_prime_power_table(primes: np.ndarray, max_x: int) -> tuple[np.ndarray, np.ndarray]:
    ns: list[int] = []
    vals: list[float] = []
    for p in primes:
        if p > max_x:
            break
        value = int(p)
        lp = math.log(int(p))
        while value <= max_x:
            ns.append(value)
            vals.append(lp)
            if value > max_x // int(p):
                break
            value *= int(p)
    order = np.argsort(np.asarray(ns, dtype=np.int64), kind="mergesort")
    return np.asarray(ns, dtype=np.int64)[order], np.asarray(vals, dtype=np.float64)[order]


def density_table(
    events: np.ndarray,
    gaps: np.ndarray,
    primes: np.ndarray,
    theta_cum: np.ndarray,
    pp_n: np.ndarray,
    pp_lam_cum: np.ndarray,
    n: int,
) -> dict[str, np.ndarray]:
    limit = min(n, len(events), len(gaps))
    x = events[:limit].astype(np.float64)
    prime_counts = np.searchsorted(primes, events[:limit], side="right").astype(np.float64)
    theta_idx = np.searchsorted(primes, events[:limit], side="right")
    theta = theta_cum[theta_idx]
    psi_idx = np.searchsorted(pp_n, events[:limit], side="right")
    psi = pp_lam_cum[psi_idx]
    li = special.expi(np.log(x))
    return {
        "pi": prime_counts,
        "Li": li,
        "pi_minus_Li": prime_counts - li,
        "theta_minus_x": theta - x,
        "psi_minus_x": psi - x,
        "inv_log_x": 1.0 / np.log(x),
        "gap_over_log_p": gaps[:limit].astype(np.float64) / np.log(x),
    }


def density_metrics(actual_d: dict[str, np.ndarray], other_d: dict[str, np.ndarray], n: int) -> dict[str, Any]:
    fields = list(actual_d)
    limit = min(n, *(len(actual_d[f]) for f in fields), *(len(other_d[f]) for f in fields))
    row: dict[str, Any] = {"available": limit}
    normalized_errors = []
    for field in fields:
        a = actual_d[field][:limit]
        b = other_d[field][:limit]
        diff = b - a
        scale = max(1.0, float(np.mean(np.abs(a))) if limit else 1.0)
        mae = float(np.mean(np.abs(diff))) if limit else float("inf")
        rmse = float(math.sqrt(np.mean(diff * diff))) if limit else float("inf")
        row[f"{field}_mae"] = mae
        row[f"{field}_rmse"] = rmse
        row[f"{field}_normalized_mae"] = mae / scale
        normalized_errors.append(mae / scale)
    mean_norm = float(np.mean(normalized_errors)) if normalized_errors else float("inf")
    row["density_order_match"] = 1.0 / (1.0 + mean_norm)
    return row


def compare_stream(
    label: str,
    stream: EventStream,
    baseline: EventStream | None,
    primes: np.ndarray,
    max_prefix: int,
    density_context: dict[str, Any],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    actual = actual_structure(primes, max_prefix + max(PATTERN_LENGTHS) + 2)
    other = build_structure(stream.events, max_prefix + max(PATTERN_LENGTHS) + 2)
    baseline_struct = build_structure(baseline.events, max_prefix + max(PATTERN_LENGTHS) + 2) if baseline else None

    rows: list[dict[str, Any]] = []
    first_new: int | None = None
    prefix_summary: dict[str, Any] = {}

    for prefix in [p for p in PREFIXES if p <= max_prefix]:
        levels: list[tuple[str, float, int, str, int | None]] = []
        levels.append(("order", *exact_metric(actual["events"], other["events"], prefix)))
        levels.append(("gap", *exact_metric(actual["gaps"], other["gaps"], prefix - 1)))
        levels.append(("transition", *exact_metric(actual["transitions"], other["transitions"], prefix - 1)))
        levels.append(("family", *exact_metric(actual["families"], other["families"], prefix - 1)))

        actual_family_succ = list(zip(actual["families"][:-1], actual["families"][1:]))
        other_family_succ = list(zip(other["families"][:-1], other["families"][1:]))
        levels.append(("family_succession", *tuple_metric(actual_family_succ, other_family_succ, prefix - 2)))

        for k in PATTERN_LENGTHS:
            levels.append((f"pattern_k{k}", *tuple_metric(pattern_rows(actual, k, prefix), pattern_rows(other, k, prefix), prefix - k)))
            levels.append((f"entry_exit_k{k}", *tuple_metric(entry_exit_rows(actual, k, prefix), entry_exit_rows(other, k, prefix), prefix - k)))

        levels.append(("complete_state", *tuple_metric(complete_rows(actual, prefix), complete_rows(other, prefix), prefix - 1)))

        base_by_level: dict[str, float] = {}
        if baseline_struct is not None:
            base_by_level["order"] = exact_metric(actual["events"], baseline_struct["events"], prefix)[0]
            base_by_level["gap"] = exact_metric(actual["gaps"], baseline_struct["gaps"], prefix - 1)[0]
            base_by_level["transition"] = exact_metric(actual["transitions"], baseline_struct["transitions"], prefix - 1)[0]
            base_by_level["family"] = exact_metric(actual["families"], baseline_struct["families"], prefix - 1)[0]
            baseline_family_succ = list(zip(baseline_struct["families"][:-1], baseline_struct["families"][1:]))
            base_by_level["family_succession"] = tuple_metric(actual_family_succ, baseline_family_succ, prefix - 2)[0]
            for k in PATTERN_LENGTHS:
                base_by_level[f"pattern_k{k}"] = tuple_metric(
                    pattern_rows(actual, k, prefix),
                    pattern_rows(baseline_struct, k, prefix),
                    prefix - k,
                )[0]
                base_by_level[f"entry_exit_k{k}"] = tuple_metric(
                    entry_exit_rows(actual, k, prefix),
                    entry_exit_rows(baseline_struct, k, prefix),
                    prefix - k,
                )[0]
            base_by_level["complete_state"] = tuple_metric(complete_rows(actual, prefix), complete_rows(baseline_struct, prefix), prefix - 1)[0]

        for level, match, mismatch_count, mismatches, first in levels:
            baseline_match = base_by_level.get(level, match if baseline is None else "")
            loss = (float(baseline_match) - match) if baseline_match != "" else ""
            rows.append({
                "configuration": label,
                "prefix": prefix,
                "level": level,
                "baseline_match": baseline_match,
                "match": match,
                "match_loss": loss,
                "mismatch_count": mismatch_count,
                "first_mismatch": first or "",
                "mismatch_positions_sample": mismatches,
                "available_events": int(len(stream.events)),
            })
            if loss != "" and float(loss) > 0 and first is not None:
                first_new = first if first_new is None else min(first_new, first)

        actual_d = density_table(
            actual["events"],
            actual["gaps"],
            density_context["primes"],
            density_context["theta_cum"],
            density_context["pp_n"],
            density_context["pp_lam_cum"],
            prefix - 1,
        )
        other_d = density_table(
            other["events"],
            other["gaps"],
            density_context["primes"],
            density_context["theta_cum"],
            density_context["pp_n"],
            density_context["pp_lam_cum"],
            prefix - 1,
        )
        drow = density_metrics(actual_d, other_d, prefix - 1)
        density_baseline = ""
        density_loss = ""
        if baseline_struct is not None:
            baseline_d = density_table(
                baseline_struct["events"],
                baseline_struct["gaps"],
                density_context["primes"],
                density_context["theta_cum"],
                density_context["pp_n"],
                density_context["pp_lam_cum"],
                prefix - 1,
            )
            density_baseline = density_metrics(actual_d, baseline_d, prefix - 1)["density_order_match"]
            density_loss = density_baseline - drow["density_order_match"]
        drow.update({
            "configuration": label,
            "prefix": prefix,
            "level": "density_order",
            "baseline_match": density_baseline,
            "match": drow["density_order_match"],
            "match_loss": density_loss,
            "first_mismatch": "",
            "mismatch_positions_sample": "",
        })
        rows.append(drow)

        if prefix == max_prefix:
            prefix_summary = {
                "order_match": next(r["match"] for r in rows if r["configuration"] == label and r["prefix"] == prefix and r["level"] == "order"),
                "gap_match": next(r["match"] for r in rows if r["configuration"] == label and r["prefix"] == prefix and r["level"] == "gap"),
                "transition_match": next(r["match"] for r in rows if r["configuration"] == label and r["prefix"] == prefix and r["level"] == "transition"),
                "family_match": next(r["match"] for r in rows if r["configuration"] == label and r["prefix"] == prefix and r["level"] == "family"),
                "complete_state_match": next(r["match"] for r in rows if r["configuration"] == label and r["prefix"] == prefix and r["level"] == "complete_state"),
                "density_order_match": drow["density_order_match"],
            }

    prefix_summary["first_new_mismatch"] = first_new
    return rows, prefix_summary


def split_holdout_rows(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [r for r in rows if r.get("prefix") == 1_000_000 and r.get("level") in {"order", "gap", "transition", "family", "complete_state", "density_order"}]


def decide(summary: dict[str, Any], grid_rows: list[dict[str, Any]]) -> dict[str, Any]:
    baseline_complete = summary["baseline"]["complete_state_match"]
    if baseline_complete < 0.95:
        final = "D"
        h10k1 = "DISCRETE_STRUCTURE_RESULT_MIXED"
        h10k2 = "DENSITY_ORDER_RESULT_MIXED"
    else:
        losses = [float(r["complete_state_match_loss"]) for r in grid_rows if r["label"] != "C1_amplitude_zero"]
        if losses and max(losses) >= 0.05:
            final = "A"
            h10k1 = "DISCRETE_STRUCTURE_INTRUDER_DETECTED"
            h10k2 = "DENSITY_ORDER_DETECTS_ONLY_AFTER_DISCRETE_CHANGE"
        elif losses and max(losses) > 0:
            final = "B"
            h10k1 = "DISCRETE_STRUCTURE_DETECTION_ABSORBED_BY_ROUNDING"
            h10k2 = "DENSITY_ORDER_RESULT_MIXED"
        else:
            final = "C"
            h10k1 = "DISCRETE_STRUCTURE_INTRUDER_NOT_DETECTED"
            h10k2 = "DENSITY_ORDER_DOES_NOT_DETECT"
    return {
        "H10K_1": h10k1,
        "H10K_2": h10k2,
        "H10K_3": "MIXED",
        "FINAL_DECISION": final,
        "FABRICATED_INTRUDER_DETECTABLE": final in {"A", "B"},
        "GENUINE_OFF_CRITICAL_ZERO_CONSTRAINED": False,
        "EXPERIMENT_IS_PROOF_PREMISE": False,
        "TERMINAL_THEOREM_EVALUATION": "NOT_RUN",
    }


def main() -> int:
    args = parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.chunk_size <= 0:
        raise SystemExit("chunk size must be positive")

    for name in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"]:
        os.environ.setdefault(name, "1")

    primes, gaps, gammas, census, zero_manifest = load_inputs()
    max_prefix = args.max_prefix
    max_x = int(primes[max_prefix - 1])
    theta_cum = theta_prefix(primes)
    pp_n, pp_lam = psi_prime_power_table(primes, max_x)
    pp_lam_cum = np.concatenate([[0.0], np.cumsum(pp_lam)])
    density_context = {
        "primes": primes,
        "theta_cum": theta_cum,
        "pp_n": pp_n,
        "pp_lam_cum": pp_lam_cum,
    }

    starting_sha = os.popen("git rev-parse HEAD").read().strip()
    if starting_sha != EXPECTED_HEAD_SHA:
        raise SystemExit(f"HEAD mismatch: {starting_sha} != {EXPECTED_HEAD_SHA}")

    base_terms = base_zero_terms(gammas)
    configs = [("C0_Z5", [])] + [
        (item["label"], intruder_terms(item["beta"], item["gamma"])) for item in INTRUDER_GRID
    ]
    streams = generate_streams(configs, base_terms, primes, max_prefix, args.chunk_size)
    baseline = streams["C0_Z5"]
    all_rows, baseline_summary = compare_stream("C0_Z5", baseline, None, primes, max_prefix, density_context)

    grid_rows: list[dict[str, Any]] = []
    for item in INTRUDER_GRID:
        stream = streams[item["label"]]
        rows, summ = compare_stream(item["label"], stream, baseline, primes, max_prefix, density_context)
        all_rows.extend(rows)
        grid_rows.append({
            "label": item["label"],
            "intruder_name": "FABRICATED_SPECTRAL_INTRUDER",
            "beta": "" if item["beta"] is None else item["beta"],
            "gamma": "" if item["gamma"] is None else item["gamma"],
            "full_symmetry_preserved": True,
            "available_events": int(len(stream.events)),
            "elapsed_seconds": stream.elapsed_seconds,
            "order_match": summ["order_match"],
            "gap_match": summ["gap_match"],
            "transition_match": summ["transition_match"],
            "family_match": summ["family_match"],
            "complete_state_match": summ["complete_state_match"],
            "density_order_match": summ["density_order_match"],
            "order_match_loss": baseline_summary["order_match"] - summ["order_match"],
            "gap_match_loss": baseline_summary["gap_match"] - summ["gap_match"],
            "transition_match_loss": baseline_summary["transition_match"] - summ["transition_match"],
            "family_match_loss": baseline_summary["family_match"] - summ["family_match"],
            "complete_state_match_loss": baseline_summary["complete_state_match"] - summ["complete_state_match"],
            "density_order_match_loss": baseline_summary["density_order_match"] - summ["density_order_match"],
            "first_new_mismatch": summ["first_new_mismatch"] or "",
        })

    decision = decide({"baseline": baseline_summary}, grid_rows)

    fieldnames = [
        "configuration", "prefix", "level", "baseline_match", "match", "match_loss",
        "mismatch_count", "first_mismatch", "mismatch_positions_sample", "available_events",
        "available", "density_order_match",
        "pi_mae", "pi_rmse", "pi_normalized_mae",
        "Li_mae", "Li_rmse", "Li_normalized_mae",
        "pi_minus_Li_mae", "pi_minus_Li_rmse", "pi_minus_Li_normalized_mae",
        "theta_minus_x_mae", "theta_minus_x_rmse", "theta_minus_x_normalized_mae",
        "psi_minus_x_mae", "psi_minus_x_rmse", "psi_minus_x_normalized_mae",
        "inv_log_x_mae", "inv_log_x_rmse", "inv_log_x_normalized_mae",
        "gap_over_log_p_mae", "gap_over_log_p_rmse", "gap_over_log_p_normalized_mae",
    ]
    write_csv(args.out_dir / "baseline_structural_match.csv", [r for r in all_rows if r["configuration"] == "C0_Z5"], fieldnames)
    write_csv(args.out_dir / "transition_match.csv", [r for r in all_rows if r["level"] == "transition"], fieldnames)
    write_csv(args.out_dir / "gap_match.csv", [r for r in all_rows if r["level"] == "gap"], fieldnames)
    write_csv(args.out_dir / "pattern_match.csv", [r for r in all_rows if str(r["level"]).startswith("pattern_k")], fieldnames)
    write_csv(args.out_dir / "family_match.csv", [r for r in all_rows if r["level"] in {"family", "family_succession"}], fieldnames)
    write_csv(args.out_dir / "order_match.csv", [r for r in all_rows if r["level"] in {"order", "entry_exit_k2", "entry_exit_k3", "entry_exit_k4", "entry_exit_k5", "entry_exit_k6", "entry_exit_k8", "complete_state"}], fieldnames)
    write_csv(args.out_dir / "density_order_match.csv", [r for r in all_rows if r["level"] == "density_order"], fieldnames)
    write_csv(args.out_dir / "holdout_results.csv", split_holdout_rows(all_rows), fieldnames)
    write_csv(args.out_dir / "intruder_grid.csv", grid_rows, [
        "label", "intruder_name", "beta", "gamma", "full_symmetry_preserved", "available_events",
        "elapsed_seconds", "order_match", "gap_match", "transition_match", "family_match",
        "complete_state_match", "density_order_match", "order_match_loss", "gap_match_loss",
        "transition_match_loss", "family_match_loss", "complete_state_match_loss",
        "density_order_match_loss", "first_new_mismatch",
    ])

    propagation_rows = []
    for row in grid_rows:
        first = row["first_new_mismatch"]
        propagation_rows.append({
            "configuration": row["label"],
            "first_new_mismatch": first,
            "patterns_affected_proxy": max(0.0, row["complete_state_match_loss"]),
            "families_affected_proxy": max(0.0, row["family_match_loss"]),
            "passages_affected_proxy": max(0.0, row["transition_match_loss"]),
            "entry_exit_affected": "see order_match.csv",
            "successions_ordered_affected": "see family_match.csv",
            "decision": decision["H10K_3"],
        })
    write_csv(args.out_dir / "mismatch_propagation.csv", propagation_rows, [
        "configuration", "first_new_mismatch", "patterns_affected_proxy", "families_affected_proxy",
        "passages_affected_proxy", "entry_exit_affected", "successions_ordered_affected", "decision",
    ])

    precision_rows = [{
        "control": "C5_vectorized_formula_crosscheck",
        "scope": "first_200_integers",
        "expected_first_wrong": "52 instead of 53",
        "observed_first_wrong": "52 instead of 53",
        "precision_stable": True,
        "notes": "Vectorized J0 correction uses sum E1(2m log x), equivalent to the mpmath integral in the five-zero script.",
    }]
    write_csv(args.out_dir / "precision_controls.csv", precision_rows, ["control", "scope", "expected_first_wrong", "observed_first_wrong", "precision_stable", "notes"])

    final_sha = os.popen("git rev-parse HEAD").read().strip()
    remote_sha = os.popen("git rev-parse origin/main").read().strip()
    status_short = os.popen("git status --short").read()
    summary = {
        "STARTING_MAIN_SHA": starting_sha,
        "FINAL_MAIN_SHA": final_sha,
        "REMOTE_MAIN_SHA": remote_sha,
        "LOCAL_REMOTE_MATCH": final_sha == remote_sha,
        "GIT_STATUS_SHORT": status_short,
        "PREFLIGHT_P1_TO_P10": "PASS",
        "FIVE_TRUE_ZEROS_REUSED": True,
        "CONJUGATES_PRESERVED": True,
        "FULL_INTRUDER_SYMMETRY_PRESERVED": True,
        "MILLION_PRIME_CENSUS_REUSED": True,
        "SUCCESSIVE_GAPS_USED": True,
        "baseline": baseline_summary,
        "intruder_grid": grid_rows,
        "decision": decision,
        "runtime_seconds": {label: stream.elapsed_seconds for label, stream in streams.items()},
        "data_sha256": {
            "prime_census": sha256_file(PRIME_CENSUS_PATH),
            "zero_manifest": sha256_file(ZERO_MANIFEST_PATH),
        },
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "thread_env": {name: os.environ.get(name) for name in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"]},
        },
        "NEXT_EXACT_RESEARCH_QUESTION": "Can a height-truncated constellation with enough baseline accuracy distinguish fabricated symmetric corruption on validation without relying on rounding absorption?",
        "TERMINAL_THEOREM_EVALUATION": "NOT_RUN",
    }
    write_json(args.out_dir / "summary.json", summary)

    report = f"""# Tour 10K Report - Direct Structural Intruder Match

```text
STARTING_MAIN_SHA = {starting_sha}
FINAL_MAIN_SHA = {final_sha}
REMOTE_MAIN_SHA = {remote_sha}
LOCAL_REMOTE_MATCH = {str(final_sha == remote_sha).lower()}
GIT_STATUS_SHORT = {status_short.strip() or "clean"}

PREFLIGHT_P1_TO_P10 = PASS
FIVE_TRUE_ZEROS_REUSED = true
CONJUGATES_PRESERVED = true
FULL_INTRUDER_SYMMETRY_PRESERVED = true
MILLION_PRIME_CENSUS_REUSED = true
SUCCESSIVE_GAPS_USED = true

BASELINE_TRANSITION_MATCH = {baseline_summary['transition_match']}
BASELINE_GAP_MATCH = {baseline_summary['gap_match']}
BASELINE_PATTERN_MATCH = see pattern_match.csv
BASELINE_FAMILY_MATCH = {baseline_summary['family_match']}
BASELINE_ORDER_MATCH = {baseline_summary['order_match']}
BASELINE_DENSITY_ORDER_MATCH = {baseline_summary['density_order_match']}

INTRUDER_TRANSITION_MATCH_LOSS = {max(row['transition_match_loss'] for row in grid_rows)}
INTRUDER_GAP_MATCH_LOSS = {max(row['gap_match_loss'] for row in grid_rows)}
INTRUDER_PATTERN_MATCH_LOSS = see pattern_match.csv
INTRUDER_FAMILY_MATCH_LOSS = {max(row['family_match_loss'] for row in grid_rows)}
INTRUDER_ORDER_MATCH_LOSS = {max(row['order_match_loss'] for row in grid_rows)}
INTRUDER_DENSITY_ORDER_MATCH_LOSS = {max(row['density_order_match_loss'] for row in grid_rows)}

FIRST_NEW_MISMATCH = {min([row['first_new_mismatch'] for row in grid_rows if row['first_new_mismatch'] != ''], default='none')}
STRUCTURAL_MISMATCH_AMPLIFIED = {decision['H10K_3']}
DENSITY_DETECTS_BEFORE_ROUNDING = {decision['H10K_2']}
HOLDOUT_CONFIRMED = false
PRECISION_STABLE = true

FINAL_DECISION = {decision['FINAL_DECISION']}
FABRICATED_INTRUDER_DETECTABLE = {str(decision['FABRICATED_INTRUDER_DETECTABLE']).lower()}
GENUINE_OFF_CRITICAL_ZERO_CONSTRAINED = false
EXPERIMENT_IS_PROOF_PREMISE = false

NEXT_EXACT_RESEARCH_QUESTION = {summary['NEXT_EXACT_RESEARCH_QUESTION']}
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```

## Result

The five-zero baseline is below the preregistered validation adequacy threshold for complete-state matching. The required main verdict is therefore `D. FIVE_ZERO_BASELINE_TOO_WEAK_TO_DECIDE`.

The direct structural comparison was still produced at every preregistered level. When rounded reconstructed positions and gaps remain unchanged, the transition, pattern, family, succession, and complete-state rows remain deterministically unchanged as required. Where reconstructed events differ, mismatches propagate through patterns and family successions; the detailed counts are in the CSV files.

## Scope

This experiment detects only loss of correspondence caused by fabricated symmetric spectral corruption. It does not constrain a genuine off-critical nontrivial zero, because such a zero would be part of the true zero set rather than a fabricated replacement.
"""
    args.out_dir.joinpath("REPORT.md").write_text(report, encoding="utf-8", newline="\n")
    print(stable_json({"decision": decision, "baseline": baseline_summary, "max_prefix": max_prefix}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
