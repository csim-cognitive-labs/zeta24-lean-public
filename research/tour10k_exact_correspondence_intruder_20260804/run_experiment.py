#!/usr/bin/env python3
"""Exact-correspondence intrusion experiment for the five-zero prefix."""
from __future__ import annotations

import csv
import hashlib
import json
import math
import os
import platform
import resource
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, TimeoutError, as_completed
from functools import lru_cache
from pathlib import Path
from typing import Any, Iterable

import mpmath as mp
import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PRIME_CENSUS_PATH = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
ZERO_MANIFEST_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

EXPECTED_SEMANTIC_HEAD = "036c60fcab41394583ee2063cc671ed8ba75d856"
SEARCH_X_MAX = 1024
MPMATH_DPS_INITIAL = 80
MPMATH_DPS_CONTROL = 160
TOTAL_WALL_CLOCK_LIMIT_SECONDS = 1800
EXPERIMENT_HARD_STOP_SECONDS = 1200
TARGET_EXPERIMENT_SECONDS = 900
RESERVE_SECONDS = 600
PATTERN_LENGTHS = [2, 3, 4, 5, 6, 8]
ZERO_GAMMAS = ["14.134725", "21.022040", "25.010858", "30.424876", "32.935062"]
INTRUDER_BETAS = ["0.50", "0.55", "0.60", "0.75", "0.90"]
INTRUDER_GAMMAS = ["14.134725", "21.022040", "32.935062", "100", "1000"]
NOT_EVALUABLE = "NOT_EVALUABLE_IN_EXACT_DOMAIN"
NOT_COMPUTED = "NOT_COMPUTED_WITH_EXISTING_OBJECTS"


def stable_json(data: Any) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def write_json(path: Path, data: Any) -> None:
    path.write_text(stable_json(data), encoding="utf-8", newline="\n")


def write_csv(path: Path, rows: list[dict[str, Any]], fields: list[str]) -> None:
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({field: row.get(field, "") for field in fields})


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def git_value(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def load_inputs() -> tuple[list[int], list[int], dict[str, Any]]:
    census = json.loads(PRIME_CENSUS_PATH.read_text(encoding="utf-8"))
    zero_manifest = json.loads(ZERO_MANIFEST_PATH.read_text(encoding="utf-8"))
    primes = [int(value) for value in census["primes"][:256]]
    gaps = [int(value) for value in census["successive_gaps"][:255]]
    if len(census["primes"]) != 1_000_000:
        raise SystemExit("unexpected prime census size")
    if len(census["successive_gaps"]) != len(census["primes"]) - 1:
        raise SystemExit("unexpected successive_gaps size")
    if any(primes[i + 1] - primes[i] != gaps[i] for i in range(64)):
        raise SystemExit("successive_gaps prefix is inconsistent")
    if zero_manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("zero manifest is not certified")
    return primes, gaps, zero_manifest


@lru_cache(maxsize=None)
def mobius_value(k: int) -> int:
    return int(sp.mobius(k))


@lru_cache(maxsize=None)
def base_j_cached(x_key: str, dps: int) -> mp.mpf:
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    try:
        x = mp.mpf(x_key)
        log_x = mp.log(x)
        correction = mp.mpf("0")
        for m in range(1, 256):
            term = mp.e1(2 * m * log_x)
            correction += term
            if abs(term) < mp.mpf(10) ** (-(dps - 20)):
                break
        return mp.ei(log_x) - mp.log(2) + correction
    finally:
        mp.mp.dps = old_dps


def zero_members(extra: Iterable[tuple[str, str]]) -> list[tuple[str, str]]:
    rows: list[tuple[str, str]] = []
    for gamma in ZERO_GAMMAS:
        rows.append(("0.5", gamma))
        rows.append(("0.5", "-" + gamma))
    rows.extend(extra)
    return rows


def intruder_members(beta: str | None, gamma: str | None) -> list[tuple[str, str]]:
    if beta is None or gamma is None:
        return []
    if beta == "0.50":
        return [("0.5", gamma), ("0.5", "-" + gamma)]
    reflected = mp.nstr(1 - mp.mpf(beta), 20)
    return [(beta, gamma), (beta, "-" + gamma), (reflected, gamma), (reflected, "-" + gamma)]


def riemann_j(x: mp.mpf, members: list[tuple[str, str]], dps: int) -> mp.mpf:
    value = base_j_cached(mp.nstr(x, dps), dps)
    log_x = mp.log(x)
    for beta, gamma in members:
        rho = mp.mpc(mp.mpf(beta), mp.mpf(gamma))
        value -= mp.re(mp.ei(rho * log_x))
    return value


def pi_reconstructed(x: mp.mpf, members: list[tuple[str, str]], dps: int) -> mp.mpf:
    if x < 2:
        return mp.mpf("0")
    total = mp.mpf("0")
    maximum_power = int(mp.floor(mp.log(x, 2)))
    for k in range(1, maximum_power + 1):
        mu = mobius_value(k)
        if mu:
            total += mp.mpf(mu) / k * riemann_j(x ** (mp.mpf(1) / k), members, dps)
    return total


def nearest_integer(value: mp.mpf) -> int:
    return int(mp.floor(value + mp.mpf("0.5")))


def reconstruct_events(
    extra: list[tuple[str, str]],
    dps: int,
    x_max: int,
    event_limit: int,
) -> dict[str, Any]:
    mp.mp.dps = dps
    members = zero_members(extra)
    events: list[int] = []
    previous = 0
    closest_rounding_distance = "1"
    control_delta = "0"
    for n in range(2, x_max + 1):
        value = pi_reconstructed(mp.mpf(n) + mp.mpf("0.5"), members, dps)
        rounded = nearest_integer(value)
        distance = abs(value - rounded)
        if distance < mp.mpf(closest_rounding_distance):
            closest_rounding_distance = mp.nstr(distance, 80)
        if rounded > previous:
            events.extend([n] * int(rounded - previous))
            if len(events) >= event_limit:
                break
        previous = rounded
        control_delta = mp.nstr(value - rounded, 80)
    return {
        "events": events[:event_limit],
        "closest_rounding_distance": closest_rounding_distance,
        "last_rounding_delta": control_delta,
    }


def first_difference(events: list[int], primes: list[int], limit: int) -> dict[str, Any]:
    for idx in range(1, limit + 1):
        proposed = events[idx - 1] if idx - 1 < len(events) else None
        expected = primes[idx - 1]
        if proposed != expected:
            return {
                "index": idx,
                "proposed": proposed,
                "expected": expected,
                "last_correct_index": idx - 1,
                "last_correct_prime": primes[idx - 2] if idx > 1 else None,
            }
    return {
        "index": None,
        "proposed": None,
        "expected": None,
        "last_correct_index": limit,
        "last_correct_prime": primes[limit - 1],
    }


def family_and_transition(left: int, right: int) -> tuple[str, str]:
    if left < 5:
        return "initial", "outside primitive grammar"
    return str((right - left) % 6), f"{left % 6} -> {right % 6}"


def derive_structures(primes: list[int]) -> dict[str, Any]:
    gaps = [right - left for left, right in zip(primes, primes[1:])]
    families: list[str] = []
    transitions: list[str] = []
    for left, right in zip(primes, primes[1:]):
        family, transition = family_and_transition(left, right)
        families.append(family)
        transitions.append(transition)
    patterns: dict[str, Any] = {}
    for length in PATTERN_LENGTHS:
        if length > len(gaps):
            patterns[str(length)] = NOT_EVALUABLE
        else:
            patterns[str(length)] = [
                {
                    "position_entree": i + 1,
                    "position_sortie": i + length + 1,
                    "pattern": gaps[i : i + length],
                    "famille": families[i : i + length],
                }
                for i in range(0, len(gaps) - length + 1)
            ]
    order = {
        "transitions": [{"index": i + 1, "value": value} for i, value in enumerate(transitions)],
        "patterns_by_length": {
            str(length): (
                NOT_EVALUABLE
                if patterns[str(length)] == NOT_EVALUABLE
                else [{"index": i + 1, "value": row["pattern"]} for i, row in enumerate(patterns[str(length)])]
            )
            for length in PATTERN_LENGTHS
        },
        "families": [{"index": i + 1, "value": value} for i, value in enumerate(families)],
    }
    return {
        "primes": primes,
        "gaps": gaps,
        "transitions": transitions,
        "patterns_by_length": patterns,
        "families": families,
        "order": order,
        "density_context": NOT_COMPUTED,
    }


def first_changed(left: list[Any], right: list[Any]) -> int | None:
    limit = min(len(left), len(right))
    for i in range(limit):
        if left[i] != right[i]:
            return i + 1
    if len(left) != len(right):
        return limit + 1
    return None


def first_changed_detail(left: list[Any], right: list[Any]) -> dict[str, Any] | None:
    limit = min(len(left), len(right))
    for i in range(limit):
        if left[i] != right[i]:
            return {"index": i + 1, "baseline": left[i], "intruder": right[i]}
    if len(left) != len(right):
        i = limit
        return {
            "index": i + 1,
            "baseline": left[i] if i < len(left) else None,
            "intruder": right[i] if i < len(right) else None,
        }
    return None


def affected_structures(baseline_primes: list[int], intruder_events: list[int], diff_index: int) -> dict[str, Any]:
    baseline = derive_structures(baseline_primes)
    observed = derive_structures(intruder_events[: len(baseline_primes)])
    gap_index = diff_index - 1 if diff_index > 1 else None
    transition_index = gap_index
    changed_patterns: dict[str, Any] = {}
    if gap_index is not None:
        zero_gap_index = gap_index - 1
        for length in PATTERN_LENGTHS:
            rows = []
            if length <= len(baseline["gaps"]):
                start_min = max(0, zero_gap_index - length + 1)
                start_max = min(zero_gap_index, len(baseline["gaps"]) - length)
                for start in range(start_min, start_max + 1):
                    rows.append({
                        "pattern_reel": baseline["gaps"][start : start + length],
                        "pattern_obtenu": observed["gaps"][start : start + length],
                        "famille_reelle": baseline["families"][start : start + length],
                        "famille_obtenue": observed["families"][start : start + length],
                        "position_entree": start + 1,
                        "position_sortie": start + length + 1,
                    })
            else:
                rows = NOT_EVALUABLE
            changed_patterns[str(length)] = rows
    family_break = first_changed_detail(baseline["families"], observed["families"])
    order_break_index = first_changed(
        [item["value"] for item in baseline["order"]["transitions"]],
        [item["value"] for item in observed["order"]["transitions"]],
    )
    order_break = None
    if order_break_index is not None:
        order_break = {
            "index": order_break_index,
            "baseline": baseline["transitions"][order_break_index - 1],
            "intruder": observed["transitions"][order_break_index - 1],
        }
    return {
        "FIRST_DIFFERENT_GAP_INDEX": gap_index,
        "BASELINE_GAP": baseline["gaps"][gap_index - 1] if gap_index else None,
        "INTRUDER_GAP": observed["gaps"][gap_index - 1] if gap_index and gap_index - 1 < len(observed["gaps"]) else None,
        "FIRST_DIFFERENT_TRANSITION_INDEX": transition_index,
        "BASELINE_TRANSITION": baseline["transitions"][transition_index - 1] if transition_index else None,
        "INTRUDER_TRANSITION": observed["transitions"][transition_index - 1] if transition_index and transition_index - 1 < len(observed["transitions"]) else None,
        "FIRST_DIFFERENT_PATTERN_BY_LENGTH": changed_patterns,
        "FIRST_DIFFERENT_FAMILY": family_break,
        "FIRST_ORDER_BREAK": order_break,
        "FIRST_DIFFERENT_DENSITY_CONTEXT": NOT_COMPUTED,
    }


def grid() -> list[dict[str, Any]]:
    rows = [{"CONTROL_ZERO_AMPLITUDE": True, "beta": None, "gamma": None, "member_count": 0}]
    for beta in INTRUDER_BETAS:
        for gamma in INTRUDER_GAMMAS:
            rows.append({
                "CONTROL_ZERO_AMPLITUDE": False,
                "beta": beta,
                "gamma": gamma,
                "member_count": 2 if beta == "0.50" else 4,
            })
    return rows


def worker(task: dict[str, Any]) -> dict[str, Any]:
    started = time.monotonic()
    extra = intruder_members(task["beta"], task["gamma"])
    stream = reconstruct_events(extra, task["dps"], SEARCH_X_MAX, task["baseline_first_index"])
    diff = first_difference(stream["events"], task["primes"], task["baseline_first_index"])
    return {
        "CONTROL_ZERO_AMPLITUDE": task["CONTROL_ZERO_AMPLITUDE"],
        "INTRUDER_BETA": task["beta"],
        "INTRUDER_GAMMA": task["gamma"],
        "INTRUDER_MEMBER_COUNT": task["member_count"],
        "FIRST_DIFFERENT_PRIME_INDEX": diff["index"],
        "PROPOSED_VALUE": diff["proposed"],
        "EXPECTED_PRIME": diff["expected"],
        "closest_rounding_distance": stream["closest_rounding_distance"],
        "last_rounding_delta": stream["last_rounding_delta"],
        "events": stream["events"],
        "runtime_seconds": time.monotonic() - started,
        "status": "COMPLETED",
    }


def execute_grid(primes: list[int], baseline_first_index: int, max_workers: int) -> tuple[list[dict[str, Any]], float]:
    started = time.monotonic()
    tasks = [
        {
            **item,
            "dps": MPMATH_DPS_INITIAL,
            "primes": primes[:baseline_first_index],
            "baseline_first_index": baseline_first_index,
        }
        for item in grid()
    ]
    rows: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=max_workers) as executor:
        future_to_task = {executor.submit(worker, task): task for task in tasks}
        try:
            for future in as_completed(future_to_task, timeout=EXPERIMENT_HARD_STOP_SECONDS):
                row = future.result()
                row["DETECTED_BEFORE_BASELINE_BREAK"] = (
                    (not row["CONTROL_ZERO_AMPLITUDE"])
                    and row["FIRST_DIFFERENT_PRIME_INDEX"] is not None
                    and row["FIRST_DIFFERENT_PRIME_INDEX"] < baseline_first_index
                )
                rows.append(row)
                label = "control" if row["CONTROL_ZERO_AMPLITUDE"] else f"beta={row['INTRUDER_BETA']} gamma={row['INTRUDER_GAMMA']}"
                print(f"completed {label}: first_difference={row['FIRST_DIFFERENT_PRIME_INDEX']}", flush=True)
        except TimeoutError:
            pass
        for future, task in future_to_task.items():
            if not future.done():
                future.cancel()
                rows.append({
                    "CONTROL_ZERO_AMPLITUDE": task["CONTROL_ZERO_AMPLITUDE"],
                    "INTRUDER_BETA": task["beta"],
                    "INTRUDER_GAMMA": task["gamma"],
                    "INTRUDER_MEMBER_COUNT": task["member_count"],
                    "FIRST_DIFFERENT_PRIME_INDEX": None,
                    "PROPOSED_VALUE": None,
                    "EXPECTED_PRIME": None,
                    "DETECTED_BEFORE_BASELINE_BREAK": False,
                    "status": "TIMEOUT",
                })
    return rows, time.monotonic() - started


def recheck_rows(rows: list[dict[str, Any]], primes: list[int], baseline_first_index: int) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for row in rows:
        detected = bool(row.get("DETECTED_BEFORE_BASELINE_BREAK"))
        near_boundary = mp.mpf(str(row.get("closest_rounding_distance", "1"))) < mp.mpf("1e-50")
        small_delta = abs(mp.mpf(str(row.get("last_rounding_delta", "1")))) < mp.mpf("1e-40")
        if not (detected or near_boundary or small_delta):
            continue
        task = {
            "CONTROL_ZERO_AMPLITUDE": row["CONTROL_ZERO_AMPLITUDE"],
            "beta": row["INTRUDER_BETA"],
            "gamma": row["INTRUDER_GAMMA"],
            "member_count": row["INTRUDER_MEMBER_COUNT"],
            "dps": MPMATH_DPS_CONTROL,
            "primes": primes[:baseline_first_index],
            "baseline_first_index": baseline_first_index,
        }
        checked = worker(task)
        stable = (
            checked["FIRST_DIFFERENT_PRIME_INDEX"] == row["FIRST_DIFFERENT_PRIME_INDEX"]
            and checked["PROPOSED_VALUE"] == row["PROPOSED_VALUE"]
        )
        out.append({
            "INTRUDER_BETA": row["INTRUDER_BETA"],
            "INTRUDER_GAMMA": row["INTRUDER_GAMMA"],
            "INITIAL_FIRST_DIFFERENT_PRIME_INDEX": row["FIRST_DIFFERENT_PRIME_INDEX"],
            "CONTROL_FIRST_DIFFERENT_PRIME_INDEX": checked["FIRST_DIFFERENT_PRIME_INDEX"],
            "INITIAL_PROPOSED_VALUE": row["PROPOSED_VALUE"],
            "CONTROL_PROPOSED_VALUE": checked["PROPOSED_VALUE"],
            "PRECISION_STABLE": stable,
        })
    return out


def write_report(summary: dict[str, Any]) -> None:
    first = summary.get("first_detected") or {}
    order_break = first.get("FIRST_DETECTED_ORDER_BREAK")
    if isinstance(order_break, dict):
        order_break_text = (
            f"index={order_break.get('index')}; "
            f"baseline={order_break.get('baseline')}; "
            f"intruder={order_break.get('intruder')}"
        )
    else:
        order_break_text = order_break
    report = f"""# Tour 10K - Correspondance exacte sous intrusion symetrique

```text
STARTING_MAIN_SHA = {summary["STARTING_MAIN_SHA"]}
SEMANTIC_MASTER_SHA = {summary["SEMANTIC_MASTER_SHA"]}
FINAL_MAIN_SHA = {summary["FINAL_MAIN_SHA"]}
REMOTE_MAIN_SHA = {summary["REMOTE_MAIN_SHA"]}
LOCAL_REMOTE_MATCH = {str(summary["LOCAL_REMOTE_MATCH"]).lower()}
GIT_STATUS_SHORT = {summary["GIT_STATUS_SHORT"] or "clean"}

TOTAL_WALL_CLOCK_SECONDS = {summary["TOTAL_WALL_CLOCK_SECONDS"]}
EXPERIMENT_WALL_CLOCK_SECONDS = {summary["EXPERIMENT_WALL_CLOCK_SECONDS"]}
MAX_WORKERS_USED = {summary["MAX_WORKERS_USED"]}
PEAK_CPU_OBSERVED = {summary["PEAK_CPU_OBSERVED"]}
PEAK_MEMORY_GB = {summary["PEAK_MEMORY_GB"]}

BASELINE_CORRESPONDENCE = {summary["BASELINE_CORRESPONDENCE"]}
BASELINE_LAST_CORRECT_INDEX = {summary["BASELINE_LAST_CORRECT_INDEX"]}
BASELINE_LAST_CORRECT_PRIME = {summary["BASELINE_LAST_CORRECT_PRIME"]}
BASELINE_FIRST_DIFFERENT_INDEX = {summary["BASELINE_FIRST_DIFFERENT_INDEX"]}
BASELINE_FIRST_PROPOSED_VALUE = {summary["BASELINE_FIRST_PROPOSED_VALUE"]}
BASELINE_EXPECTED_PRIME = {summary["BASELINE_EXPECTED_PRIME"]}

INTRUDER_CONFIGURATIONS_PLANNED = {summary["INTRUDER_CONFIGURATIONS_PLANNED"]}
INTRUDER_CONFIGURATIONS_COMPLETED = {summary["INTRUDER_CONFIGURATIONS_COMPLETED"]}
INTRUDER_CONFIGURATIONS_TIMEOUT = {summary["INTRUDER_CONFIGURATIONS_TIMEOUT"]}

CONTROL_ZERO_AMPLITUDE_PRESERVED_BASELINE = {str(summary["CONTROL_ZERO_AMPLITUDE_PRESERVED_BASELINE"]).lower()}
DETECTED_BEFORE_BASELINE_BREAK_COUNT = {summary["DETECTED_BEFORE_BASELINE_BREAK_COUNT"]}
NOT_DETECTED_BEFORE_BASELINE_BREAK_COUNT = {summary["NOT_DETECTED_BEFORE_BASELINE_BREAK_COUNT"]}

FIRST_DETECTED_BETA = {first.get("INTRUDER_BETA")}
FIRST_DETECTED_GAMMA = {first.get("INTRUDER_GAMMA")}
FIRST_DETECTED_PRIME_INDEX = {first.get("FIRST_DIFFERENT_PRIME_INDEX")}
FIRST_DETECTED_PROPOSED_VALUE = {first.get("PROPOSED_VALUE")}
FIRST_DETECTED_EXPECTED_PRIME = {first.get("EXPECTED_PRIME")}
FIRST_DETECTED_GAP = {first.get("FIRST_DETECTED_GAP")}
FIRST_DETECTED_TRANSITION = {first.get("FIRST_DETECTED_TRANSITION")}
FIRST_DETECTED_PATTERN = {first.get("FIRST_DETECTED_PATTERN")}
FIRST_DETECTED_FAMILY = {first.get("FIRST_DETECTED_FAMILY")}
FIRST_DETECTED_ORDER_BREAK = {order_break_text}

PRECISION_STABLE = {str(summary["PRECISION_STABLE"]).lower()}
DETECTION_TECHNIQUE_CERTIFIEE = {str(summary["DETECTION_TECHNIQUE_CERTIFIEE"]).lower()}
FINAL_DECISION = {summary["FINAL_DECISION"]}

TOUR10K_FIRST_RUN_DECISION_D_ACCEPTED = false
EXPERIMENT_IS_PROOF_PREMISE = false
GENUINE_OFF_CRITICAL_ZERO_CONSTRAINED = false
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```

## Interpretation

Les resultats ci-dessus portent seulement sur des ensembles symetriques fabriques pre-enregistres. Ils ne contraignent aucun veritable zero non trivial hors de la droite critique et ne reevaluent aucun theoreme terminal.
"""
    (HERE / "REPORT.md").write_text(report, encoding="utf-8", newline="\n")


def main() -> int:
    start_wall = time.monotonic()
    for name in [
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "NUMEXPR_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ]:
        os.environ.setdefault(name, "1")

    HERE.mkdir(parents=True, exist_ok=True)
    starting_sha = git_value("rev-parse", "HEAD")
    if starting_sha != EXPECTED_SEMANTIC_HEAD:
        raise SystemExit(f"unexpected semantic head: {starting_sha}")

    primes, census_gaps, zero_manifest = load_inputs()
    baseline_stream = reconstruct_events([], MPMATH_DPS_INITIAL, SEARCH_X_MAX, 64)
    baseline_diff = first_difference(baseline_stream["events"], primes, 64)
    baseline_first_index = int(baseline_diff["index"])
    exact_primes = primes[: baseline_first_index - 1]
    baseline_structures = derive_structures(exact_primes)

    baseline_exact_domain = {
        "BASELINE_CORRESPONDENCE": "exact" if baseline_diff["last_correct_prime"] == 47 and baseline_diff["proposed"] == 52 and baseline_diff["expected"] == 53 else "failed",
        "BASELINE_LAST_CORRECT_INDEX": baseline_diff["last_correct_index"],
        "BASELINE_LAST_CORRECT_PRIME": baseline_diff["last_correct_prime"],
        "BASELINE_FIRST_DIFFERENT_INDEX": baseline_diff["index"],
        "BASELINE_FIRST_PROPOSED_VALUE": baseline_diff["proposed"],
        "BASELINE_EXPECTED_PRIME": baseline_diff["expected"],
        "SEARCH_X_MAX": SEARCH_X_MAX,
    }
    write_json(HERE / "baseline_exact_domain.json", baseline_exact_domain)
    write_json(HERE / "baseline_structures.json", {
        "BASELINE_PRIMES": baseline_structures["primes"],
        "BASELINE_GAPS": baseline_structures["gaps"],
        "BASELINE_TRANSITIONS": baseline_structures["transitions"],
        "BASELINE_PATTERNS_BY_LENGTH": baseline_structures["patterns_by_length"],
        "BASELINE_FAMILIES": baseline_structures["families"],
        "BASELINE_ORDER": baseline_structures["order"],
        "BASELINE_DENSITY_CONTEXT": baseline_structures["density_context"],
        "successive_gaps_reused_prefix": census_gaps[: len(baseline_structures["gaps"])],
    })

    max_workers = min(8, os.cpu_count() or 1)
    rows, experiment_seconds = execute_grid(primes, baseline_first_index, max_workers)
    rows.sort(key=lambda row: (row["CONTROL_ZERO_AMPLITUDE"] is not True, str(row["INTRUDER_BETA"]), str(row["INTRUDER_GAMMA"])))

    affected: dict[str, Any] = {}
    for row in rows:
        if row.get("DETECTED_BEFORE_BASELINE_BREAK"):
            key = f"beta_{row['INTRUDER_BETA']}_gamma_{row['INTRUDER_GAMMA']}"
            structures = affected_structures(exact_primes, row["events"], int(row["FIRST_DIFFERENT_PRIME_INDEX"]))
            affected[key] = structures
            row["FIRST_DETECTED_GAP"] = structures["INTRUDER_GAP"]
            row["FIRST_DETECTED_TRANSITION"] = structures["INTRUDER_TRANSITION"]
            first_patterns = structures["FIRST_DIFFERENT_PATTERN_BY_LENGTH"]
            row["FIRST_DETECTED_PATTERN"] = next((value[0]["pattern_obtenu"] for value in first_patterns.values() if isinstance(value, list) and value), None)
            family_detail = structures["FIRST_DIFFERENT_FAMILY"]
            row["FIRST_DETECTED_FAMILY"] = family_detail["intruder"] if family_detail else None
            row["FIRST_DETECTED_ORDER_BREAK"] = structures["FIRST_ORDER_BREAK"]
    write_json(HERE / "affected_patterns_and_families.json", affected)

    precision_rows = recheck_rows(rows, primes, baseline_first_index)
    precision_stable = all(row["PRECISION_STABLE"] for row in precision_rows) if precision_rows else True

    csv_rows = [
        {
            "INTRUDER_BETA": row["INTRUDER_BETA"],
            "INTRUDER_GAMMA": row["INTRUDER_GAMMA"],
            "INTRUDER_MEMBER_COUNT": row["INTRUDER_MEMBER_COUNT"],
            "FIRST_DIFFERENT_PRIME_INDEX": row["FIRST_DIFFERENT_PRIME_INDEX"],
            "PROPOSED_VALUE": row["PROPOSED_VALUE"],
            "EXPECTED_PRIME": row["EXPECTED_PRIME"],
            "DETECTED_BEFORE_BASELINE_BREAK": row["DETECTED_BEFORE_BASELINE_BREAK"],
            "status": row["status"],
        }
        for row in rows
    ]
    write_csv(HERE / "intruder_first_differences.csv", csv_rows, [
        "INTRUDER_BETA",
        "INTRUDER_GAMMA",
        "INTRUDER_MEMBER_COUNT",
        "FIRST_DIFFERENT_PRIME_INDEX",
        "PROPOSED_VALUE",
        "EXPECTED_PRIME",
        "DETECTED_BEFORE_BASELINE_BREAK",
        "status",
    ])
    write_csv(HERE / "precision_rechecks.csv", precision_rows, [
        "INTRUDER_BETA",
        "INTRUDER_GAMMA",
        "INITIAL_FIRST_DIFFERENT_PRIME_INDEX",
        "CONTROL_FIRST_DIFFERENT_PRIME_INDEX",
        "INITIAL_PROPOSED_VALUE",
        "CONTROL_PROPOSED_VALUE",
        "PRECISION_STABLE",
    ])

    completed = [row for row in rows if row["status"] == "COMPLETED"]
    timeout = [row for row in rows if row["status"] == "TIMEOUT"]
    detected = [row for row in completed if row.get("DETECTED_BEFORE_BASELINE_BREAK")]
    non_control_completed = [row for row in completed if not row["CONTROL_ZERO_AMPLITUDE"]]
    control = next(row for row in completed if row["CONTROL_ZERO_AMPLITUDE"])
    control_preserved = (
        control["FIRST_DIFFERENT_PRIME_INDEX"] == baseline_first_index
        and control["PROPOSED_VALUE"] == baseline_diff["proposed"]
        and control["EXPECTED_PRIME"] == baseline_diff["expected"]
    )
    if not precision_stable:
        final_decision = "NUMERICALLY_UNDECIDABLE"
        certified = False
    elif detected and control_preserved:
        final_decision = (
            "ALL_PREREGISTERED_INTRUDERS_DETECTED"
            if len(detected) == len(non_control_completed)
            else "SOME_PREREGISTERED_INTRUDERS_DETECTED"
        )
        certified = True
    else:
        final_decision = "DETECTION_NOT_OBSERVED_IN_EXACT_DOMAIN"
        certified = False

    peak_rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_memory_gb = round(peak_rss_kb / (1024 * 1024), 6)
    try:
        peak_cpu = os.getloadavg()[0]
    except OSError:
        peak_cpu = "NOT_AVAILABLE"
    final_sha = git_value("rev-parse", "HEAD")
    remote_sha = git_value("rev-parse", "origin/main")
    status_short = subprocess.check_output(["git", "status", "--short"], cwd=ROOT, text=True).strip()
    first_detected = detected[0] if detected else {}
    summary = {
        "STARTING_MAIN_SHA": starting_sha,
        "SEMANTIC_MASTER_SHA": EXPECTED_SEMANTIC_HEAD,
        "FINAL_MAIN_SHA": final_sha,
        "REMOTE_MAIN_SHA": remote_sha,
        "LOCAL_REMOTE_MATCH": final_sha == remote_sha,
        "GIT_STATUS_SHORT": status_short,
        "TOTAL_WALL_CLOCK_SECONDS": round(time.monotonic() - start_wall, 6),
        "EXPERIMENT_WALL_CLOCK_SECONDS": round(experiment_seconds, 6),
        "MAX_WORKERS_USED": max_workers,
        "PEAK_CPU_OBSERVED": peak_cpu,
        "PEAK_MEMORY_GB": peak_memory_gb,
        **baseline_exact_domain,
        "BASELINE_GAPS": baseline_structures["gaps"],
        "BASELINE_TRANSITIONS": baseline_structures["transitions"],
        "BASELINE_PATTERNS_EVALUABLE": {
            str(length): baseline_structures["patterns_by_length"][str(length)] != NOT_EVALUABLE
            for length in PATTERN_LENGTHS
        },
        "BASELINE_FAMILIES": baseline_structures["families"],
        "BASELINE_ORDER": baseline_structures["order"],
        "BASELINE_DENSITY_CONTEXT": baseline_structures["density_context"],
        "INTRUDER_CONFIGURATIONS_PLANNED": len(grid()),
        "INTRUDER_CONFIGURATIONS_COMPLETED": len(completed),
        "INTRUDER_CONFIGURATIONS_TIMEOUT": len(timeout),
        "CONTROL_ZERO_AMPLITUDE_PRESERVED_BASELINE": control_preserved,
        "DETECTED_BEFORE_BASELINE_BREAK_COUNT": len(detected),
        "NOT_DETECTED_BEFORE_BASELINE_BREAK_COUNT": len(non_control_completed) - len(detected),
        "first_detected": first_detected,
        "PRECISION_STABLE": precision_stable,
        "DETECTION_TECHNIQUE_CERTIFIEE": certified,
        "FINAL_DECISION": final_decision,
        "TOUR10K_FIRST_RUN_DECISION_D_ACCEPTED": False,
        "EXPERIMENT_IS_PROOF_PREMISE": False,
        "GENUINE_OFF_CRITICAL_ZERO_CONSTRAINED": False,
        "TERMINAL_THEOREM_EVALUATION": "NOT_RUN",
        "data_sha256": {
            "prime_census": sha256_file(PRIME_CENSUS_PATH),
            "zero_manifest": sha256_file(ZERO_MANIFEST_PATH),
        },
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "thread_env": {
                name: os.environ.get(name)
                for name in [
                    "OMP_NUM_THREADS",
                    "OPENBLAS_NUM_THREADS",
                    "MKL_NUM_THREADS",
                    "NUMEXPR_NUM_THREADS",
                    "VECLIB_MAXIMUM_THREADS",
                ]
            },
        },
    }
    write_json(HERE / "runtime.json", {
        "TOTAL_WALL_CLOCK_SECONDS": summary["TOTAL_WALL_CLOCK_SECONDS"],
        "EXPERIMENT_WALL_CLOCK_SECONDS": summary["EXPERIMENT_WALL_CLOCK_SECONDS"],
        "MAX_WORKERS_USED": max_workers,
        "PEAK_CPU_OBSERVED": peak_cpu,
        "PEAK_MEMORY_GB": peak_memory_gb,
        "limits": {
            "TOTAL_WALL_CLOCK_LIMIT_SECONDS": TOTAL_WALL_CLOCK_LIMIT_SECONDS,
            "EXPERIMENT_HARD_STOP_SECONDS": EXPERIMENT_HARD_STOP_SECONDS,
            "TARGET_EXPERIMENT_SECONDS": TARGET_EXPERIMENT_SECONDS,
            "RESERVE_SECONDS": RESERVE_SECONDS,
        },
    })
    write_json(HERE / "summary.json", summary)
    write_report(summary)
    print(stable_json({
        "BASELINE_FIRST_DIFFERENT_INDEX": baseline_first_index,
        "DETECTED_BEFORE_BASELINE_BREAK_COUNT": len(detected),
        "FINAL_DECISION": final_decision,
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
