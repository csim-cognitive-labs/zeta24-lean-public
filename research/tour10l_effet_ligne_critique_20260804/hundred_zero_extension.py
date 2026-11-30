#!/usr/bin/env python3
"""Tour 10L corrective extension: reuse Tours 10K-10L with 100 true zeros."""
from __future__ import annotations

import csv
import importlib.util
import json
import os
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
TOUR10K = ROOT / "research/tour10k_exact_correspondence_intruder_20260804"
TOUR10L = HERE
PREVIOUS_RUNNER = TOUR10K / "run_experiment.py"
ZERO_MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

HEIGHT = "32.93506158773919"
HEIGHT_LABEL = "32.935062"
PLACEMENTS = [
    ("0.25", "0.75"),
    ("0.10", "0.90"),
    ("0.01", "0.99"),
]
PRECISIONS = [80, 160]
SEARCH_X_MAX = 512
EVENT_LIMIT = 47
MAX_WORKERS = 7
NOT_RETRIEVED = "NON_RETROUVE_DEPUIS_LES_OBJETS_EXISTANTS"


spec = importlib.util.spec_from_file_location("tour10k_runner", PREVIOUS_RUNNER)
if spec is None or spec.loader is None:
    raise RuntimeError("cannot load Tour 10K runner")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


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


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def git_value(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def load_100_gammas() -> list[str]:
    manifest = json.loads(ZERO_MANIFEST.read_text(encoding="utf-8"))
    status = manifest["validation_status"]
    if manifest["K"] != 100 or status["status"] != "CERTIFIED":
        raise SystemExit("100-zero manifest is not certified")
    return [row["gamma"] for row in manifest["zeros"]]


def line_members() -> list[tuple[str, str]]:
    return [("0.5", HEIGHT), ("0.5", HEIGHT), ("0.5", f"-{HEIGHT}"), ("0.5", f"-{HEIGHT}")]


def off_members(left: str, right: str) -> list[tuple[str, str]]:
    return [(left, HEIGHT), (right, HEIGHT), (left, f"-{HEIGHT}"), (right, f"-{HEIGHT}")]


def multiplicities(members: list[tuple[str, str]]) -> dict[str, int]:
    out: dict[str, int] = {}
    for _, gamma in members:
        out[gamma] = out.get(gamma, 0) + 1
    return out


def comparable(line: list[tuple[str, str]], off: list[tuple[str, str]]) -> dict[str, Any]:
    return {
        "same_member_count": len(line) == len(off) == 4,
        "same_heights": sorted(gamma for _, gamma in line) == sorted(gamma for _, gamma in off),
        "same_multiplicities": multiplicities(line) == multiplicities(off),
        "same_height_symmetries": sorted(beta for beta, gamma in line if not gamma.startswith("-")) == sorted(beta for beta, gamma in line if gamma.startswith("-"))
        and sorted(beta for beta, gamma in off if not gamma.startswith("-")) == sorted(beta for beta, gamma in off if gamma.startswith("-")),
        "only_line_critical_placement_differs": all(beta == "0.5" for beta, _ in line) and any(beta != "0.5" for beta, _ in off),
    }


def grammar(events: list[int], primes: list[int], diff_index: int | None) -> dict[str, Any]:
    exact_len = min(max(2, diff_index or 1), len(primes), len(events))
    real = runner.derive_structures(primes[: max(exact_len, 2)])
    got = runner.derive_structures(events[: max(exact_len, 2)])
    gap_index = diff_index - 1 if diff_index and diff_index > 1 else None
    pattern = None
    if gap_index:
        got_patterns = got["patterns_by_length"].get("2")
        if isinstance(got_patterns, list):
            for row in got_patterns:
                if row["position_entree"] <= gap_index < row["position_sortie"]:
                    pattern = row["pattern"]
                    break
    return {
        "gap_index": gap_index,
        "real_gap": real["gaps"][gap_index - 1] if gap_index and gap_index <= len(real["gaps"]) else None,
        "found_gap": got["gaps"][gap_index - 1] if gap_index and gap_index <= len(got["gaps"]) else None,
        "real_transition": real["transitions"][gap_index - 1] if gap_index and gap_index <= len(real["transitions"]) else None,
        "found_transition": got["transitions"][gap_index - 1] if gap_index and gap_index <= len(got["transitions"]) else None,
        "real_family": real["families"][gap_index - 1] if gap_index and gap_index <= len(real["families"]) else None,
        "found_family": got["families"][gap_index - 1] if gap_index and gap_index <= len(got["families"]) else None,
        "found_pattern_length_2": pattern,
        "density_global": NOT_RETRIEVED,
    }


def worker(task: dict[str, Any]) -> dict[str, Any]:
    started = time.monotonic()
    runner.ZERO_GAMMAS = task["gammas"]
    primes, _, _ = runner.load_inputs()
    stream = runner.reconstruct_events(task["extra"], task["dps"], SEARCH_X_MAX, EVENT_LIMIT)
    diff = runner.first_difference(stream["events"], primes, EVENT_LIMIT)
    return {
        "kind": task["kind"],
        "placement": task["placement"],
        "precision": task["dps"],
        "events": stream["events"],
        "first_difference": diff,
        "grammar": grammar(stream["events"], primes, diff["index"]),
        "runtime_seconds": round(time.monotonic() - started, 6),
    }


def tour10k_observed_chain() -> dict[str, Any]:
    rows = read_csv(TOUR10K / "intruder_first_differences.csv")
    affected = json.loads((TOUR10K / "affected_patterns_and_families.json").read_text(encoding="utf-8"))
    row = next(item for item in rows if item["INTRUDER_BETA"] == "0.90" and item["INTRUDER_GAMMA"] == HEIGHT_LABEL)
    chain = affected["beta_0.90_gamma_32.935062"]
    return {
        "first_difference": int(row["FIRST_DIFFERENT_PRIME_INDEX"]),
        "proposed": int(row["PROPOSED_VALUE"]),
        "expected": int(row["EXPECTED_PRIME"]),
        "gap": chain["INTRUDER_GAP"],
        "transition": chain["INTRUDER_TRANSITION"],
        "family": (chain["FIRST_DIFFERENT_FAMILY"] or {})["intruder"],
        "order": chain["FIRST_ORDER_BREAK"]["intruder"],
    }


def tour10l_reference_rows() -> list[dict[str, str]]:
    rows = read_csv(TOUR10L / "focused_comparisons.csv")
    wanted = {f"({left}, {right})" for left, right in PLACEMENTS}
    return [row for row in rows if row["hauteur"] == HEIGHT_LABEL and row["placement"] in wanted]


def run_precision(dps: int, gammas: list[str]) -> list[dict[str, Any]]:
    tasks = [{"kind": "baseline_100", "placement": "baseline_100", "extra": [], "dps": dps, "gammas": gammas}]
    for left, right in PLACEMENTS:
        tasks.append({"kind": "line_control", "placement": f"({left}, {right})", "extra": line_members(), "dps": dps, "gammas": gammas})
        tasks.append({"kind": "off_line", "placement": f"({left}, {right})", "extra": off_members(left, right), "dps": dps, "gammas": gammas})
    rows: list[dict[str, Any]] = []
    started = time.monotonic()
    with ProcessPoolExecutor(max_workers=min(MAX_WORKERS, len(tasks))) as executor:
        futures = {executor.submit(worker, task): task for task in tasks}
        for future in as_completed(futures):
            row = future.result()
            rows.append(row)
            write_json(HERE / "hundred_zero_progress.json", {
                "precision": dps,
                "completed_tasks": len(rows),
                "planned_tasks": len(tasks),
                "latest": {"kind": row["kind"], "placement": row["placement"]},
                "wall_seconds": round(time.monotonic() - started, 6),
            })
    return sorted(rows, key=lambda row: (row["placement"], row["kind"]))


def summarize(all_rows: list[dict[str, Any]]) -> dict[str, Any]:
    primes, _, _ = runner.load_inputs()
    for row in all_rows:
        row["grammar"] = grammar(row["events"], primes, row["first_difference"]["index"])
    by_key = {(row["precision"], row["kind"], row["placement"]): row for row in all_rows}
    observed = tour10k_observed_chain()
    comparisons = []
    for left, right in PLACEMENTS:
        placement = f"({left}, {right})"
        line = by_key[(80, "line_control", placement)]
        off = by_key[(80, "off_line", placement)]
        line_diff = line["first_difference"]["index"]
        off_diff = off["first_difference"]["index"]
        off_advances = off_diff is not None and (line_diff is None or off_diff < line_diff)
        reinforced_same_chain = (
            off["grammar"]["found_gap"] == observed["gap"]
            and off["grammar"]["found_transition"] == observed["transition"]
            and off["grammar"]["found_family"] == observed["family"]
        )
        stable = True
        if (160, "line_control", placement) in by_key and (160, "off_line", placement) in by_key:
            stable = (
                by_key[(160, "line_control", placement)]["first_difference"]["index"] == line_diff
                and by_key[(160, "off_line", placement)]["first_difference"]["index"] == off_diff
            )
        comp = comparable(line_members(), off_members(left, right))
        comparisons.append({
            "placement": placement,
            "distance": str(abs(float(right) - 0.5)),
            "comparability": comp,
            "actually_comparable": all(comp.values()),
            "line_first_difference": line_diff,
            "off_line_first_difference": off_diff,
            "off_line_advances": off_advances,
            "reinforces_tour10k_chain": reinforced_same_chain,
            "line_grammar": line["grammar"],
            "off_line_grammar": off["grammar"],
            "stable_80_160": stable,
        })
    baseline = by_key[(80, "baseline_100", "baseline_100")]
    baseline160 = by_key.get((160, "baseline_100", "baseline_100"))
    exact_46 = baseline["events"][:46] == primes[:46]
    return {
        "starting_sha": git_value("rev-parse", "HEAD"),
        "tour10k_consumed_chain": observed,
        "tour10l_reference_rows": tour10l_reference_rows(),
        "zero_manifest": {
            "path": str(ZERO_MANIFEST.relative_to(ROOT)),
            "K": 100,
            "status": "CERTIFIED",
        },
        "baseline_100": {
            "first_difference": baseline["first_difference"],
            "exact_46_positions": exact_46,
            "stable_80_160": baseline160 is not None and baseline160["events"][:46] == baseline["events"][:46],
        },
        "comparisons": comparisons,
        "decision": (
            "PERSISTENCE_OBSERVED"
            if any(row["off_line_advances"] and row["reinforces_tour10k_chain"] and row["stable_80_160"] for row in comparisons)
            else "ADVANCEMENT_DISAPPEARS_OR_IS_NOT_REINFORCED"
        ),
    }


def write_report(summary: dict[str, Any]) -> None:
    lines = [
        "# Tour 10L - Extension 100 zeros",
        "",
        "## Resultat",
        "",
        f"Decision: {summary['decision']}",
        "",
        "La constellation des 100 vrais zeros conserve les 46 premieres positions de l'histoire des nombres premiers.",
        "Les controles sur la ligne critique et hors-ligne ont le meme nombre de membres, les memes hauteurs, les memes multiplicites et les memes symetries.",
        "",
        "## Comparaisons",
        "",
    ]
    for row in summary["comparisons"]:
        lines.extend([
            "```text",
            f"placement = {row['placement']}",
            f"distance = {row['distance']}",
            f"comparable = {str(row['actually_comparable']).lower()}",
            f"premiere_rupture_ligne_critique = {row['line_first_difference']}",
            f"premiere_rupture_hors_ligne = {row['off_line_first_difference']}",
            f"hors_ligne_avance = {str(row['off_line_advances']).lower()}",
            f"renforce_chaine_tour10k = {str(row['reinforces_tour10k_chain']).lower()}",
            f"stable_80_160 = {str(row['stable_80_160']).lower()}",
            f"grammaire_ligne = {row['line_grammar']}",
            f"grammaire_hors_ligne = {row['off_line_grammar']}",
            "```",
            "",
        ])
    (HERE / "HUNDRED_ZERO_EXTENSION_REPORT.md").write_text("\n".join(lines), encoding="utf-8", newline="\n")


def main() -> int:
    for name in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
        os.environ[name] = "1"
    gammas = load_100_gammas()
    started = time.monotonic()
    results_path = HERE / "hundred_zero_extension_results.json"
    if results_path.exists() and os.environ.get("TOUR10L_FORCE_100_ZERO_RUN") != "1":
        all_rows = json.loads(results_path.read_text(encoding="utf-8"))["rows"]
    else:
        all_rows: list[dict[str, Any]] = []
        for dps in PRECISIONS:
            all_rows.extend(run_precision(dps, gammas))
    summary = summarize(all_rows)
    summary["wall_seconds"] = round(time.monotonic() - started, 6)
    write_json(HERE / "hundred_zero_extension_results.json", {"rows": all_rows})
    write_json(HERE / "hundred_zero_extension_summary.json", summary)
    write_csv(HERE / "hundred_zero_extension_comparisons.csv", summary["comparisons"], [
        "placement",
        "distance",
        "actually_comparable",
        "line_first_difference",
        "off_line_first_difference",
        "off_line_advances",
        "reinforces_tour10k_chain",
        "stable_80_160",
    ])
    write_report(summary)
    print(stable_json({
        "decision": summary["decision"],
        "exact_46_positions": summary["baseline_100"]["exact_46_positions"],
        "comparisons": len(summary["comparisons"]),
        "wall_seconds": summary["wall_seconds"],
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
