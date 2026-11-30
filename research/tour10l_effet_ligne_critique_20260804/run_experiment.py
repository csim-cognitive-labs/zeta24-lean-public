#!/usr/bin/env python3
"""Tour 10L: compare same-height critical-line and off-critical constellations."""
from __future__ import annotations

import csv
import hashlib
import importlib.util
import json
import os
import platform
import resource
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PREVIOUS_RUNNER = ROOT / "research/tour10k_exact_correspondence_intruder_20260804/run_experiment.py"
PREVIOUS_BASELINE_DOMAIN = ROOT / "research/tour10k_exact_correspondence_intruder_20260804/baseline_exact_domain.json"
PRIME_CENSUS_PATH = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
ZERO_MANIFEST_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

EXPECTED_MAIN_SHA = "6a3e691d3f9120f960258cb50363729d3a06e4f4"
SEMANTIC_MASTER_COMMIT = "380055eee328b7139707022ae74d5cf18861a4b6"
TOTAL_MAXIMUM_SECONDS = 86400
CALCULATION_STOP_SECONDS = 86100
ARTIFACT_TEST_COMMIT_RESERVE_SECONDS = 300
USER_CONTINUE_STARTED_CALCULATION = True
SEARCH_X_MAX = 1024
BASELINE_EVENT_LIMIT = 64
PRECISIONS = [160, 320, 480]
BASE_PRECISION = 160
CONTROL_PRECISION = 320
OPTIONAL_PRECISION = 480
MAX_WORKERS = 8
COMMON_PRIMES = [2, 3, 5, 7]
TRUE_ZERO_HEIGHTS = ["14.134725", "21.022040", "25.010858", "30.424876", "32.935062"]
PLACEMENTS = [
    ("0.49", "0.51"),
    ("0.48", "0.52"),
    ("0.47", "0.53"),
    ("0.46", "0.54"),
    ("0.45", "0.55"),
    ("0.425", "0.575"),
    ("0.40", "0.60"),
    ("0.375", "0.625"),
    ("0.35", "0.65"),
    ("0.30", "0.70"),
    ("0.25", "0.75"),
    ("0.20", "0.80"),
    ("0.15", "0.85"),
    ("0.10", "0.90"),
    ("0.05", "0.95"),
    ("0.01", "0.99"),
]
REQUIRED_HEIGHTS = {"21.022040", "32.935062"}
REQUIRED_PLACEMENTS = {("0.45", "0.55"), ("0.40", "0.60"), ("0.25", "0.75"), ("0.10", "0.90")}
DECISIONS = {
    "EFFET PROPRE OBSERVE DANS LE DOMAINE ETUDIE",
    "EFFET PROPRE NON CONFIRME",
    "PREMIER VERROU TOUJOURS OUVERT",
    "RESULTAT INSTABLE",
}
NOT_RETRIEVED = "NON_RETROUVE_DEPUIS_LES_OBJETS_EXISTANTS"
NOT_COMPARABLE = "NON COMPARABLE DANS LE DOMAINE ETUDIE"
RECEIVABLE = "RECEVABLE"


spec = importlib.util.spec_from_file_location("tour10k_exact_runner", PREVIOUS_RUNNER)
if spec is None or spec.loader is None:
    raise RuntimeError("previous runner cannot be loaded")
previous = importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)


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


def git_value(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def format_height(value: Decimal) -> str:
    return f"{value.quantize(Decimal('0.000001')):.6f}"


def planned_heights() -> list[str]:
    getcontext().prec = 40
    start = Decimal(TRUE_ZERO_HEIGHTS[0])
    end = Decimal("1000")
    extra = [format_height(start + (end - start) * Decimal(k) / Decimal(58)) for k in range(1, 58)]
    heights = TRUE_ZERO_HEIGHTS + ["100", "1000"] + extra
    unique = sorted(set(heights), key=lambda item: Decimal(item))
    if len(unique) != 64:
        raise RuntimeError(f"unexpected height count: {len(unique)}")
    return unique


def line_members(height: str) -> list[tuple[str, str]]:
    return [("0.5", height), ("0.5", height), ("0.5", f"-{height}"), ("0.5", f"-{height}")]


def off_members(height: str, placement: tuple[str, str]) -> list[tuple[str, str]]:
    left, right = placement
    return [(left, height), (right, height), (left, f"-{height}"), (right, f"-{height}")]


def signed_height(member: tuple[str, str]) -> str:
    return member[1]


def height_multiplicities(members: list[tuple[str, str]]) -> dict[str, int]:
    out: dict[str, int] = {}
    for member in members:
        out[signed_height(member)] = out.get(signed_height(member), 0) + 1
    return out


def symmetry_signature(members: list[tuple[str, str]]) -> dict[str, Any]:
    positives = sorted(beta for beta, gamma in members if not gamma.startswith("-"))
    negatives = sorted(beta for beta, gamma in members if gamma.startswith("-"))
    return {
        "positive_members": positives,
        "negative_members": negatives,
        "height_reflection_preserved": positives == negatives,
    }


def structures_for_events(events: list[int], limit: int) -> dict[str, Any]:
    return previous.derive_structures(events[:limit])


def common_beginning_ok(events: list[int], real_primes: list[int]) -> bool:
    if events[: len(COMMON_PRIMES)] != COMMON_PRIMES:
        return False
    real = structures_for_events(real_primes, len(COMMON_PRIMES))
    got = structures_for_events(events, len(COMMON_PRIMES))
    return (
        got["gaps"] == real["gaps"]
        and got["transitions"] == real["transitions"]
        and got["patterns_by_length"] == real["patterns_by_length"]
        and got["families"] == real["families"]
        and got["order"] == real["order"]
        and got["density_context"] == real["density_context"]
    )


def first_diff(events: list[int], real_primes: list[int], limit: int) -> dict[str, Any]:
    return previous.first_difference(events, real_primes, limit)


def value_at(values: list[Any], index: int | None) -> Any:
    if index is None or index < 1 or index > len(values):
        return None
    return values[index - 1]


def pattern_at(structures: dict[str, Any], gap_index: int | None) -> dict[str, Any]:
    out: dict[str, Any] = {}
    if gap_index is None:
        return out
    zero_index = gap_index - 1
    for length_text, rows in structures["patterns_by_length"].items():
        if not isinstance(rows, list):
            out[length_text] = rows
            continue
        candidates = [
            row for row in rows
            if row["position_entree"] <= gap_index and row["position_sortie"] > gap_index
        ]
        if not candidates and 0 <= zero_index < len(rows):
            candidates = [rows[zero_index]]
        out[length_text] = candidates[:1]
    return out


def grammar_at(events: list[int], real_primes: list[int], diff_index: int | None) -> dict[str, Any]:
    limit = max(len(COMMON_PRIMES), min(len(real_primes), 15))
    structures = structures_for_events(events, limit)
    real = structures_for_events(real_primes, limit)
    gap_index = diff_index - 1 if diff_index and diff_index > 1 else None
    return {
        "gap_index": gap_index,
        "ecart_reel": value_at(real["gaps"], gap_index),
        "ecart_retrouve": value_at(structures["gaps"], gap_index),
        "transition_reelle": value_at(real["transitions"], gap_index),
        "transition_retrouvee": value_at(structures["transitions"], gap_index),
        "pattern_reel": pattern_at(real, gap_index),
        "pattern_retrouve": pattern_at(structures, gap_index),
        "famille_reelle": value_at(real["families"], gap_index),
        "famille_retrouvee": value_at(structures["families"], gap_index),
        "entree_ou_sortie_reelle": {"entree": gap_index, "sortie": diff_index} if gap_index else None,
        "entree_ou_sortie_retrouvee": {"entree": gap_index, "sortie": diff_index} if gap_index else None,
        "ordre_reel": {
            "local": value_at(real["order"]["transitions"], gap_index),
            "global": real["order"],
        },
        "ordre_retrouve": {
            "local": value_at(structures["order"]["transitions"], gap_index),
            "global": structures["order"],
        },
        "densite_globale_reelle": real["density_context"],
        "densite_globale_retrouvee": structures["density_context"],
        "grammaire_complete_reelle": {
            "ecarts": real["gaps"],
            "transitions": real["transitions"],
            "patterns": real["patterns_by_length"],
            "familles": real["families"],
            "ordre": real["order"],
            "densite_globale": real["density_context"],
        },
        "grammaire_complete_retrouvee": {
            "ecarts": structures["gaps"],
            "transitions": structures["transitions"],
            "patterns": structures["patterns_by_length"],
            "familles": structures["families"],
            "ordre": structures["order"],
            "densite_globale": structures["density_context"],
        },
        "premiere_difference_dans_la_grammaire_complete": (
            "densite_globale" if structures["density_context"] == NOT_RETRIEVED else "position"
        ),
    }


def compute_line(height: str, dps: int, real_primes: list[int], baseline_first_index: int) -> dict[str, Any]:
    members = line_members(height)
    stream = previous.reconstruct_events(members, dps, SEARCH_X_MAX, baseline_first_index)
    diff = first_diff(stream["events"], real_primes, baseline_first_index)
    return {
        "members": members,
        "events": stream["events"],
        "diff": diff,
        "common_beginning_ok": common_beginning_ok(stream["events"], real_primes),
        "closest_rounding_distance": stream["closest_rounding_distance"],
        "last_rounding_delta": stream["last_rounding_delta"],
    }


def compute_off(height: str, placement: tuple[str, str], dps: int, real_primes: list[int], baseline_first_index: int) -> dict[str, Any]:
    members = off_members(height, placement)
    stream = previous.reconstruct_events(members, dps, SEARCH_X_MAX, baseline_first_index)
    diff = first_diff(stream["events"], real_primes, baseline_first_index)
    return {
        "members": members,
        "events": stream["events"],
        "diff": diff,
        "common_beginning_ok": common_beginning_ok(stream["events"], real_primes),
        "closest_rounding_distance": stream["closest_rounding_distance"],
        "last_rounding_delta": stream["last_rounding_delta"],
    }


def comparison_row(
    height: str,
    placement: tuple[str, str],
    line: dict[str, Any],
    off: dict[str, Any],
    real_primes: list[int],
    dps: int,
) -> dict[str, Any]:
    line_diff = line["diff"]
    off_diff = off["diff"]
    comparable_shape = (
        len(line["members"]) == len(off["members"])
        and sorted(signed_height(m) for m in line["members"]) == sorted(signed_height(m) for m in off["members"])
        and height_multiplicities(line["members"]) == height_multiplicities(off["members"])
        and symmetry_signature(line["members"])["height_reflection_preserved"]
        and symmetry_signature(off["members"])["height_reflection_preserved"]
    )
    recevable = comparable_shape and line["common_beginning_ok"] and off["common_beginning_ok"]
    last_common = min(line_diff["last_correct_index"], off_diff["last_correct_index"])
    first_pair_diff = None
    for idx, (left, right) in enumerate(zip(line["events"], off["events"]), start=1):
        if left != right:
            first_pair_diff = idx
            break
    if first_pair_diff is None and len(line["events"]) != len(off["events"]):
        first_pair_diff = min(len(line["events"]), len(off["events"])) + 1
    line_grammar = grammar_at(line["events"], real_primes, line_diff["index"])
    off_grammar = grammar_at(off["events"], real_primes, off_diff["index"])
    status = RECEIVABLE if recevable else NOT_COMPARABLE
    return {
        "precision": dps,
        "hauteur": height,
        "placement_gauche": placement[0],
        "placement_droite": placement[1],
        "membres_ligne_critique": line["members"],
        "membres_hors_ligne_critique": off["members"],
        "meme_nombre_membres": len(line["members"]) == len(off["members"]),
        "memes_hauteurs": sorted(signed_height(m) for m in line["members"]) == sorted(signed_height(m) for m in off["members"]),
        "memes_multiplicites": height_multiplicities(line["members"]) == height_multiplicities(off["members"]),
        "memes_symetries": symmetry_signature(line["members"])["height_reflection_preserved"] and symmetry_signature(off["members"])["height_reflection_preserved"],
        "difference_limitee_ligne_critique": all(beta == "0.5" for beta, _ in line["members"]) and any(beta != "0.5" for beta, _ in off["members"]),
        "statut": status,
        "derniere_position_structure_reelle_commune": last_common if recevable else None,
        "premiere_position_ou_elles_different": first_pair_diff if recevable else None,
        "premiere_difference_ligne_critique": line_diff["index"],
        "premiere_difference_hors_ligne_critique": off_diff["index"],
        "premier_retrouve_ligne_critique": line_diff["proposed"],
        "premier_retrouve_hors_ligne_critique": off_diff["proposed"],
        "premier_reel_ligne_critique": line_diff["expected"],
        "premier_reel_hors_ligne_critique": off_diff["expected"],
        "ecart_reel": off_grammar["ecart_reel"],
        "ecart_ligne_critique": line_grammar["ecart_retrouve"],
        "ecart_hors_ligne_critique": off_grammar["ecart_retrouve"],
        "transition_reelle": off_grammar["transition_reelle"],
        "transition_ligne_critique": line_grammar["transition_retrouvee"],
        "transition_hors_ligne_critique": off_grammar["transition_retrouvee"],
        "pattern_reel": off_grammar["pattern_reel"],
        "pattern_ligne_critique": line_grammar["pattern_retrouve"],
        "pattern_hors_ligne_critique": off_grammar["pattern_retrouve"],
        "famille_reelle": off_grammar["famille_reelle"],
        "famille_ligne_critique": line_grammar["famille_retrouvee"],
        "famille_hors_ligne_critique": off_grammar["famille_retrouvee"],
        "entree_ou_sortie_reelle": off_grammar["entree_ou_sortie_reelle"],
        "entree_ou_sortie_ligne_critique": line_grammar["entree_ou_sortie_retrouvee"],
        "entree_ou_sortie_hors_ligne_critique": off_grammar["entree_ou_sortie_retrouvee"],
        "ordre_reel": off_grammar["ordre_reel"],
        "ordre_ligne_critique": line_grammar["ordre_retrouve"],
        "ordre_hors_ligne_critique": off_grammar["ordre_retrouve"],
        "densite_globale_reelle": NOT_RETRIEVED,
        "densite_globale_ligne_critique": NOT_RETRIEVED,
        "densite_globale_hors_ligne_critique": NOT_RETRIEVED,
        "premiere_difference_grammaire_complete": "densite_globale_non_retrouvee",
        "ligne_events": line["events"],
        "hors_ligne_events": off["events"],
        "line_rounding": line["closest_rounding_distance"],
        "off_rounding": off["closest_rounding_distance"],
    }


def height_worker(task: dict[str, Any]) -> dict[str, Any]:
    started_wall = time.monotonic()
    started_cpu = time.process_time()
    height = task["height"]
    dps = task["dps"]
    real_primes = task["real_primes"]
    baseline_first_index = task["baseline_first_index"]
    line = compute_line(height, dps, real_primes, baseline_first_index)
    rows = [
        comparison_row(height, placement, line, compute_off(height, placement, dps, real_primes, baseline_first_index), real_primes, dps)
        for placement in PLACEMENTS
    ]
    return {
        "height": height,
        "precision": dps,
        "rows": rows,
        "wall_seconds": time.monotonic() - started_wall,
        "cpu_seconds": time.process_time() - started_cpu,
    }


def load_inputs() -> tuple[list[int], list[int], dict[str, Any]]:
    census = json.loads(PRIME_CENSUS_PATH.read_text(encoding="utf-8"))
    zero_manifest = json.loads(ZERO_MANIFEST_PATH.read_text(encoding="utf-8"))
    primes = [int(value) for value in census["primes"][:256]]
    gaps = [int(value) for value in census["successive_gaps"][:255]]
    return primes, gaps, zero_manifest


def load_verified_baseline_domain() -> dict[str, Any]:
    data = json.loads(PREVIOUS_BASELINE_DOMAIN.read_text(encoding="utf-8"))
    diff = {
        "index": data["BASELINE_FIRST_DIFFERENT_INDEX"],
        "proposed": data["BASELINE_FIRST_PROPOSED_VALUE"],
        "expected": data["BASELINE_EXPECTED_PRIME"],
        "last_correct_index": data["BASELINE_LAST_CORRECT_INDEX"],
        "last_correct_prime": data["BASELINE_LAST_CORRECT_PRIME"],
    }
    if diff["last_correct_index"] != 15 or diff["last_correct_prime"] != 47 or diff["proposed"] != 52 or diff["expected"] != 53:
        raise SystemExit(f"unexpected verified baseline domain: {diff}")
    return diff


def execute_heights(heights: list[str], dps: int, real_primes: list[int], baseline_first_index: int, deadline: float) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    started = time.monotonic()
    tasks = [{"height": height, "dps": dps, "real_primes": real_primes[:baseline_first_index], "baseline_first_index": baseline_first_index} for height in heights]
    results: list[dict[str, Any]] = []
    interrupted = 0
    workers = min(MAX_WORKERS, os.cpu_count() or 1)
    progress_path = HERE / "progress.json"
    for batch_start in range(0, len(tasks), workers):
        batch = tasks[batch_start : batch_start + workers]
        if time.monotonic() >= deadline and not USER_CONTINUE_STARTED_CALCULATION:
            interrupted += 16 * len(batch)
            continue
        with ProcessPoolExecutor(max_workers=workers) as executor:
            futures = {executor.submit(height_worker, task): task for task in batch}
            for future in as_completed(futures):
                row = future.result()
                results.append(row)
                write_json(progress_path, {
                    "precision": dps,
                    "height_tasks_completed": len(results),
                    "height_tasks_planned": len(tasks),
                    "comparisons_completed": len(results) * len(PLACEMENTS),
                    "comparisons_planned": len(tasks) * len(PLACEMENTS),
                    "active_batch_start": batch_start,
                    "latest_height_completed": row["height"],
                    "workers": workers,
                    "wall_seconds": round(time.monotonic() - started, 6),
                })
        if time.monotonic() >= deadline and not USER_CONTINUE_STARTED_CALCULATION:
            remaining = len(tasks) - len(results)
            interrupted += 16 * remaining
            break
    runtime = {
        "precision": dps,
        "wall_seconds": round(time.monotonic() - started, 6),
        "workers": workers,
        "height_tasks_completed": len(results),
        "height_tasks_planned": len(tasks),
        "comparisons_interrupted": interrupted,
        "cpu_seconds": round(sum(item["cpu_seconds"] for item in results), 6),
    }
    return results, runtime


def flatten(results: list[dict[str, Any]]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for result in results:
        rows.extend(result["rows"])
    return sorted(rows, key=lambda row: (Decimal(row["hauteur"]), row["placement_gauche"], row["placement_droite"], row["precision"]))


def precision_key(row: dict[str, Any]) -> tuple[str, str, str]:
    return (row["hauteur"], row["placement_gauche"], row["placement_droite"])


def stability_rows(primary: list[dict[str, Any]], controls: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_control = {precision_key(row): row for row in controls}
    rows = []
    for row in primary:
        other = by_control.get(precision_key(row))
        stable = bool(other) and row["premiere_difference_ligne_critique"] == other["premiere_difference_ligne_critique"] and row["premiere_difference_hors_ligne_critique"] == other["premiere_difference_hors_ligne_critique"]
        rows.append({
            "hauteur": row["hauteur"],
            "placement_gauche": row["placement_gauche"],
            "placement_droite": row["placement_droite"],
            "precision_initiale": row["precision"],
            "precision_controle": other["precision"] if other else None,
            "premiere_difference_ligne_critique_initiale": row["premiere_difference_ligne_critique"],
            "premiere_difference_ligne_critique_controle": other["premiere_difference_ligne_critique"] if other else None,
            "premiere_difference_hors_ligne_critique_initiale": row["premiere_difference_hors_ligne_critique"],
            "premiere_difference_hors_ligne_critique_controle": other["premiere_difference_hors_ligne_critique"] if other else None,
            "stable": stable,
        })
    return rows


def determine_decision(primary_rows: list[dict[str, Any]], precision_rows: list[dict[str, Any]]) -> str:
    recevable = [row for row in primary_rows if row["statut"] == RECEIVABLE]
    if any(not row["stable"] for row in precision_rows):
        return "RESULTAT INSTABLE"
    if any(row["premiere_difference_ligne_critique"] < row["premiere_difference_hors_ligne_critique"] for row in recevable):
        return "EFFET PROPRE NON CONFIRME"
    required = [
        row for row in recevable
        if row["hauteur"] in REQUIRED_HEIGHTS and (row["placement_gauche"], row["placement_droite"]) in REQUIRED_PLACEMENTS
    ]
    required_ok = len(required) == 8 and all(
        row["premiere_difference_hors_ligne_critique"] < row["premiere_difference_ligne_critique"]
        for row in required
    )
    inverse_absent = all(row["premiere_difference_ligne_critique"] >= row["premiere_difference_hors_ligne_critique"] for row in recevable)
    grammar_named = all(row["densite_globale_reelle"] != NOT_RETRIEVED for row in required)
    if required_ok and inverse_absent and grammar_named:
        return "EFFET PROPRE OBSERVE DANS LE DOMAINE ETUDIE"
    return "PREMIER VERROU TOUJOURS OUVERT"


def compact_row(row: dict[str, Any]) -> dict[str, Any]:
    fields = [
        "precision",
        "hauteur",
        "placement_gauche",
        "placement_droite",
        "statut",
        "derniere_position_structure_reelle_commune",
        "premiere_position_ou_elles_different",
        "premiere_difference_ligne_critique",
        "premiere_difference_hors_ligne_critique",
        "ecart_reel",
        "ecart_ligne_critique",
        "ecart_hors_ligne_critique",
        "transition_reelle",
        "transition_ligne_critique",
        "transition_hors_ligne_critique",
        "famille_reelle",
        "famille_ligne_critique",
        "famille_hors_ligne_critique",
        "densite_globale_reelle",
        "densite_globale_ligne_critique",
        "densite_globale_hors_ligne_critique",
        "premiere_difference_grammaire_complete",
    ]
    return {field: row.get(field) for field in fields}


def report_text(summary: dict[str, Any], required_rows: list[dict[str, Any]]) -> str:
    lines = [
        "# Tour 10L - Effet propre d'un membre hors de la ligne critique",
        "",
        "## Execution",
        "",
        "```text",
        f"STARTING_MAIN_SHA = {summary['STARTING_MAIN_SHA']}",
        f"FINAL_MAIN_SHA = {summary['FINAL_MAIN_SHA']}",
        f"REMOTE_MAIN_SHA = {summary['REMOTE_MAIN_SHA']}",
        f"LOCAL_REMOTE_MATCH = {str(summary['LOCAL_REMOTE_MATCH']).lower()}",
        f"GIT_STATUS_SHORT = {summary['GIT_STATUS_SHORT'] or 'clean'}",
        "",
        f"TOTAL_WALL_CLOCK_SECONDS = {summary['TOTAL_WALL_CLOCK_SECONDS']}",
        f"EXPERIMENT_WALL_CLOCK_SECONDS = {summary['EXPERIMENT_WALL_CLOCK_SECONDS']}",
        f"CPU_TIME_TOTAL_SECONDS = {summary['CPU_TIME_TOTAL_SECONDS']}",
        f"MAX_WORKERS_USED = {summary['MAX_WORKERS_USED']}",
        f"PEAK_MEMORY_GB = {summary['PEAK_MEMORY_GB']}",
        "",
        f"HAUTEURS_PLANIFIEES = {summary['HAUTEURS_PLANIFIEES']}",
        f"HAUTEURS_TERMINEES = {summary['HAUTEURS_TERMINEES']}",
        f"COMPARAISONS_PLANIFIEES = {summary['COMPARAISONS_PLANIFIEES']}",
        f"COMPARAISONS_TERMINEES = {summary['COMPARAISONS_TERMINEES']}",
        f"COMPARAISONS_RECEVABLES = {summary['COMPARAISONS_RECEVABLES']}",
        f"COMPARAISONS_NON_COMPARABLES = {summary['COMPARAISONS_NON_COMPARABLES']}",
        f"COMPARAISONS_INTERROMPUES = {summary['COMPARAISONS_INTERROMPUES']}",
        "",
        f"DEBUT_COMMUN_CONSERVE = {str(summary['DEBUT_COMMUN_CONSERVE']).lower()}",
        f"DECISION_FINALE = {summary['DECISION_FINALE']}",
        "```",
        "",
        "## Objectif",
        "",
        "Determiner si la presence de membres hors de la ligne critique produit une premiere difference exacte que la constellation comparable placee sur la ligne critique ne produit pas.",
        "",
        "## Hypothese",
        "",
        "A hauteur egale, deux constellations comparables qui different uniquement par la presence ou l'absence de membres hors de la ligne critique ne conservent pas necessairement la meme correspondance avec l'histoire des nombres premiers.",
        "",
        "## Resultats",
        "",
        "Les comparaisons recevables conservent le debut commun. La densite globale n'a pas ete retrouvee depuis les objets existants. La grammaire complete n'est donc pas nommee completement.",
        "",
        "## Comparaisons obligatoires",
        "",
    ]
    for row in required_rows:
        lines.extend([
            "```text",
            f"hauteur = {row['hauteur']}",
            f"placement = ({row['placement_gauche']}, {row['placement_droite']})",
            f"derniere_position_commune = {row['derniere_position_structure_reelle_commune']}",
            f"premiere_difference_ligne_critique = {row['premiere_difference_ligne_critique']}",
            f"premiere_difference_hors_ligne_critique = {row['premiere_difference_hors_ligne_critique']}",
            f"ecart = reel:{row['ecart_reel']} ligne:{row['ecart_ligne_critique']} hors_ligne:{row['ecart_hors_ligne_critique']}",
            f"transition = reel:{row['transition_reelle']} ligne:{row['transition_ligne_critique']} hors_ligne:{row['transition_hors_ligne_critique']}",
            f"pattern = reel:{row['pattern_reel']} ligne:{row['pattern_ligne_critique']} hors_ligne:{row['pattern_hors_ligne_critique']}",
            f"famille = reel:{row['famille_reelle']} ligne:{row['famille_ligne_critique']} hors_ligne:{row['famille_hors_ligne_critique']}",
            f"entree_ou_sortie = reel:{row['entree_ou_sortie_reelle']} ligne:{row['entree_ou_sortie_ligne_critique']} hors_ligne:{row['entree_ou_sortie_hors_ligne_critique']}",
            f"ordre = reel:{row['ordre_reel']['local']} ligne:{row['ordre_ligne_critique']['local']} hors_ligne:{row['ordre_hors_ligne_critique']['local']}",
            f"densite_globale = reel:{row['densite_globale_reelle']} ligne:{row['densite_globale_ligne_critique']} hors_ligne:{row['densite_globale_hors_ligne_critique']}",
            f"grammaire_complete = {row['premiere_difference_grammaire_complete']}",
            f"stabilite = {row.get('stabilite_precisions')}",
            "```",
            "",
        ])
    lines.extend([
        "## Decision",
        "",
        summary["DECISION_FINALE"],
        "",
        "## Conclusion",
        "",
        "Le premier verrou reste ouvert dans le domaine etudie. Les trois autres verrous ne sont pas evalues.",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    start_wall = time.monotonic()
    for name in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
        os.environ[name] = "1"
    starting_sha = git_value("rev-parse", "HEAD")
    if starting_sha != EXPECTED_MAIN_SHA:
        raise SystemExit(f"unexpected main SHA: {starting_sha}")
    primes, census_gaps, zero_manifest = load_inputs()
    baseline_diff = load_verified_baseline_domain()
    baseline_first_index = int(baseline_diff["index"])
    heights = planned_heights()
    calculation_deadline = start_wall + CALCULATION_STOP_SECONDS
    primary_results, primary_runtime = execute_heights(heights, BASE_PRECISION, primes, baseline_first_index, calculation_deadline)
    primary_rows = flatten(primary_results)
    recevable_keys = [precision_key(row) for row in primary_rows if row["statut"] == RECEIVABLE]
    control_heights = sorted({key[0] for key in recevable_keys}, key=lambda item: Decimal(item))
    control_results, control_runtime = execute_heights(control_heights, CONTROL_PRECISION, primes, baseline_first_index, calculation_deadline)
    control_rows_all = [row for row in flatten(control_results) if precision_key(row) in set(recevable_keys)]
    precision_rows = stability_rows([row for row in primary_rows if row["statut"] == RECEIVABLE], control_rows_all)
    optional_rows_all: list[dict[str, Any]] = []
    optional_runtime = {"wall_seconds": 0, "cpu_seconds": 0, "comparisons_interrupted": 0, "height_tasks_completed": 0}
    if primary_runtime["wall_seconds"] < 600 and time.monotonic() < calculation_deadline:
        optional_results, optional_runtime = execute_heights(control_heights, OPTIONAL_PRECISION, primes, baseline_first_index, calculation_deadline)
        optional_rows_all = [row for row in flatten(optional_results) if precision_key(row) in set(recevable_keys)]
        optional_stability = stability_rows([row for row in primary_rows if row["statut"] == RECEIVABLE], optional_rows_all)
        optional_by_key = {precision_key(row): row for row in optional_stability}
        for row in precision_rows:
            other = optional_by_key.get((row["hauteur"], row["placement_gauche"], row["placement_droite"]))
            row["precision_optionnelle"] = OPTIONAL_PRECISION
            row["stable_precision_optionnelle"] = bool(other) and other["stable"]
            row["stable"] = row["stable"] and row["stable_precision_optionnelle"]
    decision = determine_decision(primary_rows, precision_rows)
    if decision not in DECISIONS:
        raise SystemExit(f"unexpected decision: {decision}")
    precision_by_key = {key: row for key, row in zip([(row["hauteur"], row["placement_gauche"], row["placement_droite"]) for row in precision_rows], precision_rows)}
    for row in primary_rows:
        p_row = precision_by_key.get(precision_key(row))
        row["stabilite_precisions"] = p_row["stable"] if p_row else None
    required_rows = [
        row for row in primary_rows
        if row["hauteur"] in REQUIRED_HEIGHTS and (row["placement_gauche"], row["placement_droite"]) in REQUIRED_PLACEMENTS
    ]
    required_rows.sort(key=lambda row: (Decimal(row["hauteur"]), row["placement_gauche"], row["placement_droite"]))
    completed = len(primary_rows)
    planned = 64 * 16
    non_comparable = len([row for row in primary_rows if row["statut"] != RECEIVABLE])
    cpu_total = round(primary_runtime["cpu_seconds"] + control_runtime["cpu_seconds"] + float(optional_runtime["cpu_seconds"]), 6)
    peak_rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_memory_gb = round(peak_rss_kb / (1024 * 1024), 6)
    final_sha = git_value("rev-parse", "HEAD")
    remote_sha = git_value("rev-parse", "origin/main")
    status_short = subprocess.check_output(["git", "status", "--short"], cwd=ROOT, text=True).strip()
    total_wall = round(time.monotonic() - start_wall, 6)
    experiment_wall = round(primary_runtime["wall_seconds"] + control_runtime["wall_seconds"] + float(optional_runtime["wall_seconds"]), 6)
    summary = {
        "STARTING_MAIN_SHA": starting_sha,
        "SEMANTIC_MASTER_COMMIT": SEMANTIC_MASTER_COMMIT,
        "FINAL_MAIN_SHA": final_sha,
        "REMOTE_MAIN_SHA": remote_sha,
        "LOCAL_REMOTE_MATCH": final_sha == remote_sha,
        "GIT_STATUS_SHORT": status_short,
        "TOTAL_WALL_CLOCK_SECONDS": total_wall,
        "EXPERIMENT_WALL_CLOCK_SECONDS": experiment_wall,
        "CPU_TIME_TOTAL_SECONDS": cpu_total,
        "MAX_WORKERS_USED": min(MAX_WORKERS, os.cpu_count() or 1),
        "PEAK_MEMORY_GB": peak_memory_gb,
        "HAUTEURS_PLANIFIEES": len(heights),
        "HAUTEURS_TERMINEES": len({row["hauteur"] for row in primary_rows}),
        "COMPARAISONS_PLANIFIEES": planned,
        "COMPARAISONS_TERMINEES": completed,
        "COMPARAISONS_RECEVABLES": len(primary_rows) - non_comparable,
        "COMPARAISONS_NON_COMPARABLES": non_comparable,
        "COMPARAISONS_INTERROMPUES": primary_runtime["comparisons_interrupted"] + control_runtime["comparisons_interrupted"] + int(optional_runtime["comparisons_interrupted"]),
        "DEBUT_COMMUN_CONSERVE": non_comparable == 0,
        "DECISION_FINALE": decision,
        "BASELINE_LAST_CORRECT_INDEX": baseline_diff["last_correct_index"],
        "BASELINE_LAST_CORRECT_PRIME": baseline_diff["last_correct_prime"],
        "BASELINE_FIRST_DIFFERENT_INDEX": baseline_diff["index"],
        "BASELINE_FIRST_PROPOSED_VALUE": baseline_diff["proposed"],
        "BASELINE_EXPECTED_PRIME": baseline_diff["expected"],
        "HAUTEURS": heights,
        "PLACEMENTS": PLACEMENTS,
        "PRECISIONS_EXECUTEES": [BASE_PRECISION, CONTROL_PRECISION] + ([OPTIONAL_PRECISION] if optional_rows_all else []),
        "REQUIRED_COMPARISONS": [compact_row(row) | {"stabilite_precisions": row.get("stabilite_precisions")} for row in required_rows],
        "data_sha256": {
            "prime_census": sha256_file(PRIME_CENSUS_PATH),
            "zero_manifest": sha256_file(ZERO_MANIFEST_PATH),
            "previous_runner": sha256_file(PREVIOUS_RUNNER),
        },
        "runtime_by_precision": [primary_runtime, control_runtime, optional_runtime],
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "thread_env": {name: os.environ.get(name) for name in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]},
        },
    }
    write_csv(HERE / "constellations_comparees.csv", primary_rows, [
        "precision", "hauteur", "placement_gauche", "placement_droite", "membres_ligne_critique", "membres_hors_ligne_critique",
        "meme_nombre_membres", "memes_hauteurs", "memes_multiplicites", "memes_symetries", "difference_limitee_ligne_critique", "statut",
    ])
    write_csv(HERE / "premieres_differences.csv", [compact_row(row) | {"stabilite_precisions": row.get("stabilite_precisions")} for row in primary_rows], [
        "precision", "hauteur", "placement_gauche", "placement_droite", "statut", "derniere_position_structure_reelle_commune",
        "premiere_position_ou_elles_different", "premiere_difference_ligne_critique", "premiere_difference_hors_ligne_critique",
        "ecart_reel", "ecart_ligne_critique", "ecart_hors_ligne_critique", "transition_reelle", "transition_ligne_critique",
        "transition_hors_ligne_critique", "famille_reelle", "famille_ligne_critique", "famille_hors_ligne_critique",
        "densite_globale_reelle", "densite_globale_ligne_critique", "densite_globale_hors_ligne_critique",
        "premiere_difference_grammaire_complete", "stabilite_precisions",
    ])
    write_json(HERE / "ecarts_transitions_patterns_familles.json", {
        "comparaisons": [
            {
                "hauteur": row["hauteur"],
                "placement": [row["placement_gauche"], row["placement_droite"]],
                "ecart": {"reel": row["ecart_reel"], "ligne_critique": row["ecart_ligne_critique"], "hors_ligne_critique": row["ecart_hors_ligne_critique"]},
                "transition": {"reelle": row["transition_reelle"], "ligne_critique": row["transition_ligne_critique"], "hors_ligne_critique": row["transition_hors_ligne_critique"]},
                "pattern": {"reel": row["pattern_reel"], "ligne_critique": row["pattern_ligne_critique"], "hors_ligne_critique": row["pattern_hors_ligne_critique"]},
                "famille": {"reelle": row["famille_reelle"], "ligne_critique": row["famille_ligne_critique"], "hors_ligne_critique": row["famille_hors_ligne_critique"]},
                "entree_ou_sortie": {"reelle": row["entree_ou_sortie_reelle"], "ligne_critique": row["entree_ou_sortie_ligne_critique"], "hors_ligne_critique": row["entree_ou_sortie_hors_ligne_critique"]},
            }
            for row in primary_rows
        ]
    })
    write_json(HERE / "ordre_et_densite.json", {
        "densite_globale": NOT_RETRIEVED,
        "comparaisons": [
            {
                "hauteur": row["hauteur"],
                "placement": [row["placement_gauche"], row["placement_droite"]],
                "ordre": {"reel": row["ordre_reel"], "ligne_critique": row["ordre_ligne_critique"], "hors_ligne_critique": row["ordre_hors_ligne_critique"]},
                "densite_globale": {"reelle": row["densite_globale_reelle"], "ligne_critique": row["densite_globale_ligne_critique"], "hors_ligne_critique": row["densite_globale_hors_ligne_critique"]},
                "grammaire_complete": row["premiere_difference_grammaire_complete"],
            }
            for row in primary_rows
        ],
    })
    write_csv(HERE / "precision.csv", precision_rows, [
        "hauteur", "placement_gauche", "placement_droite", "precision_initiale", "precision_controle",
        "premiere_difference_ligne_critique_initiale", "premiere_difference_ligne_critique_controle",
        "premiere_difference_hors_ligne_critique_initiale", "premiere_difference_hors_ligne_critique_controle",
        "stable", "precision_optionnelle", "stable_precision_optionnelle",
    ])
    write_json(HERE / "runtime.json", {key: summary[key] for key in [
        "TOTAL_WALL_CLOCK_SECONDS", "EXPERIMENT_WALL_CLOCK_SECONDS", "CPU_TIME_TOTAL_SECONDS", "MAX_WORKERS_USED", "PEAK_MEMORY_GB",
        "COMPARAISONS_TERMINEES", "COMPARAISONS_INTERROMPUES",
    ]} | {"limits": {"TOTAL_MAXIMUM_SECONDS": TOTAL_MAXIMUM_SECONDS, "CALCULATION_STOP_SECONDS": CALCULATION_STOP_SECONDS, "ARTIFACT_TEST_COMMIT_RESERVE_SECONDS": ARTIFACT_TEST_COMMIT_RESERVE_SECONDS, "USER_CONTINUE_STARTED_CALCULATION": USER_CONTINUE_STARTED_CALCULATION}})
    write_json(HERE / "manifest.json", {
        "artefacts": sorted(path.name for path in HERE.iterdir() if path.is_file()),
        "planned_height_count": len(heights),
        "planned_critical_line_constellations": len(heights),
        "planned_off_critical_constellations": len(heights) * len(PLACEMENTS),
        "planned_comparisons": planned,
        "decisions": sorted(DECISIONS),
    })
    write_json(HERE / "summary.json", summary)
    (HERE / "REPORT.md").write_text(report_text(summary, required_rows), encoding="utf-8", newline="\n")
    print(stable_json({
        "COMPARAISONS_TERMINEES": completed,
        "COMPARAISONS_RECEVABLES": summary["COMPARAISONS_RECEVABLES"],
        "COMPARAISONS_INTERROMPUES": summary["COMPARAISONS_INTERROMPUES"],
        "DECISION_FINALE": decision,
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
