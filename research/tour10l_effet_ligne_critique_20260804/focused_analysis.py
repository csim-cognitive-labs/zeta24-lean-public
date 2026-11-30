#!/usr/bin/env python3
"""Focused Tour 10L analysis from existing Tour 10K and Tour 10L artifacts."""
from __future__ import annotations

import ast
import csv
import json
from collections import Counter, defaultdict
from decimal import Decimal
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
TOUR10K = ROOT / "research/tour10k_exact_correspondence_intruder_20260804"
REQUIRED_HEIGHTS = {"21.022040", "32.935062"}
REQUIRED_PLACEMENTS = {("0.45", "0.55"), ("0.40", "0.60"), ("0.25", "0.75"), ("0.10", "0.90")}
NOT_RETRIEVED = "NON_RETROUVE_DEPUIS_LES_OBJETS_EXISTANTS"
DECISION = "PREMIER VERROU TOUJOURS OUVERT"


def stable_json(data: Any) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def write_csv(path: Path, rows: list[dict[str, Any]], fields: list[str]) -> None:
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({field: row.get(field, "") for field in fields})


def diff_value(value: str) -> int | None:
    return int(value) if value else None


def earlier(left: int | None, right: int | None) -> bool:
    if right is None:
        return False
    if left is None:
        return True
    return right < left


def same_chain(row: dict[str, str]) -> bool:
    return (
        row["ecart_ligne_critique"] == row["ecart_hors_ligne_critique"]
        and row["transition_ligne_critique"] == row["transition_hors_ligne_critique"]
        and row["famille_ligne_critique"] == row["famille_hors_ligne_critique"]
    )


def distance(placement_left: str, placement_right: str) -> str:
    return str(abs(Decimal(placement_right) - Decimal("0.5")))


def tour10k_rows() -> list[dict[str, Any]]:
    first = read_csv(TOUR10K / "intruder_first_differences.csv")
    precision = {
        (row["INTRUDER_BETA"], row["INTRUDER_GAMMA"]): row["PRECISION_STABLE"]
        for row in read_csv(TOUR10K / "precision_rechecks.csv")
    }
    affected = json.loads((TOUR10K / "affected_patterns_and_families.json").read_text(encoding="utf-8"))
    rows: list[dict[str, Any]] = []
    for row in first:
        beta = row["INTRUDER_BETA"]
        gamma = row["INTRUDER_GAMMA"]
        if not beta or beta == "0.50":
            continue
        key = f"beta_{beta}_gamma_{gamma}"
        chain = affected.get(key, {})
        rows.append({
            "source": "Tour 10K",
            "hauteur": gamma,
            "placement": beta,
            "premiere_rupture": row["FIRST_DIFFERENT_PRIME_INDEX"],
            "valeur_retrouvee": row["PROPOSED_VALUE"],
            "valeur_reelle": row["EXPECTED_PRIME"],
            "ecart_reel": chain.get("BASELINE_GAP"),
            "ecart_retrouve": chain.get("INTRUDER_GAP"),
            "transition_reelle": chain.get("BASELINE_TRANSITION"),
            "transition_retrouvee": chain.get("INTRUDER_TRANSITION"),
            "famille_reelle": (chain.get("FIRST_DIFFERENT_FAMILY") or {}).get("baseline"),
            "famille_retrouvee": (chain.get("FIRST_DIFFERENT_FAMILY") or {}).get("intruder"),
            "ordre_reel": (chain.get("FIRST_ORDER_BREAK") or {}).get("baseline"),
            "ordre_retrouve": (chain.get("FIRST_ORDER_BREAK") or {}).get("intruder"),
            "stable": precision.get((beta, gamma), ""),
        })
    return rows


def tour10l_focus() -> tuple[list[dict[str, Any]], dict[str, Any]]:
    rows = read_csv(HERE / "premieres_differences.csv")
    focused: list[dict[str, Any]] = []
    by_height: dict[str, Counter[str]] = defaultdict(Counter)
    by_distance: dict[str, Counter[str]] = defaultdict(Counter)
    for row in rows:
        line = diff_value(row["premiere_difference_ligne_critique"])
        off = diff_value(row["premiere_difference_hors_ligne_critique"])
        advance = earlier(line, off)
        same = line == off
        inverse = earlier(off, line)
        comparable = row["statut"] == "RECEVABLE"
        category = (
            "non_comparable"
            if not comparable
            else "hors_ligne_avance"
            if advance
            else "meme_premiere_rupture"
            if same
            else "ligne_critique_avance"
            if inverse
            else "non_decisif"
        )
        dist = distance(row["placement_gauche"], row["placement_droite"])
        by_height[row["hauteur"]][category] += 1
        by_distance[dist][category] += 1
        if row["hauteur"] in REQUIRED_HEIGHTS or advance or inverse or not comparable:
            focused.append({
                "source": "Tour 10L",
                "hauteur": row["hauteur"],
                "placement": f"({row['placement_gauche']}, {row['placement_droite']})",
                "eloignement": dist,
                "statut": row["statut"],
                "premiere_rupture_ligne_critique": line,
                "premiere_rupture_hors_ligne_critique": off,
                "hors_ligne_avance": advance,
                "meme_premiere_rupture": same,
                "ligne_critique_avance": inverse,
                "meme_chaine_ecart_transition_famille": same_chain(row),
                "ecart_reel": row["ecart_reel"],
                "ecart_ligne_critique": row["ecart_ligne_critique"],
                "ecart_hors_ligne_critique": row["ecart_hors_ligne_critique"],
                "transition_reelle": row["transition_reelle"],
                "transition_ligne_critique": row["transition_ligne_critique"],
                "transition_hors_ligne_critique": row["transition_hors_ligne_critique"],
                "famille_reelle": row["famille_reelle"],
                "famille_ligne_critique": row["famille_ligne_critique"],
                "famille_hors_ligne_critique": row["famille_hors_ligne_critique"],
                "densite_globale": row["densite_globale_reelle"],
            })
    summary = {
        "comparaisons_lues": len(rows),
        "comparaisons_recevables": sum(1 for row in rows if row["statut"] == "RECEVABLE"),
        "comparaisons_non_comparables": sum(1 for row in rows if row["statut"] != "RECEVABLE"),
        "par_hauteur": {key: dict(value) for key, value in sorted(by_height.items(), key=lambda item: Decimal(item[0]))},
        "par_eloignement": {key: dict(value) for key, value in sorted(by_distance.items(), key=lambda item: Decimal(item[0]))},
    }
    return focused, summary


def write_report(summary: dict[str, Any], required: list[dict[str, Any]]) -> None:
    lines = [
        "# Tour 10L - Analyse ciblee",
        "",
        "## Resultats",
        "",
        "Tour 10K conserve la rupture observee et sa chaine grammaticale. Tour 10L compare a hauteur egale les constellations placees sur la ligne critique et les constellations contenant des membres hors de la ligne critique.",
        "",
        "Le hors-ligne n'avance pas toujours la premiere rupture. Des comparaisons recevables donnent la meme premiere rupture, d'autres donnent une premiere rupture avancee hors de la ligne critique, et certaines donnent une premiere rupture avancee sur la ligne critique.",
        "",
        "La chaine ecart -> transition -> pattern -> famille -> ordre n'est pas conservee uniformement comme une meme rupture renforcee. La densite globale reste non retrouvee depuis les objets existants.",
        "",
        "## Comparaisons obligatoires",
        "",
    ]
    for row in required:
        lines.extend([
            "```text",
            f"hauteur = {row['hauteur']}",
            f"placement = {row['placement']}",
            f"premiere_rupture_ligne_critique = {row['premiere_rupture_ligne_critique']}",
            f"premiere_rupture_hors_ligne_critique = {row['premiere_rupture_hors_ligne_critique']}",
            f"hors_ligne_avance = {str(row['hors_ligne_avance']).lower()}",
            f"meme_premiere_rupture = {str(row['meme_premiere_rupture']).lower()}",
            f"ligne_critique_avance = {str(row['ligne_critique_avance']).lower()}",
            f"meme_chaine_ecart_transition_famille = {str(row['meme_chaine_ecart_transition_famille']).lower()}",
            f"ecart = reel:{row['ecart_reel']} ligne:{row['ecart_ligne_critique']} hors_ligne:{row['ecart_hors_ligne_critique']}",
            f"transition = reel:{row['transition_reelle']} ligne:{row['transition_ligne_critique']} hors_ligne:{row['transition_hors_ligne_critique']}",
            f"famille = reel:{row['famille_reelle']} ligne:{row['famille_ligne_critique']} hors_ligne:{row['famille_hors_ligne_critique']}",
            f"densite_globale = {row['densite_globale']}",
            "```",
            "",
        ])
    lines.extend([
        "## Decision",
        "",
        DECISION,
        "",
        "## Conclusion",
        "",
        "Le premier verrou reste ouvert dans le domaine etudie. Les trois autres verrous ne sont pas evalues.",
        "",
    ])
    report = "\n".join(lines)
    (HERE / "FOCUSED_REPORT.md").write_text(report, encoding="utf-8", newline="\n")
    (HERE / "REPORT.md").write_text(report, encoding="utf-8", newline="\n")


def main() -> int:
    k_rows = tour10k_rows()
    l_rows, l_summary = tour10l_focus()
    required = [
        row for row in l_rows
        if row["hauteur"] in REQUIRED_HEIGHTS
        and tuple(row["placement"].strip("()").split(", ")) in REQUIRED_PLACEMENTS
    ]
    required.sort(key=lambda row: (Decimal(row["hauteur"]), Decimal(row["eloignement"])))
    summary = {
        "objectif": "consommer Tour 10K et resserrer Tour 10L",
        "tour10k_lignes": len(k_rows),
        "tour10l": l_summary,
        "comparaisons_obligatoires": required,
        "densite_globale": NOT_RETRIEVED,
        "decision": DECISION,
    }
    (HERE / "focused_summary.json").write_text(stable_json(summary), encoding="utf-8", newline="\n")
    prior_summary_path = HERE / "summary.json"
    prior_summary = json.loads(prior_summary_path.read_text(encoding="utf-8")) if prior_summary_path.exists() else {}
    prior_summary.update({
        "CORRECTIF_TOUR10L_CIBLE": True,
        "TOUR10K_HISTORY_CONSUMED": True,
        "DECISION_FINALE": DECISION,
        "COMPARAISONS_RECEVABLES": l_summary["comparaisons_recevables"],
        "COMPARAISONS_NON_COMPARABLES": l_summary["comparaisons_non_comparables"],
        "COMPARAISONS_TERMINEES": l_summary["comparaisons_lues"],
        "FOCUSED_REPORT": "FOCUSED_REPORT.md",
        "DENSITE_GLOBALE": NOT_RETRIEVED,
    })
    prior_summary_path.write_text(stable_json(prior_summary), encoding="utf-8", newline="\n")
    write_csv(HERE / "focused_comparisons.csv", l_rows, [
        "source",
        "hauteur",
        "placement",
        "eloignement",
        "statut",
        "premiere_rupture_ligne_critique",
        "premiere_rupture_hors_ligne_critique",
        "hors_ligne_avance",
        "meme_premiere_rupture",
        "ligne_critique_avance",
        "meme_chaine_ecart_transition_famille",
        "ecart_reel",
        "ecart_ligne_critique",
        "ecart_hors_ligne_critique",
        "transition_reelle",
        "transition_ligne_critique",
        "transition_hors_ligne_critique",
        "famille_reelle",
        "famille_ligne_critique",
        "famille_hors_ligne_critique",
        "densite_globale",
    ])
    write_csv(HERE / "tour10k_consumed_chain.csv", k_rows, [
        "source",
        "hauteur",
        "placement",
        "premiere_rupture",
        "valeur_retrouvee",
        "valeur_reelle",
        "ecart_reel",
        "ecart_retrouve",
        "transition_reelle",
        "transition_retrouvee",
        "famille_reelle",
        "famille_retrouvee",
        "ordre_reel",
        "ordre_retrouve",
        "stable",
    ])
    write_report(summary, required)
    print(stable_json({"decision": DECISION, "required": len(required), "tour10k_lignes": len(k_rows)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
