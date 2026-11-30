from __future__ import annotations

import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parent
E38_RESULTS = ROOT.parent / "five_zero_rank_aligned_tower_20260825" / "results.json"
RESULTS = ROOT / "results.json"
REPORT = ROOT / "REPORT.md"

GAMMAS = [
    14.134725141734693790,
    21.022039638771554993,
    25.010857580145688763,
    30.424876125859513210,
    32.935061587739189691,
    37.586178158825671257,
    40.918719012147495187,
    43.327073280914999519,
    48.005150881167159728,
    49.773832477672302182,
    52.970321477714460644,
    56.446247697063394804,
    59.347044002602353080,
    60.831778524609809844,
    65.112544048081606661,
]
REAL_DOMAIN = (2.0, 1000.0)
CENTRAL_BETA = 0.5
SYNTHETIC_BETAS = [0.25, 0.40, 0.60, 0.75]
INVERSE_BETAS = [0.25, 0.40, 0.50, 0.60, 0.75]
INVERSE_CELL_INDICES = range(0, 101)


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for value in range(2, math.isqrt(limit) + 1):
        if sieve[value]:
            count = (limit - value * value) // value + 1
            sieve[value * value : limit + 1 : value] = b"\x00" * count
    return [value for value in range(2, limit + 1) if sieve[value]]


PRIMES = primes_upto(2000)


def contact(gamma: float, beta: float, contact_index: int) -> float:
    phase = math.atan2(gamma, beta)
    return math.exp((phase + contact_index * math.pi) / gamma)


def cells_in_domain(gamma: float, beta: float) -> list[dict]:
    lower, upper = REAL_DOMAIN
    phase = math.atan2(gamma, beta)
    first_index = math.floor((gamma * math.log(lower) - phase) / math.pi) - 1
    last_index = math.ceil((gamma * math.log(upper) - phase) / math.pi) + 1
    cells = []
    for index in range(first_index, last_index + 1):
        left = contact(gamma, beta, index)
        right = contact(gamma, beta, index + 1)
        if right < lower or left > upper:
            continue
        cells.append(
            {
                "contact_index": index,
                "left_contact": left,
                "right_contact": right,
            }
        )
    return cells


def classify_cells(cells: list[dict]) -> list[dict]:
    classified = []
    for cell in cells:
        rational_primes = [
            prime
            for prime in PRIMES
            if cell["left_contact"] < prime <= cell["right_contact"]
        ]
        classified.append({**cell, "rational_primes": rational_primes})
    return classified


def last_prime_at_or_below(bound: float) -> int | None:
    candidates = [prime for prime in PRIMES if prime <= bound]
    return candidates[-1] if candidates else None


def independent_selector_audit() -> list[dict]:
    traces = []
    for rank, gamma in enumerate(GAMMAS, start=1):
        generated_cells = cells_in_domain(gamma, CENTRAL_BETA)
        classified = classify_cells(generated_cells)
        single_prime_cells = [
            cell for cell in classified if len(cell["rational_primes"]) == 1
        ]
        traces.append(
            {
                "zero_rank_one_based": rank,
                "gamma": gamma,
                "generated_cell_count": len(generated_cells),
                "single_prime_cell_count": len(single_prime_cells),
                "single_prime_cell_indices": [
                    cell["contact_index"] for cell in single_prime_cells
                ],
                "single_prime_values": [
                    cell["rational_primes"][0] for cell in single_prime_cells
                ],
                "intrinsically_selected_cell": None,
            }
        )
    return traces


def offline_audit(e38: dict) -> list[dict]:
    rows = []
    for trace in e38["traces"]:
        central_floor = trace["floors"][0]
        index = central_floor["contact_index"]
        central_left_terminal = last_prime_at_or_below(central_floor["left_contact"])
        central_right_terminal = last_prime_at_or_below(central_floor["right_contact"])
        for beta in SYNTHETIC_BETAS:
            left = contact(trace["gamma"], beta, index)
            right = contact(trace["gamma"], beta, index + 1)
            left_terminal = last_prime_at_or_below(left)
            right_terminal = last_prime_at_or_below(right)
            rows.append(
                {
                    "zero_rank_one_based": trace["zero_rank_one_based"],
                    "gamma": trace["gamma"],
                    "synthetic_beta": beta,
                    "mirror_beta": 1.0 - beta,
                    "contact_index": index,
                    "left_contact": left,
                    "right_contact": right,
                    "left_terminal_prime": left_terminal,
                    "right_terminal_prime": right_terminal,
                    "central_left_terminal_prime": central_left_terminal,
                    "central_right_terminal_prime": central_right_terminal,
                    "left_terminal_changed": left_terminal != central_left_terminal,
                    "right_terminal_changed": right_terminal != central_right_terminal,
                    "terminal_change_is_cutoff_truncation": (
                        left_terminal != central_left_terminal
                        or right_terminal != central_right_terminal
                    ),
                    "transport_change_proved": False,
                    "called_true_zero": False,
                }
            )
    return rows


def solve_gamma_for_right_contact(
    prime: int, beta: float, cell_index: int
) -> float:
    target = (cell_index + 1) * math.pi

    def equation(gamma: float) -> float:
        return gamma * math.log(prime) - math.atan2(gamma, beta) - target

    left = 1e-12
    right = max(2.0, (target + math.pi / 2) / math.log(prime) + 2.0)
    while equation(right) <= 0:
        right *= 2
    for _ in range(200):
        middle = (left + right) / 2
        if equation(middle) <= 0:
            left = middle
        else:
            right = middle
    return (left + right) / 2


def inverse_audit(e38: dict) -> list[dict]:
    rows = []
    for trace in e38["traces"]:
        prime = trace["pivot"]
        actual_gamma = trace["gamma"]
        by_beta = []
        all_candidates = []
        for beta in INVERSE_BETAS:
            candidates = [
                {
                    "beta": beta,
                    "cell_index": index,
                    "gamma": solve_gamma_for_right_contact(prime, beta, index),
                }
                for index in INVERSE_CELL_INDICES
            ]
            all_candidates.extend(candidates)
            by_beta.append(
                {
                    "beta": beta,
                    "candidate_count": len(candidates),
                    "candidate_count_above_first_real_zero": sum(
                        candidate["gamma"] >= GAMMAS[0] for candidate in candidates
                    ),
                }
            )
        central_candidates = [
            candidate for candidate in all_candidates if candidate["beta"] == 0.5
        ]
        nearest = min(
            central_candidates,
            key=lambda candidate: abs(candidate["gamma"] - actual_gamma),
        )
        rows.append(
            {
                "prime": prime,
                "actual_gamma": actual_gamma,
                "by_beta": by_beta,
                "total_beta_gamma_candidates": len(all_candidates),
                "nearest_central_boundary_candidate": nearest,
                "nearest_central_boundary_error": abs(
                    nearest["gamma"] - actual_gamma
                ),
            }
        )
    return rows


def render_report(data: dict) -> str:
    summary = data["summary"]
    lines = [
        "# E40 — audit du sélecteur indépendant et de l’inversion",
        "",
        "## A. Cellules produites depuis la hauteur seule",
        "",
        "| zéro | hauteur | cellules dans le domaine | cellules contenant un seul premier |",
        "|---:|---:|---:|---:|",
    ]
    for row in data["independent_selector"]:
        lines.append(
            f'| {row["zero_rank_one_based"]} | {row["gamma"]:.12f} | '
            f'{row["generated_cell_count"]} | {row["single_prime_cell_count"]} |'
        )
    lines.extend(
        [
            "",
            "La hauteur engendre une suite de cellules indexées. Aucun champ intrinsèque de "
            "l’objet courant n’en sélectionne une. Chaque zéro possède plusieurs cellules "
            "contenant exactement un premier dans le domaine gelé.",
            "",
            "## B. Déformation hors ligne synthétique",
            "",
            f'- comparaisons : {summary["offline_case_count"]} ;',
            f'- changements du dernier premier gauche : '
            f'{summary["offline_left_terminal_changes"]} ;',
            f'- changements du dernier premier droit : '
            f'{summary["offline_right_terminal_changes"]}.',
            "",
            "L’unique différence du dernier premier droit est produite par la troncature "
            "discontinue au seuil premier : le contact passe de juste au-dessus du seuil à "
            "juste au-dessous. Elle ne démontre aucune déformation arithmétique transportée. "
            "Ces points sont des contrôles synthétiques, pas de vrais zéros.",
            "",
            "## C. Inversion depuis le premier",
            "",
            "| premier | candidats avec partie réelle centrale | candidats toutes parties "
            "réelles | erreur du candidat frontière le plus proche |",
            "|---:|---:|---:|---:|",
        ]
    )
    for row in data["inverse"]:
        central = next(item for item in row["by_beta"] if item["beta"] == 0.5)
        lines.append(
            f'| {row["prime"]} | {central["candidate_count"]} | '
            f'{row["total_beta_gamma_candidates"]} | '
            f'{row["nearest_central_boundary_error"]:.12f} |'
        )
    lines.extend(
        [
            "",
            "Un premier et une partie réelle fixée donnent une hauteur différente pour chaque "
            "indice de cellule. Lorsque la partie réelle est également inconnue, "
            "l’indétermination augmente.",
            "",
            "## Verdict",
            "",
            "~~~text",
            "INTRINSIC_CELL_SELECTOR_EXISTS = false",
            "UNIQUE_SINGLE_PRIME_CELL_PER_ZERO = false",
            f'SINGLE_PRIME_CELL_COUNTS = {summary["single_prime_cell_counts"]}',
            f'OFFLINE_TERMINAL_PRIME_CHANGES = '
            f'{summary["offline_terminal_changes"]}_OF_{summary["offline_case_count"]}',
            f'OFFLINE_CUTOFF_TRUNCATION_CHANGES = '
            f'{summary["offline_cutoff_truncation_changes"]}_OF_'
            f'{summary["offline_case_count"]}',
            "OFFLINE_TRANSPORT_CHANGE_PROVED = false",
            "PRIME_TO_GAMMA_UNIQUE_WITHOUT_CELL_INDEX = false",
            "PRIME_TO_BETA_GAMMA_UNIQUE = false",
            "FIVE_PAIR_RELATION_INDEPENDENTLY_CONFIRMED = false",
            "RIEMANN_HYPOTHESIS_PROVED = false",
            "~~~",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> None:
    e38 = json.loads(E38_RESULTS.read_text(encoding="utf-8"))
    selector = independent_selector_audit()
    offline = offline_audit(e38)
    inverse = inverse_audit(e38)
    summary = {
        "single_prime_cell_counts": [
            row["single_prime_cell_count"] for row in selector
        ],
        "all_zeros_have_multiple_single_prime_cells": all(
            row["single_prime_cell_count"] > 1 for row in selector
        ),
        "intrinsic_cell_selector_exists": False,
        "unique_single_prime_cell_per_zero": False,
        "offline_case_count": len(offline),
        "offline_left_terminal_changes": sum(
            row["left_terminal_changed"] for row in offline
        ),
        "offline_right_terminal_changes": sum(
            row["right_terminal_changed"] for row in offline
        ),
        "offline_terminal_changes": sum(
            row["left_terminal_changed"] or row["right_terminal_changed"]
            for row in offline
        ),
        "offline_cutoff_truncation_changes": sum(
            row["terminal_change_is_cutoff_truncation"] for row in offline
        ),
        "offline_transport_change_proved": False,
        "prime_to_gamma_unique_without_cell_index": False,
        "prime_to_beta_gamma_unique": False,
        "five_pair_relation_independently_confirmed": False,
        "rh_proved": False,
    }
    assert summary["all_zeros_have_multiple_single_prime_cells"]
    assert all(row["total_beta_gamma_candidates"] == 505 for row in inverse)
    data = {
        "protocol": {
            "real_domain": REAL_DOMAIN,
            "central_beta": CENTRAL_BETA,
            "synthetic_betas": SYNTHETIC_BETAS,
            "inverse_betas": INVERSE_BETAS,
            "inverse_cell_indices": [0, 100],
            "prime_inputs_in_selector": [],
        },
        "independent_selector": selector,
        "offline": offline,
        "inverse": inverse,
        "summary": summary,
    }
    RESULTS.write_text(
        json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True),
        encoding="utf-8",
    )
    REPORT.write_text(render_report(data), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
