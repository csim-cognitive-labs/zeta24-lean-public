from __future__ import annotations

import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parent
E38_RESULTS = ROOT.parent / "five_zero_rank_aligned_tower_20260825" / "results.json"
RESULTS = ROOT / "results.json"
REPORT = ROOT / "REPORT.md"


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for value in range(2, math.isqrt(limit) + 1):
        if sieve[value]:
            count = (limit - value * value) // value + 1
            sieve[value * value : limit + 1 : value] = b"\x00" * count
    return [value for value in range(2, limit + 1) if sieve[value]]


def last_prime_at_or_below(bound: float, primes: list[int]) -> int | None:
    candidates = [prime for prime in primes if prime <= bound]
    return candidates[-1] if candidates else None


def trace_first_floor(trace: dict, primes: list[int]) -> dict:
    floor = trace["floors"][0]
    left_contact = floor["left_contact"]
    right_contact = floor["right_contact"]
    window_left, pivot, window_right = trace["prime_window"]
    left_terminal = last_prime_at_or_below(left_contact, primes)
    right_terminal = last_prime_at_or_below(right_contact, primes)
    new_primes = [
        prime for prime in primes if left_contact < prime <= right_contact
    ]
    vm_terms = floor["von_mangoldt_terms"]
    proper_prime_powers = [
        term["value"] for term in vm_terms if term["exponent"] > 1
    ]
    vm_values = [term["value"] for term in vm_terms]
    vm_increment = sum(term["von_mangoldt_weight"] for term in vm_terms)
    return {
        "zero_rank_one_based": trace["zero_rank_one_based"],
        "gamma": trace["gamma"],
        "prime_window": trace["prime_window"],
        "tower_pivot": pivot,
        "left_contact": left_contact,
        "right_contact": right_contact,
        "left_terminal_prime": left_terminal,
        "right_terminal_prime": right_terminal,
        "new_rational_primes": new_primes,
        "von_mangoldt_values": vm_values,
        "proper_prime_powers": proper_prime_powers,
        "completed_prime_gap": pivot - window_left,
        "left_terminal_equals_window_left": left_terminal == window_left,
        "right_terminal_equals_pivot": right_terminal == pivot,
        "new_prime_equals_pivot": new_primes == [pivot],
        "von_mangoldt_increment_is_pivot_only": (
            vm_values == [pivot]
            and proper_prime_powers == []
            and abs(vm_increment - math.log(pivot)) < 1e-12
        ),
        "right_contact_before_window_right": right_contact < window_right,
    }


def trace_higher_floors(trace: dict, primes: list[int]) -> list[dict]:
    rows = []
    for floor in trace["floors"][1:]:
        terminal = last_prime_at_or_below(floor["right_contact"], primes)
        rows.append(
            {
                "zero_rank_one_based": trace["zero_rank_one_based"],
                "stage": floor["stage"],
                "tower_pivot": trace["pivot"],
                "right_contact": floor["right_contact"],
                "right_terminal_prime": terminal,
                "right_terminal_equals_pivot": terminal == trace["pivot"],
            }
        )
    return rows


def render_report(data: dict) -> str:
    lines = [
        "# E39 — dernier premier de la sommation comparé au pivot de la tour",
        "",
        "## Lecture correcte de la liaison",
        "",
        "La sommation de von Mangoldt reçoit une borne ; elle ne la choisit pas. Son support "
        "contient les puissances de premiers qui ne dépassent pas cette borne. Après séparation "
        "du canal des seuls premiers, le dernier premier inférieur ou égal à la borne est "
        "déterminé.",
        "",
        "E39 fournit comme bornes les contacts de la tour déjà calculés dans E38, sans les "
        "modifier et sans fournir de nouveaux premiers.",
        "",
        "## Premier étage",
        "",
        "| zéro | hauteur | contact gauche | dernier premier gauche | contact droit | "
        "dernier premier droit | pivot de la tour | nouveau premier | écart terminé |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in data["first_floor"]:
        lines.append(
            f'| {row["zero_rank_one_based"]} | {row["gamma"]:.12f} | '
            f'{row["left_contact"]:.12f} | {row["left_terminal_prime"]} | '
            f'{row["right_contact"]:.12f} | {row["right_terminal_prime"]} | '
            f'{row["tower_pivot"]} | {row["new_rational_primes"][0]} | '
            f'{row["completed_prime_gap"]} |'
        )
    summary = data["summary"]
    lines.extend(
        [
            "",
            "## Verdict",
            "",
            f'- dernier premier à gauche égal au premier gauche de la fenêtre : '
            f'{summary["first_floor_left_terminal_matches"]}/5 ;',
            f'- dernier premier à droite égal au pivot : '
            f'{summary["first_floor_right_terminal_matches"]}/5 ;',
            f'- unique nouveau premier égal au pivot : '
            f'{summary["first_floor_new_prime_matches"]}/5 ;',
            f'- contribution von Mangoldt limitée au pivot : '
            f'{summary["first_floor_vm_pivot_only_matches"]}/5 ;',
            f'- écarts terminés par les pivots : {summary["first_floor_prime_gap_sequence"]} ;',
            f'- aux étages supérieurs, dernier premier droit égal au pivot : '
            f'{summary["higher_floor_terminal_matches"]}/'
            f'{summary["higher_floor_case_count"]}.',
            "",
            "La concordance du premier étage est exacte sur les cinq cas gelés. Elle définit "
            "une relation injective finie entre les cinq zéros ordonnés et les cinq pivots. "
            "Elle ne prouve pas encore une fonction indépendante de la hauteur seule, car "
            "E38 a choisi la cellule de contacts après avoir déterminé le pivot par le rang.",
            "",
            "~~~text",
            f'FIRST_FLOOR_LEFT_TERMINAL_PRIME_EQUALS_WINDOW_LEFT = '
            f'{summary["first_floor_left_terminal_matches"]}_OF_5',
            f'FIRST_FLOOR_RIGHT_TERMINAL_PRIME_EQUALS_PIVOT = '
            f'{summary["first_floor_right_terminal_matches"]}_OF_5',
            f'FIRST_FLOOR_NEW_PRIME_EQUALS_PIVOT = '
            f'{summary["first_floor_new_prime_matches"]}_OF_5',
            f'FIRST_FLOOR_VON_MANGOLDT_INCREMENT_IS_PIVOT_ONLY = '
            f'{summary["first_floor_vm_pivot_only_matches"]}_OF_5',
            f'FIRST_FLOOR_PRIME_GAP_SEQUENCE = {summary["first_floor_prime_gap_sequence"]}',
            f'HIGHER_FLOOR_TERMINAL_PRIME_EQUALS_PIVOT_COUNT = '
            f'{summary["higher_floor_terminal_matches"]}_OF_'
            f'{summary["higher_floor_case_count"]}',
            "FINITE_ONE_TO_ONE_ZERO_PIVOT_RELATION = true",
            "INDEPENDENT_HEIGHT_TO_PRIME_FUNCTION_PROVED = false",
            "VON_MANGOLDT_SELECTS_BOUND = false",
            "RIEMANN_HYPOTHESIS_PROVED = false",
            "~~~",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> None:
    e38 = json.loads(E38_RESULTS.read_text(encoding="utf-8"))
    maximum = math.ceil(
        max(
            floor["right_contact"]
            for trace in e38["traces"]
            for floor in trace["floors"]
        )
    )
    primes = primes_upto(maximum + 10)
    first_floor = [trace_first_floor(trace, primes) for trace in e38["traces"]]
    higher_floors = [
        row
        for trace in e38["traces"]
        for row in trace_higher_floors(trace, primes)
    ]
    summary = {
        "first_floor_left_terminal_matches": sum(
            row["left_terminal_equals_window_left"] for row in first_floor
        ),
        "first_floor_right_terminal_matches": sum(
            row["right_terminal_equals_pivot"] for row in first_floor
        ),
        "first_floor_new_prime_matches": sum(
            row["new_prime_equals_pivot"] for row in first_floor
        ),
        "first_floor_vm_pivot_only_matches": sum(
            row["von_mangoldt_increment_is_pivot_only"] for row in first_floor
        ),
        "first_floor_prime_gap_sequence": [
            row["completed_prime_gap"] for row in first_floor
        ],
        "higher_floor_terminal_matches": sum(
            row["right_terminal_equals_pivot"] for row in higher_floors
        ),
        "higher_floor_case_count": len(higher_floors),
        "finite_one_to_one_zero_pivot_relation": (
            len({row["zero_rank_one_based"] for row in first_floor}) == 5
            and len({row["tower_pivot"] for row in first_floor}) == 5
        ),
        "independent_height_to_prime_function_proved": False,
        "von_mangoldt_selects_bound": False,
        "rh_proved": False,
    }
    assert summary["first_floor_left_terminal_matches"] == 5
    assert summary["first_floor_right_terminal_matches"] == 5
    assert summary["first_floor_new_prime_matches"] == 5
    assert summary["first_floor_vm_pivot_only_matches"] == 5
    data = {
        "source": str(E38_RESULTS),
        "first_floor": first_floor,
        "higher_floors": higher_floors,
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
