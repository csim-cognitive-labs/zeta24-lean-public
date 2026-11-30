from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp


ROOT = Path(__file__).resolve().parent
E38_RESULTS = ROOT.parent / "five_zero_rank_aligned_tower_20260825" / "results.json"
RESULTS = ROOT / "results.json"
REPORT = ROOT / "REPORT.md"

mp.mp.dps = 80

CANONICAL_GAMMAS = [
    mp.mpf("14.134725141734693790"),
    mp.mpf("21.022039638771554993"),
    mp.mpf("25.010857580145688763"),
    mp.mpf("30.424876125859513210"),
    mp.mpf("32.935061587739189691"),
    mp.mpf("37.586178158825671257"),
    mp.mpf("40.918719012147495187"),
    mp.mpf("43.327073280914999519"),
    mp.mpf("48.005150881167159728"),
    mp.mpf("49.773832477672302182"),
    mp.mpf("52.970321477714460644"),
    mp.mpf("56.446247697063394804"),
    mp.mpf("59.347044002602353080"),
    mp.mpf("60.831778524609809844"),
    mp.mpf("65.112544048081606661"),
]
PIVOTS = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
SYNTHETIC_BETAS = [
    mp.mpf("0.25"),
    mp.mpf("0.40"),
    mp.mpf("0.60"),
    mp.mpf("0.75"),
]


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for value in range(2, int(limit**0.5) + 1):
        if sieve[value]:
            count = (limit - value * value) // value + 1
            sieve[value * value : limit + 1 : value] = b"\x00" * count
    return [value for value in range(2, limit + 1) if sieve[value]]


PRIMES = primes_upto(1000)


def contact(gamma: mp.mpf, beta: mp.mpf, index: int) -> mp.mpf:
    phase = mp.atan2(gamma, beta)
    return mp.exp((phase + index * mp.pi) / gamma)


def inverse_contacts(left: mp.mpf, right: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    gamma = mp.pi / mp.log(right / left)
    phase = mp.fmod(gamma * mp.log(left), mp.pi)
    if phase < 0:
        phase += mp.pi
    beta = gamma / mp.tan(phase)
    return gamma, beta


def solve_gamma_at_contact(prime: int, beta: mp.mpf, contact_index: int) -> mp.mpf:
    target = contact_index * mp.pi

    def equation(gamma: mp.mpf) -> mp.mpf:
        return gamma * mp.log(prime) - mp.atan2(gamma, beta) - target

    left = mp.mpf("1e-40")
    right = max(
        mp.mpf("2"),
        (target + mp.pi / 2) / mp.log(prime) + 2,
    )
    while equation(right) <= 0:
        right *= 2
    for _ in range(400):
        middle = (left + right) / 2
        if equation(middle) <= 0:
            left = middle
        else:
            right = middle
    return (left + right) / 2


def ordinal_inverse() -> list[dict]:
    rows = []
    for pivot, expected_gamma in zip(PIVOTS, CANONICAL_GAMMAS):
        prime_index_zero_based = PRIMES.index(pivot)
        zero_ordinal_one_based = prime_index_zero_based
        zero = mp.zetazero(zero_ordinal_one_based)
        recovered_gamma = mp.im(zero)
        rows.append(
            {
                "pivot": pivot,
                "prime_index_zero_based": prime_index_zero_based,
                "zero_ordinal_one_based": zero_ordinal_one_based,
                "recovered_beta": mp.nstr(mp.re(zero), 40),
                "recovered_gamma": mp.nstr(recovered_gamma, 50),
                "canonical_gamma": mp.nstr(expected_gamma, 50),
                "gamma_error": mp.nstr(abs(recovered_gamma - expected_gamma), 20),
                "within_manifest_tolerance": abs(recovered_gamma - expected_gamma)
                < mp.mpf("1e-15"),
                "uses_prime_rank": True,
                "uses_zeta_solver": True,
            }
        )
    return rows


def contact_pair_inverse(e38: dict) -> tuple[list[dict], list[dict]]:
    central_rows = []
    synthetic_rows = []
    for trace in e38["traces"]:
        floor = trace["floors"][0]
        gamma = mp.mpf(str(trace["gamma"]))
        left = mp.mpf(str(floor["left_contact"]))
        right = mp.mpf(str(floor["right_contact"]))
        recovered_gamma, recovered_beta = inverse_contacts(left, right)
        central_rows.append(
            {
                "zero_rank_one_based": trace["zero_rank_one_based"],
                "gamma": mp.nstr(gamma, 40),
                "recovered_gamma": mp.nstr(recovered_gamma, 40),
                "gamma_error": mp.nstr(abs(recovered_gamma - gamma), 20),
                "recovered_beta": mp.nstr(recovered_beta, 40),
                "beta_error": mp.nstr(abs(recovered_beta - mp.mpf("0.5")), 20),
            }
        )
        index = floor["contact_index"]
        for beta in SYNTHETIC_BETAS:
            synthetic_left = contact(gamma, beta, index)
            synthetic_right = contact(gamma, beta, index + 1)
            inverse_gamma, inverse_beta = inverse_contacts(
                synthetic_left, synthetic_right
            )
            synthetic_rows.append(
                {
                    "zero_rank_one_based": trace["zero_rank_one_based"],
                    "source_beta": mp.nstr(beta, 10),
                    "gamma_error": mp.nstr(abs(inverse_gamma - gamma), 20),
                    "beta_error": mp.nstr(abs(inverse_beta - beta), 20),
                }
            )
    return central_rows, synthetic_rows


def prime_cell_intervals(e38: dict) -> list[dict]:
    rows = []
    beta = mp.mpf("0.5")
    for trace in e38["traces"]:
        prime = trace["pivot"]
        index = trace["floors"][0]["contact_index"]
        actual_gamma = mp.mpf(str(trace["gamma"]))
        lower_gamma = solve_gamma_at_contact(prime, beta, index)
        upper_gamma = solve_gamma_at_contact(prime, beta, index + 1)
        interval_low = min(lower_gamma, upper_gamma)
        interval_high = max(lower_gamma, upper_gamma)
        rows.append(
            {
                "prime": prime,
                "cell_index": index,
                "actual_gamma": mp.nstr(actual_gamma, 40),
                "admissible_gamma_low": mp.nstr(interval_low, 40),
                "admissible_gamma_high": mp.nstr(interval_high, 40),
                "interval_width": mp.nstr(interval_high - interval_low, 30),
                "actual_gamma_strictly_inside": interval_low
                < actual_gamma
                < interval_high,
                "unique_gamma": False,
            }
        )
    return rows


def render_report(data: dict) -> str:
    summary = data["summary"]
    lines = [
        "# E41 — certification typée de l’inverse premier–zéro",
        "",
        "## A. Premier vers ordinal, puis solveur de zêta",
        "",
        "| pivot | rang premier interne | ordinal du zéro | erreur sur la hauteur |",
        "|---:|---:|---:|---:|",
    ]
    for row in data["ordinal_inverse"]:
        lines.append(
            f'| {row["pivot"]} | {row["prime_index_zero_based"]} | '
            f'{row["zero_ordinal_one_based"]} | {row["gamma_error"]} |'
        )
    lines.extend(
        [
            "",
            "Les quinze hauteurs sont récupérées dans la tolérance du manifeste. Cette "
            "procédure utilise explicitement le rang du premier et un solveur de zêta.",
            "",
            "## B. Deux contacts vers hauteur et partie réelle",
            "",
            "| zéro | erreur hauteur | partie réelle reconstruite | erreur partie réelle |",
            "|---:|---:|---:|---:|",
        ]
    )
    for row in data["contact_pair_inverse"]:
        lines.append(
            f'| {row["zero_rank_one_based"]} | {row["gamma_error"]} | '
            f'{row["recovered_beta"]} | {row["beta_error"]} |'
        )
    lines.extend(
        [
            "",
            "La paire complète de contacts est algébriquement inversible. Le même contrôle "
            "réussit sur les vingt paires synthétiques.",
            "",
            "## C. Premier, indice et partie réelle",
            "",
            "| premier | indice | largeur de l’intervalle de hauteurs | hauteur réelle intérieure |",
            "|---:|---:|---:|---|",
        ]
    )
    for row in data["prime_cell_intervals"]:
        lines.append(
            f'| {row["prime"]} | {row["cell_index"]} | {row["interval_width"]} | '
            f'{row["actual_gamma_strictly_inside"]} |'
        )
    lines.extend(
        [
            "",
            "Même avec l’indice de cellule et la partie réelle fournis, la condition que le "
            "premier appartienne à la cellule laisse un intervalle continu de hauteurs.",
            "",
            "## Verdict",
            "",
            "~~~text",
            "PRIME_RANK_TO_ZERO_ORDINAL_INVERTIBLE = true",
            f'PRIME_RANK_PLUS_ZETA_SOLVER_RECOVERS_FIRST_15 = '
            f'{summary["ordinal_recovery_count"]}_OF_15',
            "PRIME_VALUE_ALONE_RECOVERS_GAMMA = false",
            f'CONTACT_PAIR_RECOVERS_GAMMA = '
            f'{summary["central_contact_gamma_recovery_count"]}_OF_5',
            f'CONTACT_PAIR_RECOVERS_BETA = '
            f'{summary["central_contact_beta_recovery_count"]}_OF_5',
            f'SYNTHETIC_CONTACT_PAIR_RECOVERY = '
            f'{summary["synthetic_contact_recovery_count"]}_OF_20',
            "PRIME_PLUS_CELL_INDEX_PLUS_BETA_RECOVERS_UNIQUE_GAMMA = false",
            "ARBITRARY_ZERO_GENERATION_FROM_PRIMES_PROVED = false",
            "RIEMANN_HYPOTHESIS_PROVED = false",
            "~~~",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> None:
    e38 = json.loads(E38_RESULTS.read_text(encoding="utf-8"))
    ordinal_rows = ordinal_inverse()
    central_rows, synthetic_rows = contact_pair_inverse(e38)
    interval_rows = prime_cell_intervals(e38)
    summary = {
        "ordinal_recovery_count": sum(
            row["within_manifest_tolerance"] for row in ordinal_rows
        ),
        "central_contact_gamma_recovery_count": sum(
            mp.mpf(row["gamma_error"]) < mp.mpf("1e-12") for row in central_rows
        ),
        "central_contact_beta_recovery_count": sum(
            mp.mpf(row["beta_error"]) < mp.mpf("1e-10") for row in central_rows
        ),
        "synthetic_contact_recovery_count": sum(
            mp.mpf(row["gamma_error"]) < mp.mpf("1e-60")
            and mp.mpf(row["beta_error"]) < mp.mpf("1e-60")
            for row in synthetic_rows
        ),
        "prime_cell_interval_count": len(interval_rows),
        "actual_gammas_inside_intervals": sum(
            row["actual_gamma_strictly_inside"] for row in interval_rows
        ),
        "prime_rank_to_zero_ordinal_invertible": True,
        "prime_value_alone_recovers_gamma": False,
        "contact_pair_recovers_gamma_beta": True,
        "prime_plus_cell_index_plus_beta_recovers_unique_gamma": False,
        "arbitrary_zero_generation_from_primes_proved": False,
        "rh_proved": False,
    }
    assert summary["ordinal_recovery_count"] == 15
    assert summary["central_contact_gamma_recovery_count"] == 5
    assert summary["central_contact_beta_recovery_count"] == 5
    assert summary["synthetic_contact_recovery_count"] == 20
    assert summary["actual_gammas_inside_intervals"] == 5
    data = {
        "protocol": {
            "precision_decimal_digits": mp.mp.dps,
            "pivots": PIVOTS,
            "uses_zeta_solver_in_ordinal_inverse": True,
            "prime_value_only_inverse": False,
        },
        "ordinal_inverse": ordinal_rows,
        "contact_pair_inverse": central_rows,
        "synthetic_contact_pair_inverse": synthetic_rows,
        "prime_cell_intervals": interval_rows,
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
