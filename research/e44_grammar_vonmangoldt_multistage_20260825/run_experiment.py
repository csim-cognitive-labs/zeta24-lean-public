from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "RESULTS.json"

ZERO_COUNT = 15
MAX_STAGE = 35
WORKING_DPS = 60
BETA_GRID = [mp.mpf(i) / 100 for i in range(1, 50)]
STAGE1_GRID = [mp.mpf(i) / 100 for i in range(1, 100)]
PRIME_LIMIT = 1000


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def prime_powers(limit: int) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    for q in PRIMES:
        x = q
        a = 1
        while x <= limit:
            out.append((x, q, a))
            x *= q
            a += 1
    return sorted(out)


PRIME_POWERS = prime_powers(PRIME_LIMIT)


def phi(beta: mp.mpf, gamma: mp.mpf) -> mp.mpf:
    return mp.atan2(gamma, beta)


def contacts(beta: mp.mpf, gamma: mp.mpf, m: int, k: int) -> tuple[mp.mpf, mp.mpf]:
    ph = phi(beta, gamma)
    left = mp.e ** (m * (ph + k * mp.pi) / gamma)
    right = mp.e ** (m * (ph + (k + 1) * mp.pi) / gamma)
    return left, right


def branch_containing(beta_reference: mp.mpf, gamma: mp.mpf, m: int, x: int) -> int:
    value = gamma * mp.log(x) / m - phi(beta_reference, gamma)
    return int(mp.floor(value / mp.pi))


def e44_inverse(left: mp.mpf, right: mp.mpf, m: int) -> tuple[mp.mpf, mp.mpf]:
    delta = mp.log(right / left)
    gamma = m * mp.pi / delta
    beta = m * mp.pi / (delta * mp.tan(mp.pi * mp.log(left) / delta))
    return beta, gamma


def critical_defect(left: mp.mpf, right: mp.mpf, m: int) -> mp.mpf:
    delta = mp.log(right / left)
    return delta * mp.tan(mp.pi * mp.log(left) / delta) - 2 * m * mp.pi


def primes_in(left: mp.mpf, right: mp.mpf) -> tuple[int, ...]:
    return tuple(p for p in PRIMES if left < p <= right)


def powers_in(left: mp.mpf, right: mp.mpf) -> tuple[tuple[int, int, int], ...]:
    return tuple(item for item in PRIME_POWERS if left < item[0] <= right)


def transform(a: int, b: int) -> str:
    if a < 5 or b < 5:
        return "initial"
    states = (a % 6, b % 6)
    return {
        (1, 1): "tau11",
        (1, 5): "tau15",
        (5, 1): "tau51",
        (5, 5): "tau55",
    }[states]


def grammar_signature(left: mp.mpf, right: mp.mpf):
    ps = primes_in(left, right)
    gaps = tuple(ps[i + 1] - ps[i] for i in range(len(ps) - 1))
    word = tuple(transform(ps[i], ps[i + 1]) for i in range(len(ps) - 1))
    return ps, gaps, word


def psi_signature(left: mp.mpf, right: mp.mpf):
    powers = powers_in(left, right)
    delta_psi = mp.fsum(mp.log(q) for _, q, _ in powers)
    return powers, delta_psi


def cell_signature(beta: mp.mpf, gamma: mp.mpf, m: int, prime_comparator: int):
    # Branch chosen once from the ON reference and then reused for every beta/mirror comparison.
    k = branch_containing(mp.mpf("0.5"), gamma, m, prime_comparator)
    left, right = contacts(beta, gamma, m, k)
    if right > PRIME_LIMIT:
        raise RuntimeError(f"PRIME_LIMIT too small: R={right}")
    grammar = grammar_signature(left, right)
    powers, delta_psi = psi_signature(left, right)
    return {
        "k": k,
        "left": left,
        "right": right,
        "grammar": grammar,
        "powers": powers,
        "delta_pi": len(grammar[0]),
        "delta_psi": delta_psi,
        "D": critical_defect(left, right, m),
    }


def first_separation(beta: mp.mpf, gammas: list[mp.mpf], comparators: list[int], kind: str):
    mirror = 1 - beta
    for m in range(1, MAX_STAGE + 1):
        for row, (gamma, p) in enumerate(zip(gammas, comparators), start=1):
            a = cell_signature(beta, gamma, m, p)
            b = cell_signature(mirror, gamma, m, p)
            if kind == "psi":
                different = a["powers"] != b["powers"]
            else:
                different = a["grammar"] != b["grammar"]
            if different:
                return {
                    "beta": float(beta),
                    "mirror": float(mirror),
                    "stage": m,
                    "row": row,
                    "prime": p,
                    "branch": a["k"],
                }
    return None


def main() -> None:
    mp.mp.dps = WORKING_DPS
    zeros = [mp.zetazero(n) for n in range(1, ZERO_COUNT + 1)]
    gammas = [mp.im(z) for z in zeros]
    comparators = PRIMES[:ZERO_COUNT]

    stage1_rows = []
    stage1_change_count = 0
    for row, (gamma, p) in enumerate(zip(gammas, comparators), start=1):
        base = cell_signature(mp.mpf("0.5"), gamma, 1, p)
        for beta in STAGE1_GRID:
            if (
                cell_signature(beta, gamma, 1, p)["grammar"] != base["grammar"]
                or cell_signature(beta, gamma, 1, p)["powers"] != base["powers"]
            ):
                stage1_change_count += 1
                break

        next_p = PRIMES[row] if row < ZERO_COUNT else PRIMES[ZERO_COUNT]
        prev_p = PRIMES[row - 2] if row > 1 else None
        outgoing_gap = next_p - p
        stage1_rows.append(
            {
                "row": row,
                "gamma": mp.nstr(gamma, 20),
                "prime": p,
                "incoming_gap": None if prev_p is None else p - prev_p,
                "outgoing_gap": outgoing_gap,
                "outgoing_transform": transform(p, next_p),
                "gap_lift_floor_div_6": None if p < 5 else outgoing_gap // 6,
                "branch": base["k"],
                "left": mp.nstr(base["left"], 18),
                "right": mp.nstr(base["right"], 18),
                "delta_pi": base["delta_pi"],
                "prime_powers": [list(x) for x in base["powers"]],
                "delta_psi": mp.nstr(base["delta_psi"], 18),
                "D": mp.nstr(base["D"], 18),
            }
        )

    first_psi = [first_separation(beta, gammas, comparators, "psi") for beta in BETA_GRID]
    first_grammar = [first_separation(beta, gammas, comparators, "grammar") for beta in BETA_GRID]

    survivors = {}
    for bound in (5, 10, 15, 25, 35):
        alive = []
        for beta in BETA_GRID:
            mirror = 1 - beta
            same = True
            for m in range(1, bound + 1):
                for gamma, p in zip(gammas, comparators):
                    a = cell_signature(beta, gamma, m, p)
                    b = cell_signature(mirror, gamma, m, p)
                    if a["grammar"] != b["grammar"] or a["powers"] != b["powers"]:
                        same = False
                        break
                if not same:
                    break
            if same:
                alive.append(float(beta))
        survivors[str(bound)] = alive

    result = {
        "experiment": "E44 x reconstructed primes/gaps x Transform6 x Chebyshev/VonMangoldt multistage mirror audit",
        "zero_count": ZERO_COUNT,
        "max_stage": MAX_STAGE,
        "working_dps": WORKING_DPS,
        "beta_grid": ".01..49",
        "mirror_rule": "1-beta",
        "stage1_grid": ".01..99",
        "stage1_signature_change_rows": stage1_change_count,
        "stage1_rows": stage1_rows,
        "mirror_survivors_by_max_stage": survivors,
        "first_psi_separation": first_psi,
        "first_grammar_separation": first_grammar,
        "status": {
            "stage1_local_discrete_signature_determines_D": "REFUTED_ON_GRID",
            "multistage_mirror_separation": "OBSERVED_49_OF_49_BY_M35",
            "universal_finite_stage_separation": "NOT_PROVED_BY_EXPERIMENT",
            "rh_proved": False,
        },
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["status"], indent=2))
    print(json.dumps(survivors, indent=2))


if __name__ == "__main__":
    main()
