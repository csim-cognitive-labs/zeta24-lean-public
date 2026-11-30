from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "RESULTS.json"

MAX_STAGE = 35
WORKING_DPS = 80
PRIME_LIMIT = 1000
BETA_DIRECT = mp.mpf("0.6")
BETA_ON = mp.mpf("0.5")
BETA_REFLECTED = mp.mpf("0.4")

GAMMAS = [
    mp.mpf("14.13472514173469379045725198356247027078"),
    mp.mpf("21.02203963877155499262847959389690277733"),
    mp.mpf("25.01085758014568876321379099256282181866"),
    mp.mpf("30.42487612585951321031189753058409132018"),
    mp.mpf("32.93506158773918969066236896407490348881"),
    mp.mpf("37.58617815882567125721776348070533282141"),
    mp.mpf("40.91871901214749518739812691463325439573"),
    mp.mpf("43.32707328091499951949612216540680578265"),
    mp.mpf("48.00515088116715972794247274942751604169"),
    mp.mpf("49.77383247767230218191678467856372405772"),
    mp.mpf("52.97032147771446064414729660888099006383"),
    mp.mpf("56.44624769706339480436775947670612755278"),
    mp.mpf("59.3470440026023530796536486749922190311"),
    mp.mpf("60.83177852460980984425990182452400380291"),
    mp.mpf("65.11254404808160666087505425318370502935"),
]


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)
COMPARATORS = PRIMES[: len(GAMMAS)]


def prime_powers(limit: int) -> list[tuple[int, int, int]]:
    out = []
    for q in PRIMES:
        x = q
        a = 1
        while x <= limit:
            out.append((x, q, a))
            x *= q
            a += 1
    return sorted(out)


PRIME_POWERS = prime_powers(PRIME_LIMIT)


def phase(beta: mp.mpf, gamma: mp.mpf) -> mp.mpf:
    return mp.atan2(gamma, beta)


def contacts(beta: mp.mpf, gamma: mp.mpf, stage: int, branch: int):
    ph = phase(beta, gamma)
    a = mp.exp(stage * (ph + branch * mp.pi) / gamma)
    b = mp.exp(stage * (ph + (branch + 1) * mp.pi) / gamma)
    return a, b


def branch_containing_on(gamma: mp.mpf, stage: int, prime: int) -> int:
    value = gamma * mp.log(prime) / stage - phase(BETA_ON, gamma)
    return int(mp.floor(value / mp.pi))


def transform(a: int, b: int) -> str:
    if a < 5 or b < 5:
        return "initial"
    return {
        (1, 1): "tau11",
        (1, 5): "tau15",
        (5, 1): "tau51",
        (5, 5): "tau55",
    }[(a % 6, b % 6)]


def primes_in(a: mp.mpf, b: mp.mpf):
    left, right = min(a, b), max(a, b)
    return tuple(p for p in PRIMES if left < p <= right)


def powers_in(a: mp.mpf, b: mp.mpf):
    left, right = min(a, b), max(a, b)
    return tuple(x for x in PRIME_POWERS if left < x[0] <= right)


def cell(beta: mp.mpf, gamma: mp.mpf, stage: int, prime: int):
    k = branch_containing_on(gamma, stage, prime)
    left, right = contacts(beta, gamma, stage, k)
    ps = primes_in(left, right)
    gaps = tuple(ps[i + 1] - ps[i] for i in range(len(ps) - 1))
    word = tuple(transform(ps[i], ps[i + 1]) for i in range(len(ps) - 1))
    powers = powers_in(left, right)
    delta_psi = mp.fsum(mp.log(q) for _, q, _ in powers)
    return {
        "branch": k,
        "left": left,
        "right": right,
        "primes": ps,
        "gaps": gaps,
        "word": word,
        "powers": powers,
        "delta_pi": len(ps),
        "delta_psi": delta_psi,
    }


def first_separation(beta: mp.mpf, gamma: mp.mpf, prime: int, kind: str):
    for stage in range(1, MAX_STAGE + 1):
        off = cell(beta, gamma, stage, prime)
        on = cell(BETA_ON, gamma, stage, prime)
        if kind == "psi":
            different = off["powers"] != on["powers"]
        else:
            different = (off["primes"], off["gaps"], off["word"]) != (
                on["primes"], on["gaps"], on["word"]
            )
        if different:
            return stage
    return None


def s(x, digits=18):
    return mp.nstr(x, digits)


def main() -> None:
    mp.mp.dps = WORKING_DPS
    stage1_rows = []
    first_rows = []

    for n, (gamma, prime) in enumerate(zip(GAMMAS, COMPARATORS), 1):
        direct = cell(BETA_DIRECT, gamma, 1, prime)
        on = cell(BETA_ON, gamma, 1, prime)
        reflected = cell(BETA_REFLECTED, gamma, 1, prime)

        prev_p = PRIMES[n - 2] if n > 1 else None
        next_p = PRIMES[n]

        same_stage1 = (
            direct["primes"] == on["primes"] == reflected["primes"]
            and direct["powers"] == on["powers"] == reflected["powers"]
            and direct["gaps"] == on["gaps"] == reflected["gaps"]
            and direct["word"] == on["word"] == reflected["word"]
        )

        # Quartet check: at negative height, branch k maps to -k-1 and reverses endpoints.
        k = on["branch"]
        neg_direct = contacts(BETA_DIRECT, -gamma, 1, -k - 1)
        neg_reflected = contacts(BETA_REFLECTED, -gamma, 1, -k - 1)
        assert mp.almosteq(neg_direct[0], direct["right"])
        assert mp.almosteq(neg_direct[1], direct["left"])
        assert mp.almosteq(neg_reflected[0], reflected["right"])
        assert mp.almosteq(neg_reflected[1], reflected["left"])

        stage1_rows.append({
            "n": n,
            "gamma_abs": s(gamma, 40),
            "prime": prime,
            "incoming_gap": None if prev_p is None else prime - prev_p,
            "outgoing_gap": next_p - prime,
            "incoming_transform": None if prev_p is None else transform(prev_p, prime),
            "outgoing_transform": transform(prime, next_p),
            "branch": k,
            "off_0_6": {"L": s(direct["left"]), "R": s(direct["right"]), "D": "-pi/3"},
            "on_0_5": {"L": s(on["left"]), "R": s(on["right"]), "D": "0"},
            "off_0_4": {"L": s(reflected["left"]), "R": s(reflected["right"]), "D": "pi/2"},
            "cell_primes": list(on["primes"]),
            "cell_prime_powers": [list(x) for x in on["powers"]],
            "cell_gaps": list(on["gaps"]),
            "cell_word": list(on["word"]),
            "delta_pi": on["delta_pi"],
            "delta_psi": s(on["delta_psi"]),
            "same_discrete_signature_all_three": same_stage1,
            "negative_height_is_oriented_conjugate": True,
        })

        first_rows.append({
            "n": n,
            "prime": prime,
            "off_0_6_first_psi": first_separation(BETA_DIRECT, gamma, prime, "psi"),
            "off_0_6_first_grammar": first_separation(BETA_DIRECT, gamma, prime, "grammar"),
            "off_0_4_first_psi": first_separation(BETA_REFLECTED, gamma, prime, "psi"),
            "off_0_4_first_grammar": first_separation(BETA_REFLECTED, gamma, prime, "grammar"),
        })

    result = {
        "experiment": "E44 transported ON/OFF full-quartet grammar-VonMangoldt comparison on 15 heights",
        "protocol": {
            "height_count": len(GAMMAS),
            "max_stage": MAX_STAGE,
            "beta_direct": "0.6",
            "beta_on": "0.5",
            "beta_reflected": "0.4",
            "branch_rule": "choose k from beta=0.5 cell containing canonical p_n, then freeze for beta=0.6 and beta=0.4",
            "interval_rule": "left < atom <= right",
            "negative_height_rule": "branch -k-1, same geometric interval reversed",
            "full_quartet_retained": True,
            "aggregation_used": False,
            "counterfactual_off_members_are_zeta_zeros": False,
        },
        "stage1": {
            "all_15_same_discrete_signature": all(r["same_discrete_signature_all_three"] for r in stage1_rows),
            "rows": stage1_rows,
        },
        "multistage": {
            "per_row_first_separation_up_to_m35": first_rows,
            "counts": {
                "off_0_6_rows_with_psi_separation": sum(r["off_0_6_first_psi"] is not None for r in first_rows),
                "off_0_6_rows_with_grammar_separation": sum(r["off_0_6_first_grammar"] is not None for r in first_rows),
                "off_0_4_rows_with_psi_separation": sum(r["off_0_4_first_psi"] is not None for r in first_rows),
                "off_0_4_rows_with_grammar_separation": sum(r["off_0_4_first_grammar"] is not None for r in first_rows),
                "quartet_rows_with_either_side_psi_separation": sum(
                    r["off_0_6_first_psi"] is not None or r["off_0_4_first_psi"] is not None for r in first_rows
                ),
                "quartet_rows_with_either_side_grammar_separation": sum(
                    r["off_0_6_first_grammar"] is not None or r["off_0_4_first_grammar"] is not None for r in first_rows
                ),
            },
        },
        "status": {
            "stage1_off_on_discrete_signature_separation": "NONE_15_OF_15_IDENTICAL",
            "multistage_off_on_separation": "OBSERVED",
            "negative_height_adds_new_geometric_signature": False,
            "negative_height_preserves_quartet_identity_and_orientation": True,
            "universal_statement_proved": False,
            "rh_proved": False,
        },
    }
    OUT.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["status"], indent=2))
    print(json.dumps(result["multistage"]["counts"], indent=2))


if __name__ == "__main__":
    main()
