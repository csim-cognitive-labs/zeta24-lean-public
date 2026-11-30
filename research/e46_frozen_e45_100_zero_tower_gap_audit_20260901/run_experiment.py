from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
MANIFEST = REPO / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
OUT = ROOT / "RESULTS.json"

mp.mp.dps = 80
BETA = mp.mpf("0.5")
PRIME_LIMIT = 10000
MAX_STAGE = 200


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def tangent_phase(gamma: mp.mpf) -> mp.mpf:
    return mp.atan2(gamma, BETA)


def tangent_contact(gamma: mp.mpf, k: int) -> mp.mpf:
    return mp.e ** ((tangent_phase(gamma) + mp.mpf(k) * mp.pi) / gamma)


def private_branch_containing_pivot(gamma: mp.mpf, pivot: int) -> int:
    return int(mp.floor((gamma * mp.log(pivot) - tangent_phase(gamma)) / mp.pi))


def primes_in(left: mp.mpf, right: mp.mpf) -> list[int]:
    return [p for p in PRIMES if left < p <= right]


def sign(x: mp.mpf | int) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def protocol_signature(gammas: list[mp.mpf], pivots: list[int]) -> list[tuple]:
    sig = []
    for gamma, pivot in zip(gammas, pivots):
        k = private_branch_containing_pivot(gamma, pivot)
        left = tangent_contact(gamma, k)
        first = None
        for stage in range(1, MAX_STAGE + 1):
            right = tangent_contact(gamma, k + stage)
            ps = primes_in(left, right)
            if len(ps) >= 3:
                first = (stage, tuple(ps))
                break
        sig.append((k, first))
    return sig


def pearson(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy)


def main() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    gammas = [mp.mpf(row["gamma"]) for row in manifest["zeros"]]
    assert len(gammas) == 100

    # E41's frozen ordinal localization:
    # prime_index_zero_based = zero_ordinal_one_based.
    # Hence Z_i is paired experimentally with standard prime p_{i+1}, p_1 = 2.
    pivots = PRIMES[1:101]
    assert pivots[:15] == [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

    rows = []
    for i, (gamma, pivot) in enumerate(zip(gammas, pivots)):
        k = private_branch_containing_pivot(gamma, pivot)
        left = tangent_contact(gamma, k)
        assert left < pivot <= tangent_contact(gamma, k + 1)

        first = None
        for stage in range(1, MAX_STAGE + 1):
            right = tangent_contact(gamma, k + stage)
            ps = primes_in(left, right)
            if len(ps) >= 3:
                first = (stage, right, ps)
                break
        assert first is not None

        stage, right, ps = first
        exact3 = len(ps) == 3

        pidx = PRIMES.index(pivot)
        before = PRIMES[pidx - 1]
        after = PRIMES[pidx + 1]
        after2 = PRIMES[pidx + 2]

        prev_zero_gap = None if i == 0 else gamma - gammas[i - 1]
        next_zero_gap = None if i == 99 else gammas[i + 1] - gamma
        zero_direction = (
            None if prev_zero_gap is None or next_zero_gap is None
            else sign(next_zero_gap - prev_zero_gap)
        )

        contact_gaps = None
        contact_direction = None
        direction_opposite = None
        if exact3:
            contact_gaps = [ps[1] - ps[0], ps[2] - ps[1]]
            contact_direction = sign(contact_gaps[1] - contact_gaps[0])
            if zero_direction is not None:
                direction_opposite = contact_direction == -zero_direction and contact_direction != 0

        rows.append({
            "zero_index": i + 1,
            "gamma": str(manifest["zeros"][i]["gamma"]),
            "pivot": pivot,
            "internal_branch_k": k,
            "left_contact": mp.nstr(left, 25),
            "first_stage_with_at_least_three_primes": stage,
            "right_contact": mp.nstr(right, 25),
            "first_prime_count": len(ps),
            "three_prime_state": exact3,
            "primes_at_first_ge3": ps,
            "contact_prime_gaps": contact_gaps,
            "canonical_incoming_gap": pivot - before,
            "canonical_outgoing_gap": after - pivot,
            "canonical_next_outgoing_gap": after2 - after,
            "zero_height_gap_previous": None if prev_zero_gap is None else mp.nstr(prev_zero_gap, 22),
            "zero_height_gap_next": None if next_zero_gap is None else mp.nstr(next_zero_gap, 22),
            "zero_gap_direction": zero_direction,
            "contact_gap_direction": contact_direction,
            "direction_opposite": direction_opposite,
        })

    exact = [r for r in rows if r["three_prime_state"]]
    strict = [
        r for r in exact
        if r["zero_gap_direction"] not in (None, 0)
        and r["contact_gap_direction"] not in (None, 0)
    ]
    corr_rows = [
        r for r in exact
        if r["zero_height_gap_previous"] is not None
        and r["zero_height_gap_next"] is not None
    ]
    xs = [
        float(mp.mpf(r["zero_height_gap_next"]) - mp.mpf(r["zero_height_gap_previous"]))
        for r in corr_rows
    ]
    ys = [float(r["contact_prime_gaps"][1] - r["contact_prime_gaps"][0]) for r in corr_rows]

    base_sig = protocol_signature(gammas, pivots)
    perturbation_changes = {}
    for eps_text in ("1e-20", "1e-18", "1e-16", "1e-15", "1e-14", "1e-12"):
        eps = mp.mpf(eps_text)
        plus = protocol_signature([g + eps for g in gammas], pivots)
        minus = protocol_signature([g - eps for g in gammas], pivots)
        perturbation_changes[eps_text] = {
            "plus_changed_rows": sum(a != b for a, b in zip(base_sig, plus)),
            "minus_changed_rows": sum(a != b for a, b in zip(base_sig, minus)),
        }

    rounded20 = [mp.mpf(mp.nstr(g, 20)) for g in gammas]
    rounded_changes = sum(
        a != b for a, b in zip(base_sig, protocol_signature(rounded20, pivots))
    )

    overshoots = [r["zero_index"] for r in rows if not r["three_prime_state"]]
    starts_at_pivot = [
        r for r in exact if r["primes_at_first_ge3"][0] == r["pivot"]
    ]
    starts_at_predecessor = [
        r for r in exact
        if r["primes_at_first_ge3"][0]
        == PRIMES[PRIMES.index(r["pivot"]) - 1]
    ]

    data = {
        "experiment": "E46 frozen E45 extension to 100-zero manifest",
        "date": "2026-09-01",
        "source": "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json",
        "protocol": {
            "beta": "0.5",
            "prime_interval": "L < p <= R",
            "tower_rule": "L fixed; R_m = tangentContact(beta,gamma,k+m)",
            "pivot_rule": "E41 ordinal localization extended unchanged: Z_i -> standard prime p_{i+1}",
            "selection": "first integer stage m>=1 with at least three primes; exact E45 success only if count=3",
            "rule_changed_from_E45": False,
        },
        "summary": {
            "zero_count": len(rows),
            "exact_three_prime_stage_count": len(exact),
            "overshoot_count": len(overshoots),
            "overshoot_rows": overshoots,
            "exact3_starts_at_pivot_count": len(starts_at_pivot),
            "exact3_starts_at_predecessor_count": len(starts_at_predecessor),
            "strict_direction_comparison_count": len(strict),
            "opposite_direction_count": sum(bool(r["direction_opposite"]) for r in strict),
            "same_direction_count": sum(not bool(r["direction_opposite"]) for r in strict),
            "contact_gap_tie_rows": [
                r["zero_index"] for r in exact
                if r["zero_gap_direction"] is not None and r["contact_gap_direction"] == 0
            ],
            "pearson_contact_gap_difference_vs_zero_gap_difference": pearson(xs, ys),
            "first_counterexample_when_extending_old_12_of_12": 15,
            "rounded_20_sig_fig_changed_rows": rounded_changes,
            "perturbation_signature_changes": perturbation_changes,
        },
        "rows": rows,
    }
    OUT.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(data["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
