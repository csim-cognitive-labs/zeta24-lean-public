from __future__ import annotations

import json
import math
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
E45 = REPO / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
OUT = ROOT / "RESULTS_REPLAY.json"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def von_mangoldt(n: int) -> float:
    for p in range(2, n + 1):
        if not is_prime(p):
            continue
        v = p
        while v < n:
            v *= p
        if v == n:
            return math.log(p)
    return 0.0


def delta_psi(a: float, b: float) -> float:
    lo = math.floor(a) + 1
    hi = math.floor(b)
    return sum(von_mangoldt(n) for n in range(lo, hi + 1) if a < n <= b)


def sign(x: Decimal | float | int) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def pearson(xs: list[float], ys: list[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    denx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    deny = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (denx * deny)


def main() -> None:
    e45 = json.loads(E45.read_text(encoding="utf-8"))
    rows = e45["rows"]
    assert len(rows) == 15

    enriched = []
    for row in rows:
        p0, p1, p2 = row["primes_in_contact_interval"]
        gaps = [p1 - p0, p2 - p1]
        assert gaps == row["contact_prime_gaps"]
        enriched.append({
            "zero_index": row["zero_index"],
            "T": row["gamma"],
            "pivot": row["pivot"],
            "prime_triple": [p0, p1, p2],
            "tower_prime_gaps": gaps,
            "deltaPsi_edges": [delta_psi(p0, p1), delta_psi(p1, p2)],
            "deltaPsi_contact_cell": delta_psi(float(row["left_contact"]), float(row["right_contact"])),
        })

    pair_rows = []
    for i in range(14):
        a, b = enriched[i], enriched[i + 1]
        shared = a["tower_prime_gaps"][1]
        assert shared == b["tower_prime_gaps"][0]
        shared_dpsi = a["deltaPsi_edges"][1]
        assert abs(shared_dpsi - b["deltaPsi_edges"][0]) < 1e-12
        dt = Decimal(rows[i + 1]["gamma"]) - Decimal(rows[i]["gamma"])
        pair_rows.append({
            "pair": [i + 1, i + 2],
            "DeltaT": float(dt),
            "shared_prime_gap": shared,
            "shared_deltaPsi": shared_dpsi,
        })

    triples = []
    raw_opp = raw_tie = psi_opp = psi_same = 0
    for i in range(13):
        d1 = Decimal(rows[i + 1]["gamma"]) - Decimal(rows[i]["gamma"])
        d2 = Decimal(rows[i + 2]["gamma"]) - Decimal(rows[i + 1]["gamma"])
        six = enriched[i]["tower_prime_gaps"] + enriched[i + 1]["tower_prime_gaps"] + enriched[i + 2]["tower_prime_gaps"]
        shared = [enriched[i]["tower_prime_gaps"][1], enriched[i + 1]["tower_prime_gaps"][1]]
        assert shared == enriched[i + 1]["tower_prime_gaps"]
        zcurv = d2 - d1
        pcurv = shared[1] - shared[0]
        raw_rel = "tie" if pcurv == 0 else ("opposite" if sign(zcurv) == -sign(pcurv) else "same")
        raw_opp += raw_rel == "opposite"
        raw_tie += raw_rel == "tie"
        dpsi_pair = [enriched[i]["deltaPsi_edges"][1], enriched[i + 1]["deltaPsi_edges"][1]]
        psicurv = dpsi_pair[1] - dpsi_pair[0]
        psi_rel = "opposite" if sign(zcurv) == -sign(psicurv) else "same"
        psi_opp += psi_rel == "opposite"
        psi_same += psi_rel == "same"
        triples.append({
            "triple": [i + 1, i + 2, i + 3],
            "zero_gaps": [float(d1), float(d2)],
            "six_tower_prime_gaps": six,
            "two_shared_gaps": shared,
            "raw_direction_relation": raw_rel,
            "two_shared_deltaPsi": dpsi_pair,
            "deltaPsi_direction_relation": psi_rel,
        })

    xs = [float(p["shared_prime_gap"]) for p in pair_rows]
    xv = [float(p["shared_deltaPsi"]) for p in pair_rows]
    ys = [float(p["DeltaT"]) for p in pair_rows]

    result = {
        "experiment": "E55 replay",
        "zero_count": 15,
        "adjacent_pairs": pair_rows,
        "triples": triples,
        "summary": {
            "adjacent_transport_shared_gap_identity_count": 14,
            "central_zero_pair_equals_two_shared_gaps_count": 13,
            "raw_prime_gap_curvature_opposite_count": raw_opp,
            "raw_prime_gap_curvature_tie_count": raw_tie,
            "deltaPsi_curvature_opposite_count": psi_opp,
            "deltaPsi_curvature_same_count": psi_same,
            "pearson_DeltaT_vs_shared_prime_gap": pearson(xs, ys),
            "pearson_DeltaT_vs_shared_deltaPsi": pearson(xv, ys),
        },
    }
    assert raw_opp == 12 and raw_tie == 1
    assert psi_opp == 12 and psi_same == 1
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(result["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
