from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
SOURCE = REPO / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
OUT = ROOT / "RESULTS.json"

mp.mp.dps = 80
BETA_GRID = [mp.mpf(x) for x in ("0.10", "0.25", "0.40", "0.45", "0.49")]


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[0:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(1000)


def voice(beta: mp.mpf, T: mp.mpf, x: int) -> mp.mpc:
    rho = mp.mpc(beta, T)
    return mp.e ** ((rho - mp.mpf("0.5")) * mp.log(x))


def tgap_norm(beta: mp.mpf, T: mp.mpf, a: int, b: int) -> mp.mpf:
    mirror_beta = 1 - beta
    da = voice(mirror_beta, T, a) - voice(beta, T, a)
    db = voice(mirror_beta, T, b) - voice(beta, T, b)
    return mp.sqrt(abs(da) ** 2 + abs(db) ** 2)


def main() -> None:
    source = json.loads(SOURCE.read_text(encoding="utf-8"))
    rows = []
    min_span = mp.inf
    min_tgap = mp.inf

    for src in source["rows"]:
        T = mp.mpf(src["gamma"])
        pivot = int(src["pivot"])
        pidx = PRIMES.index(pivot)
        before, after = PRIMES[pidx - 1], PRIMES[pidx + 1]

        incoming_gap = pivot - before
        outgoing_gap = after - pivot
        assert incoming_gap > 0 and outgoing_gap > 0

        incoming_span = T / mp.pi * mp.log(mp.mpf(pivot) / before)
        outgoing_span = T / mp.pi * mp.log(mp.mpf(after) / pivot)
        assert incoming_span > 0 and outgoing_span > 0
        min_span = min(min_span, incoming_span, outgoing_span)

        controls = []
        for beta in BETA_GRID:
            inc_norm = tgap_norm(beta, T, before, pivot)
            out_norm = tgap_norm(beta, T, pivot, after)
            assert inc_norm > 0 and out_norm > 0
            min_tgap = min(min_tgap, inc_norm, out_norm)
            controls.append({
                "beta": str(beta),
                "mirror_beta": str(1 - beta),
                "incoming_tgap_norm": mp.nstr(inc_norm, 20),
                "outgoing_tgap_norm": mp.nstr(out_norm, 20),
                "incoming_nonzero": True,
                "outgoing_nonzero": True,
                "scalar_height_span_difference": "0",
            })

        rows.append({
            "zero_index": src["zero_index"],
            "T": src["gamma"],
            "pivot": pivot,
            "prime_triple": [before, pivot, after],
            "prime_gaps": [incoming_gap, outgoing_gap],
            "incoming_span": mp.nstr(incoming_span, 20),
            "outgoing_span": mp.nstr(outgoing_span, 20),
            "both_prime_gaps_positive": True,
            "both_spans_positive": True,
            "off_controls": controls,
        })

    result = {
        "experiment": "E51 corrected lossless zero-gap / canonical two-edge audit",
        "date": "2026-09-01",
        "protocol": {
            "zero_count": len(rows),
            "beta_off_grid": [str(x) for x in BETA_GRID],
            "canonical_environment": "primeBefore < centerPrime < primeAfter",
            "two_edges": "(primeBefore,centerPrime) and (centerPrime,primeAfter)",
            "prime_gaps": "incoming=centerPrime-primeBefore; outgoing=primeAfter-centerPrime",
            "tower_span": "D_T(a,b)=T/pi*log(b/a)",
            "lossless_gap": "TGAP_edge(rho,sigma)=(voice_sigma(log a)-voice_rho(log a), voice_sigma(log b)-voice_rho(log b))",
            "off_mirror": "sigma=(1-beta)+iT for rho=beta+iT",
            "forbidden_observable": "raw T'-T is not used as the grammatical gap",
        },
        "summary": {
            "canonical_prime_triples": len(rows),
            "positive_prime_gaps": f"{2*len(rows)}/{2*len(rows)}",
            "positive_tower_spans": f"{2*len(rows)}/{2*len(rows)}",
            "synthetic_off_cases": len(rows) * len(BETA_GRID),
            "off_incoming_tgap_nonzero": f"{len(rows)*len(BETA_GRID)}/{len(rows)*len(BETA_GRID)}",
            "off_outgoing_tgap_nonzero": f"{len(rows)*len(BETA_GRID)}/{len(rows)*len(BETA_GRID)}",
            "off_same_height_scalar_span_difference_zero": f"{len(rows)*len(BETA_GRID)}/{len(rows)*len(BETA_GRID)}",
            "critical_beta_half_mirror_tgap_zero": f"{len(rows)}/{len(rows)} analytically",
            "minimum_positive_tower_span_observed": mp.nstr(min_span, 30),
            "minimum_off_tgap_norm_observed": mp.nstr(min_tgap, 30),
            "interpretation": "Same-height OFF kills only the scalar height projection. The lossless transformed passage remains non-null because beta changes.",
            "rh_implication": "Does not by itself prove RH. It invalidates any terminal step that identifies raw height-gap nullity with nullity of the full member-sensitive grammatical passage.",
        },
        "rows": rows,
    }
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(result["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
