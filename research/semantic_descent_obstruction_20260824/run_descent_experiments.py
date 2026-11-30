#!/usr/bin/env python3
"""Finite anti-smoothing / descent-obstruction experiments.

No numerical result from this file is a proof premise.  The purpose is to falsify or
characterise semantic candidates before paper proof / Lean.

The normalized radial magnitude on a prime edge n is

    kappa_d(n) = (p[n+1]/p[n])**(-d).

After removing the common height phase, ON means d=0 and kappa=1.  OFF means d!=0.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import json, math, statistics
from pathlib import Path

N_PRIMES = 200_000
DS = [1e-6, 1e-3, 1e-2, 1e-1, 0.25, 0.49]


def first_n_primes(n: int) -> list[int]:
    if n < 6:
        limit = 20
    else:
        limit = int(n * (math.log(n) + math.log(math.log(n)))) + 10
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        for p in range(2, int(limit ** 0.5) + 1):
            if sieve[p]:
                sieve[p*p:limit+1:p] = b"\x00" * (((limit - p*p)//p) + 1)
        ps = [i for i, v in enumerate(sieve) if v]
        if len(ps) >= n:
            return ps[:n]
        limit *= 2


def label(a: int, b: int) -> str:
    pair = (a % 6, b % 6)
    return {
        (1, 1): "tau11",
        (1, 5): "tau15",
        (5, 1): "tau51",
        (5, 5): "tau55",
    }.get(pair, "other")


def main() -> None:
    p = first_n_primes(N_PRIMES)
    edges = []
    for n in range(2, len(p)-1):
        r = Fraction(p[n+1], p[n])
        edges.append((n, label(p[n], p[n+1]), r))

    labels = Counter(lab for _, lab, _ in edges)
    ratios = [r for _, _, r in edges]

    # E1: consecutive prime ratios are unique on the tested range.
    e1 = {
        "edge_count": len(ratios),
        "unique_ratio_count": len(set(ratios)),
        "duplicate_ratio_count": len(ratios) - len(set(ratios)),
        "note": "A paper proof is available by unique factorization; this count is only replay evidence.",
    }

    # E2: maintain labels are grammatical state loops but have nontrivial OFF radial action.
    maintains = [(n, lab, r) for n, lab, r in edges if lab in {"tau11", "tau55"}]
    e2 = {"maintain_edge_count": len(maintains), "runs": []}
    for d in DS:
        logs = [abs(d * math.log(float(r))) for _, _, r in maintains]
        e2["runs"].append({
            "d": d,
            "exact_nonidentity_expected": len(maintains),
            "min_abs_log_gain": min(logs),
            "median_abs_log_gain": statistics.median(logs),
            "max_abs_log_gain": max(logs),
        })

    # E3: same Transform6 label cannot carry one context-free OFF gain.
    e3 = {}
    for lab in ["tau11", "tau15", "tau51", "tau55"]:
        rs = [r for _, l, r in edges if l == lab]
        lr = [math.log(float(r)) for r in rs]
        e3[lab] = {
            "occurrences": len(rs),
            "unique_prime_edge_ratios": len(set(rs)),
            "log_ratio_range": max(lr) - min(lr),
        }
    e3["geometric_control"] = {
        "description": "If q[n+1]/q[n] is constant, an OFF gain can factor through the label; therefore label-factorization failure is not a tautology of the four-state alphabet.",
        "constant_ratio": 2.0,
        "factorization_possible_off": True,
    }

    # E4: a first grammar return is delimited by consecutive change edges.
    change_idx = [n for n, lab, _ in edges if lab in {"tau15", "tau51"}]
    return_pairs = list(zip(change_idx, change_idx[1:]))
    e4 = {"first_return_count": len(return_pairs), "runs": []}
    for d in DS:
        defects = []
        exact_equal_ratios = 0
        opposite_orientation_failures = 0
        for a, b in return_pairs:
            ra = Fraction(p[a+1], p[a])
            rb = Fraction(p[b+1], p[b])
            if ra == rb:
                exact_equal_ratios += 1
            # Magnitude of log of the product after assigning opposite grammar orientation
            # to the two endpoint changes: identity would require ra == rb or d == 0.
            defects.append(abs(d * (math.log(float(ra)) - math.log(float(rb)))))
            if label(p[a], p[a+1]) == label(p[b], p[b+1]):
                opposite_orientation_failures += 1
        e4["runs"].append({
            "d": d,
            "equal_endpoint_ratio_count": exact_equal_ratios,
            "same_orientation_endpoint_count": opposite_orientation_failures,
            "zero_defect_tol_1e_15": sum(x < 1e-15 for x in defects),
            "min_abs_log_inverse_lift_defect": min(defects),
            "median_abs_log_inverse_lift_defect": statistics.median(defects),
            "max_abs_log_inverse_lift_defect": max(defects),
        })

    # E5: state-return holonomy.  This is a detector but not prime-specific.
    e5 = {"runs": []}
    for d in DS:
        vals = []
        for a, b in return_pairs:
            finish = b + 1
            vals.append(abs(d * math.log(p[finish] / p[a])))
        e5["runs"].append({
            "d": d,
            "zero_block_holonomy_defects_tol_1e_15": sum(x < 1e-15 for x in vals),
            "min_abs_log_block_holonomy": min(vals),
            "max_abs_log_block_holonomy": max(vals),
        })
    e5["destructive_control"] = "The same nonreturn occurs on arbitrary strictly increasing scale sequences; state return alone is not a prime-specific exclusion law."

    # E6: gauge audit.  Constant gauge vs position-dependent vertex gauge.
    # kappa_d(n) = exp(-d(log p[n+1]-log p[n])) = h[n+1]^{-1} h[n]
    # for h[n] = p[n]^d.  Therefore a vertex-dependent gauge trivializes every edge.
    e6 = {
        "exact_identity": "kappa_d(n) = h(n)/h(n+1), h(n)=p[n]^d",
        "position_dependent_vertex_gauge_trivializes_all_edges": True,
        "constant_global_gauge_trivializes_all_distinct_ratios_off": False,
        "consequence": "Anti-smoothing must distinguish a fixed common calibration from an arbitrary index-dependent gauge; the latter erases OFF everywhere because the radial cocycle is exact on the prime-index line.",
    }

    # E7: synthesis -- descent to finite grammar quotient.
    e7 = {
        "ON_d_zero": {
            "maintain_edges_act_as_identity_after_height_normalization": True,
            "same_labels_have_same_radial_gain": True,
            "first_state_returns_have_trivial_radial_holonomy": True,
            "descent_to_Transform6_radial_quotient": True,
        },
        "OFF_d_nonzero": {
            "maintain_edges_act_as_identity_after_height_normalization": False,
            "same_labels_have_same_radial_gain": False,
            "first_state_returns_have_trivial_radial_holonomy": False,
            "descent_to_Transform6_radial_quotient": False,
        },
        "absorber": "TransformedZeroGrammarVertex = (state, character) and edgeCocycle retain prime scale, so equal grammar states are not equal enriched vertices. OFF is absorbed by the M ⋉ kappa extension rather than contradicting GrammarRigid.",
    }

    results = {
        "prime_count": len(p),
        "last_prime": p[-1],
        "label_counts": labels,
        "E1_prime_edge_ratio_injectivity": e1,
        "E2_maintain_identity_lift_failure": e2,
        "E3_same_label_context_free_factorization": e3,
        "E4_first_return_inverse_lift": e4,
        "E5_state_return_holonomy": e5,
        "E6_gauge_exactness": e6,
        "E7_descent_obstruction": e7,
    }

    out = Path(__file__).with_name("RESULTS.json")
    out.write_text(json.dumps(results, indent=2, default=dict) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2, default=dict))


if __name__ == "__main__":
    main()
