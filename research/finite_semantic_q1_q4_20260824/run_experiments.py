#!/usr/bin/env python3
"""Finite Q1-Q4 semantic experiments. EXPERIMENT != PROOF."""
from __future__ import annotations
import json, math, random, statistics
from collections import Counter
import mpmath as mp

N_PRIMES = 200_000
N_ZEROS = 120
LO, HI = 0.75, 1.25
SEED = 20260824


def first_n_primes(n: int) -> list[int]:
    limit = int(n * (math.log(n) + math.log(math.log(n))) + 100)
    while True:
        s = bytearray(b"\x01") * (limit + 1)
        s[0:2] = b"\x00\x00"
        for p in range(2, math.isqrt(limit) + 1):
            if s[p]:
                a = p * p
                s[a:limit + 1:p] = b"\x00" * (((limit - a) // p) + 1)
        ps = [i for i, v in enumerate(s) if v]
        if len(ps) >= n:
            return ps[:n]
        limit *= 2


def prime_grammar(primes):
    p = [x for x in primes if x >= 5]
    gaps = [b-a for a, b in zip(p, p[1:])]
    fam = [g % 6 for g in gaps]
    states = [x % 6 for x in p]
    return p, gaps, fam, states


def q1(p, fam, states):
    idx = [i for i in range(len(states)-2)
           if states[i] == states[i+2] and states[i] != states[i+1]]
    out = {"return_count": len(idx), "curvature": {}}
    for d in (1e-6, 1e-3, 1e-2, 1e-1):
        vals = [abs((p[i+2] / p[i]) ** (-2*d) - 1) for i in idx[:20_000]]
        out["curvature"][str(d)] = {
            "n": len(vals), "min": min(vals), "median": statistics.median(vals),
            "zeros_tol_1e-15": sum(v < 1e-15 for v in vals)}
    return out


def q2(fam):
    pairs = Counter((fam[i-1], fam[i+1])
                    for i in range(1, len(fam)-1) if fam[i] == 0)
    return {"family0": fam.count(0),
            "neighbor_pairs": {f"{a},{b}": n for (a,b), n in sorted(pairs.items())},
            "coverage": len(pairs)}


def heights(n):
    mp.mp.dps = 30
    return [float(mp.im(mp.zetazero(k))) for k in range(1, n+1)]


def cls(u):
    return 2 if u < LO else (0 if u < HI else 4)


def hfamilies(h):
    return [cls((b-a) * math.log(a/(2*math.pi)) / (2*math.pi))
            for a, b in zip(h, h[1:])]


def alt(f):
    c = [x for x in f if x != 0]
    return sum(a != b for a,b in zip(c,c[1:])) / (len(c)-1)


def admissible(w):
    c = [x for x in w if x != 0]
    return all(a != b for a,b in zip(c,c[1:]))


def violations(f):
    c = [x for x in f if x != 0]
    return sum(a == b for a,b in zip(c,c[1:]))


def q3(h):
    fam = hfamilies(h)
    hold = fam[len(fam)//2:]
    obs = alt(hold)
    rng = random.Random(SEED)
    sims = []
    for _ in range(3000):
        x = hold[:]; rng.shuffle(x); sims.append(alt(x))
    p = (1 + sum(x >= obs for x in sims)) / 3001
    pats = {}
    for L in range(1, 7):
        ws = [hold[i:i+L] for i in range(len(hold)-L+1)]
        pats[str(L)] = sum(admissible(w) for w in ws) / len(ws)
    base = violations(hold)
    delta = Counter(violations(hold[:i] + [2] + hold[i:]) - base
                    for i in range(1, len(hold)))
    return {"thresholds": [LO,HI], "holdout_n": len(hold),
            "counts": {str(k): hold.count(k) for k in (0,2,4)},
            "alternation": obs, "permutation_p": p,
            "pattern_admissible_fraction": pats,
            "intruder_delta_violations": dict(delta)}


def q4(h):
    mid = len(h)//2
    h = h[:mid] + [h[mid]] + h[mid:]
    out = {}
    for m in (1,2,3,5,7,10,20):
        hs = [x/m for x in h]
        g = [b-a for a,b in zip(hs,hs[1:])]
        z = [i for i,x in enumerate(g) if abs(x) < 1e-20]
        out[str(m)] = {"zero_gap_count": len(z), "zero_gap_indices": z}
    return out


def main():
    primes = first_n_primes(N_PRIMES)
    p, gaps, fam, states = prime_grammar(primes)
    h = heights(N_ZEROS)
    result = {
        "status": "EXPERIMENT_NOT_PROOF",
        "meta": {"prime_count": N_PRIMES, "last_prime": primes[-1], "zero_count": N_ZEROS},
        "prime_control": {"all_gaps_positive": all(g > 0 for g in gaps),
                          "families": dict(Counter(fam)), "change_alternation": alt(fam)},
        "Q1": q1(p,fam,states), "Q2": q2(fam), "Q3": q3(h), "Q4": q4(h)}
    with open("RESULTS.json", "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2, sort_keys=True)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
