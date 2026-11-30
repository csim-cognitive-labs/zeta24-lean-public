#!/usr/bin/env python3
"""Independent finite audits for global prime-side RH criteria.

This script does not prove RH. It performs two exact-definition numerical scans:

1. Finite Li/Laguerre slack:
   F_n(N) = trend_n - [sum_{m<=N} Lambda(m)/m L^(1)_{n-1}(log m)
                       + L_n(log N) - 1].
   It tests F_{n+1}(N)-F_n(N) over every prime-power cutoff m<=N.

2. Nicolas logarithmic margin:
   M(p_k) = sum_{p<=p_k} -log(1-1/p) - gamma - log(log(theta(p_k))).
   It tests positivity and strict decrease at every prime cutoff.

Passing a finite scan is evidence only, never a proof.
"""
from __future__ import annotations
import argparse, hashlib, json, math, time
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy import special as sp

def primes_up_to(limit: int) -> np.ndarray:
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(limit**0.5) + 1):
        if sieve[p]:
            sieve[p*p::p] = False
    return np.flatnonzero(sieve)

def von_mangoldt_events(limit: int, primes: np.ndarray):
    positions = [primes.astype(np.int64)]
    weights = [np.log(primes.astype(np.float64))]
    pp_pos, pp_w = [], []
    for p0 in primes:
        p = int(p0)
        if p*p > limit:
            break
        lp = math.log(p)
        q = p*p
        while q <= limit:
            pp_pos.append(q)
            pp_w.append(lp)
            q *= p
    if pp_pos:
        positions.append(np.asarray(pp_pos, dtype=np.int64))
        weights.append(np.asarray(pp_w, dtype=np.float64))
    pos = np.concatenate(positions)
    wt = np.concatenate(weights)
    order = np.argsort(pos)
    return pos[order], wt[order]

def li_trend(n: int) -> float:
    v = mp.mpf(1) - mp.mpf(n)/2 * (mp.log(4*mp.pi) + mp.euler)
    for j in range(2, n+1):
        v += (-1)**j * mp.binomial(n,j) * (1-mp.mpf(2)**(-j)) * mp.zeta(j)
    return float(v)

def scan_li(limit: int, nmax: int, primes: np.ndarray):
    events, lam = von_mangoldt_events(limit, primes)
    x = np.log(events.astype(np.float64))
    w = lam / events.astype(np.float64)
    mp.mp.dps = max(100, 2*nmax + 50)
    trends = np.asarray([0.0] + [li_trend(n) for n in range(1,nmax+1)])
    L_prev = np.ones_like(x)
    L_curr = 1.0 - x
    P_prev = None
    P_curr = np.ones_like(x)
    def slack(n, Pn, Ln):
        return trends[n] - (np.cumsum(w*Pn) + Ln - 1.0)
    prev = slack(1, P_curr, L_curr)
    base_slacks = {
        "1": {
            "minimum": float(np.min(prev)),
            "argmin_prime_power": int(events[np.argmin(prev)]),
            "negative_count_tolerance_1e-7": int(np.count_nonzero(prev < -1e-7)),
        }
    }
    records = []
    for n in range(1, nmax):
        L_next = ((2*n + 1 - x)*L_curr - n*L_prev)/(n+1)
        if n == 1:
            P_next = 2.0 - x
        else:
            P_next = ((2*n - x)*P_curr - n*P_prev)/n
        nxt = slack(n+1, P_next, L_next)
        delta = nxt - prev
        if n + 1 <= 4:
            base_slacks[str(n + 1)] = {
                "minimum": float(np.min(nxt)),
                "argmin_prime_power": int(events[np.argmin(nxt)]),
                "negative_count_tolerance_1e-7": int(np.count_nonzero(nxt < -1e-7)),
            }
        records.append({
            "from_n": n, "to_n": n+1,
            "minimum_increment": float(np.min(delta)),
            "argmin_prime_power": int(events[np.argmin(delta)]),
            "negative_increment_count_tolerance_1e-7":
                int(np.count_nonzero(delta < -1e-7)),
            "increment_at_final_cutoff": float(delta[-1]),
        })
        L_prev, L_curr = L_curr, L_next
        P_prev, P_curr = P_curr, P_next
        prev = nxt
    return {
        "limit": limit, "nmax": nmax,
        "prime_power_event_count": int(len(events)),
        "base_slacks": base_slacks,
        "all_increments_nonnegative_for_n_ge_4_at_tolerance_1e-7":
            all(r["negative_increment_count_tolerance_1e-7"] == 0
                for r in records if r["from_n"] >= 4),
        "records": records,
    }

def scan_nicolas(limit: int, primes: np.ndarray):
    lp = np.log(primes.astype(np.float64))
    theta = np.cumsum(lp)
    logprod = np.cumsum(-np.log1p(-1.0/primes.astype(np.float64)))
    valid = theta > 1.0
    margin = np.full_like(theta, np.nan)
    margin[valid] = logprod[valid] - float(mp.euler) - np.log(np.log(theta[valid]))
    increments = np.diff(margin)
    valid_inc = np.isfinite(increments)
    return {
        "limit": limit,
        "prime_count": int(len(primes)),
        "minimum_margin": float(np.nanmin(margin)),
        "argmin_prime": int(primes[np.nanargmin(margin)]),
        "final_margin": float(margin[-1]),
        "negative_margin_count": int(np.count_nonzero(margin[valid] < 0)),
        "nonnegative_increment_count":
            int(np.count_nonzero(increments[valid_inc] >= 0)),
        "strictly_decreasing_at_every_tested_prime":
            bool(np.all(increments[valid_inc] < 0)),
        "minimum_increment": float(np.min(increments[valid_inc])),
        "maximum_increment": float(np.max(increments[valid_inc])),
    }

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--output", default="finite_global_law_scan.json")
    args=ap.parse_args()
    started=time.time()
    report={
        "purpose":"finite discovery and falsification only; not a proof",
        "numpy_version":np.__version__,
        "scipy_version":__import__("scipy").__version__,
        "mpmath_version":mp.__version__,
        "scans":[],
    }
    for limit,nmax in [(10_000_000,100),(100_000_000,100)]:
        t=time.time()
        primes=primes_up_to(limit)
        li=scan_li(limit,nmax,primes)
        nic=scan_nicolas(limit,primes)
        report["scans"].append({
            "limit":limit,
            "elapsed_seconds":time.time()-t,
            "li":li,
            "nicolas":nic,
        })
        del primes
    report["wall_clock_seconds"]=time.time()-started
    out=Path(args.output)
    out.write_text(json.dumps(report,indent=2))
    print(json.dumps({
        "output":str(out),
        "output_sha256":sha256(out),
        "script_sha256":sha256(Path(__file__)),
        "wall_clock_seconds":report["wall_clock_seconds"],
        "summary":[{
            "limit":s["limit"],
            "li_base_four_nonnegative":s["li"]["base_slacks"]["4"]["negative_count_tolerance_1e-7"]==0,
            "li_monotonic_from_n4":s["li"]["all_increments_nonnegative_for_n_ge_4_at_tolerance_1e-7"],
            "nicolas_positive":s["nicolas"]["negative_margin_count"]==0,
            "nicolas_strictly_decreasing":s["nicolas"]["strictly_decreasing_at_every_tested_prime"],
        } for s in report["scans"]],
    },indent=2))

if __name__=="__main__":
    main()
