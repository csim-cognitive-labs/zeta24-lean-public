#!/usr/bin/env python3
"""High-index finite Li/Laguerre increment scan.

This is a falsification control only.  It computes the archimedean trend with
500 decimal digits to avoid catastrophic binomial cancellation, then tests
F_{n+1}(N)-F_n(N) for 4 <= n < 1000 at every von Mangoldt event N <= 10^6.
"""
from __future__ import annotations
import hashlib, importlib.util, json, math, time
from pathlib import Path
import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
BASE = HERE / "finite_global_law_scan.py"
spec = importlib.util.spec_from_file_location("base_scan", BASE)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)

LIMIT = 1_000_000
NMAX = 1_000
DPS = 500
TOL = 1e-7


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stable_trends(nmax: int, dps: int) -> np.ndarray:
    mp.mp.dps = dps
    result = np.zeros(nmax + 1)
    constant = mp.log(4 * mp.pi) + mp.euler
    terms = [mp.mpf(0)] * (nmax + 1)
    for j in range(2, nmax + 1):
        terms[j] = ((-1) ** j) * (1 - mp.mpf(2) ** (-j)) * mp.zeta(j)
    for n in range(1, nmax + 1):
        value = mp.mpf(1) - mp.mpf(n) / 2 * constant
        choose = n * (n - 1) // 2
        for j in range(2, n + 1):
            if j > 2:
                choose = choose * (n - j + 1) // j
            value += choose * terms[j]
        result[n] = float(value)
    return result


def main() -> None:
    started = time.time()
    primes = base.primes_up_to(LIMIT)
    events, lam = base.von_mangoldt_events(LIMIT, primes)
    positions = np.log(events.astype(np.float64))
    weights = lam / events.astype(np.float64)
    trends = stable_trends(NMAX, DPS)

    laguerre_prev = np.ones_like(positions)
    laguerre_cur = 1.0 - positions
    associated_prev = None
    associated_cur = np.ones_like(positions)

    def slack(n: int, associated: np.ndarray, laguerre: np.ndarray) -> np.ndarray:
        return trends[n] - (np.cumsum(weights * associated) + laguerre - 1.0)

    previous = slack(1, associated_cur, laguerre_cur)
    records = []
    first_bad = None
    for n in range(1, NMAX):
        laguerre_next = ((2 * n + 1 - positions) * laguerre_cur - n * laguerre_prev) / (n + 1)
        if n == 1:
            associated_next = 2.0 - positions
        else:
            associated_next = ((2 * n - positions) * associated_cur - n * associated_prev) / n
        current = slack(n + 1, associated_next, laguerre_next)
        increment = current - previous
        if n >= 4:
            minimum = float(np.min(increment))
            record = {
                "from_n": n,
                "to_n": n + 1,
                "minimum_increment": minimum,
                "argmin_prime_power": int(events[np.argmin(increment)]),
                "increment_at_final_cutoff": float(increment[-1]),
                "negative_count_tolerance_1e-7": int(np.count_nonzero(increment < -TOL)),
            }
            records.append(record)
            if first_bad is None and record["negative_count_tolerance_1e-7"] > 0:
                first_bad = record
        laguerre_prev, laguerre_cur = laguerre_cur, laguerre_next
        associated_prev, associated_cur = associated_cur, associated_next
        previous = current

    global_minimum = min(records, key=lambda r: r["minimum_increment"])
    report = {
        "purpose": "high-index finite falsification control only; not a proof",
        "limit": LIMIT,
        "nmax": NMAX,
        "decimal_precision_for_trend": DPS,
        "tolerance": TOL,
        "prime_count": int(len(primes)),
        "prime_power_event_count": int(len(events)),
        "first_bad_increment": first_bad,
        "all_increments_nonnegative_for_4_le_n_lt_1000": first_bad is None,
        "global_minimum": global_minimum,
        "selected_records": [
            next(r for r in records if r["from_n"] == n)
            for n in [4, 5, 10, 50, 100, 200, 400, 600, 800, 999]
        ],
        "wall_clock_seconds": time.time() - started,
    }
    output = HERE / "high_index_li_scan.json"
    output.write_text(json.dumps(report, indent=2))
    print(json.dumps({
        "output": str(output),
        "output_sha256": sha256(output),
        "script_sha256": sha256(Path(__file__)),
        "all_nonnegative": report["all_increments_nonnegative_for_4_le_n_lt_1000"],
        "global_minimum": global_minimum,
        "wall_clock_seconds": report["wall_clock_seconds"],
    }, indent=2))


if __name__ == "__main__":
    main()
