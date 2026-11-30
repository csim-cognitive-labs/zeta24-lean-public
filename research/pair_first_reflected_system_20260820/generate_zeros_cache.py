#!/usr/bin/env python3
"""Generate and cache the first K_MAX true nontrivial zeta-zero heights.

Fast path: Gram-point bracketing + bisection on the Riemann-Siegel Z function
(mp.siegelz), which avoids the expensive N(T) zero-counting recomputation that
makes naive repeated mp.zetazero(k) calls quadratic in k.

Robust fallback (used when the naive single-Gram-interval bracket has no sign
change -- a Gram's-law violation, whose frequency grows with height): scan a
widened window with a moderate number of Z(t) samples to find the first sign
change strictly after the previous zero, then bisect that. This stays O(dozens
of fast siegelz evals) per failure instead of falling back to the much slower
exact mp.zetazero(k) for every failure -- important because the fallback rate
grows quickly with k (observed ~5% by k=1000, ~25% by k=3000).
"""
from __future__ import annotations

import json
import time
from pathlib import Path

import mpmath as mp

mp.mp.dps = 15
K_MAX = 5000
OUT = Path(__file__).with_name("zeros_cache.json")


def find_zero(prev: mp.mpf, gk: mp.mpf, widen_tries=(1.0, 2.0, 4.0, 8.0)) -> tuple[mp.mpf, bool]:
    """Return (zero_height, used_fallback_scan)."""
    try:
        r = mp.findroot(mp.siegelz, (prev, gk), solver="bisect", tol=1e-7)
        return r, False
    except ValueError:
        pass
    span = gk - prev
    for w in widen_tries:
        lo, hi = prev - 0.1 * span, gk + w * span
        n = 24
        xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
        zs = [mp.siegelz(x) for x in xs]
        for i in range(n):
            if xs[i] > prev and zs[i] * zs[i + 1] < 0:
                try:
                    r = mp.findroot(mp.siegelz, (xs[i], xs[i + 1]), solver="bisect", tol=1e-7)
                    if r > prev:
                        return r, True
                except ValueError:
                    continue
    # last resort: exact
    raise RuntimeError("no root found even after widened scan")


def main() -> None:
    t0 = time.time()
    zeros: list[float] = []
    scan_fallback_ranks: list[int] = []
    exact_fallback_ranks: list[int] = []
    prev = mp.grampoint(-1)
    for k in range(K_MAX):
        gk = mp.grampoint(k)
        try:
            r, used_scan = find_zero(prev, gk)
            zeros.append(float(r))
            if used_scan:
                scan_fallback_ranks.append(k + 1)
        except RuntimeError:
            exact_fallback_ranks.append(k + 1)
            zeros.append(None)
        prev = gk
        if (k + 1) % 500 == 0:
            print(f"[zeros] {k+1}/{K_MAX} t={time.time()-t0:.1f}s "
                  f"scan_fallbacks={len(scan_fallback_ranks)} "
                  f"exact_fallbacks={len(exact_fallback_ranks)}", flush=True)

    for rank in exact_fallback_ranks:
        zeros[rank - 1] = float(mp.im(mp.zetazero(rank)))
    print(f"[zeros] exact repair done, {len(exact_fallback_ranks)} ranks", flush=True)

    bad = [i for i in range(1, len(zeros)) if zeros[i] <= zeros[i - 1]]
    OUT.write_text(json.dumps({
        "k_max": K_MAX,
        "dps": mp.mp.dps,
        "scan_fallback_ranks": scan_fallback_ranks,
        "exact_fallback_ranks": exact_fallback_ranks,
        "nonmonotone_indices": bad,
        "gammas": zeros,
        "wall_seconds": time.time() - t0,
    }), encoding="utf-8")
    print(f"[zeros] wrote {OUT} in {time.time()-t0:.1f}s, "
          f"{len(scan_fallback_ranks)} scan-fallbacks, "
          f"{len(exact_fallback_ranks)} exact-fallbacks, {len(bad)} nonmonotone", flush=True)


if __name__ == "__main__":
    main()
