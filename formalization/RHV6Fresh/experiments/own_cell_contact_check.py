#!/usr/bin/env python3
"""Numeric test of the own-cell stage law (RHV6Fresh, Direct/MirrorCount.lean §10).

exists_inOwnCell_iff : (∃ stage, PTourInOwnCell stage) ↔
    ∀ w, ∃ k, p_{n(w)} ≤ C⁺(w,k) < p_{n(w)+1},   C⁺(w,k) = exp((atan(T/β) + (k+1)π)/T).

For the first N zeros (β = 1/2, T = T_n from mpmath.zetazero, n-th zero ↔ p_n), test
whether some k puts C⁺ in [p_n, p_{n+1}). The mirror plays no role: the zeros are on the line.
"""
import math, sys
import mpmath as mp, sympy
mp.mp.dps = 30
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
zs = [float(mp.im(mp.zetazero(n))) for n in range(1, N + 1)]
for off in (-1, 0, 1):
    fails = []
    for n in range(1, N + 1):
        m = n + off
        if m < 1:
            continue
        T = zs[n - 1]; phi = math.atan(2 * T)
        pn, pn1 = sympy.prime(m), sympy.prime(m + 1)
        lo = (T * math.log(pn) - phi) / math.pi   # j real with C_j = p_m
        hi = (T * math.log(pn1) - phi) / math.pi  # j real with C_j = p_{m+1}
        if not (math.ceil(lo) < hi):
            fails.append(n)
    print("cell [p_{n%+d}, p_{n%+d}): %d/%d zeros WITHOUT contact; first %s"
          % (off, off + 1, len(fails), N, fails[:10]))
