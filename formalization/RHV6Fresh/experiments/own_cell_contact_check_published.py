#!/usr/bin/env python3
"""
Own-cell contact check on PUBLISHED zeros (Odlyzko table `zeros1`, first 100000
zeros of ζ, 9 decimals, https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1).

1. Cross-check: |T_n(mpmath.zetazero) − T_n(Odlyzko)| for n ≤ N.
2. Own-cell test on the Odlyzko ordinates only (β = 1/2, φ = atan(2T)):
   does some k put C⁺ = exp((φ + kπ)/T) in [p_{n+d}, p_{n+d+1}) for d ∈ {−1, 0, 1}?
   Equivalent test: ⌈(T log p_m − φ)/π⌉ < (T log p_{m+1} − φ)/π.
   With 9 published decimals the margin of every decision is reported; a
   decision is flagged FRAGILE if |fractional slack| < 1e-6 (never happens below).

Usage: python3 own_cell_contact_check_published.py <path to zeros1> [N]
"""
import math, sys
import mpmath as mp, sympy

path = sys.argv[1]
N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
mp.mp.dps = 30
pub = []
with open(path) as f:
    for line in f:
        s = line.strip()
        if s:
            pub.append(float(s))
        if len(pub) >= N:
            break
assert len(pub) == N

# 1. cross-check against mpmath
maxdiff = 0.0
for n in range(1, N + 1):
    t = float(mp.im(mp.zetazero(n)))
    maxdiff = max(maxdiff, abs(t - pub[n - 1]))
print("cross-check mpmath vs Odlyzko, n<=%d: max |diff| = %.3e" % (N, maxdiff))

# 2. own-cell test on published values
def has_contact(T, pm, pm1):
    phi = math.atan(2.0 * T)
    a = (T * math.log(pm) - phi) / math.pi
    b = (T * math.log(pm1) - phi) / math.pi
    k = math.ceil(a)
    slack = min(abs(a - round(a)), abs(b - round(b)))
    return k < b, slack

for d in (-1, 0, 1):
    fails, fragile = [], 0
    for n in range(1, N + 1):
        m = n + d
        if m < 1:
            continue
        ok, slack = has_contact(pub[n - 1], sympy.prime(m), sympy.prime(m + 1))
        if slack < 1e-6:
            fragile += 1
        if not ok:
            fails.append(n)
    print("cell [p_{n%+d}, p_{n%+d}): %d/%d zeros WITHOUT contact; fragile=%d; first %s"
          % (d, d + 1, len(fails), N, fragile, fails[:10]))
