#!/usr/bin/env python3
"""
Full-cell reading on PUBLISHED zeros (Odlyzko zeros1, first 300).

For each zero n (β = 1/2, T = T_n, occurrence p_n), the full Tower cell is
(C⁻, C⁺] = (exp((φ+kπ)/T), exp((φ+(k+1)π)/T)] with k = cellStage = ⌈(T log p_n − φ)/π⌉ − 1
(module Direct/MirrorCount §11).  We report, per zero, the ordered prime set of that
cell, whether it is plural, whether it contains p_{n+1}, and how many primes it holds.
"""
import math, sys
import sympy

path = sys.argv[1]
N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
zs = [float(l) for l in open(path) if l.strip()][:N]

plural = contains_next = 0
sizes = []
examples = []
for n, T in enumerate(zs, start=1):
    p = sympy.prime(n)
    pn1 = sympy.prime(n + 1)
    phi = math.atan(2.0 * T)
    x = (T * math.log(p) - phi) / math.pi
    k = math.ceil(x) - 1
    cm = math.exp((phi + k * math.pi) / T)
    cp = math.exp((phi + (k + 1) * math.pi) / T)
    assert cm < p <= cp, (n, cm, p, cp)
    primes = list(sympy.primerange(math.floor(cm) + 1, math.floor(cp) + 1))
    sizes.append(len(primes))
    if len(primes) > 1:
        plural += 1
    if pn1 <= cp:
        contains_next += 1
    if n in (20, 26, 100, 300):
        examples.append((n, round(T, 5), k, round(cm, 4), round(cp, 4), primes))

print("zeros: %d" % N)
print("cell always contains p_n (asserted); plural cells: %d/%d; cells containing p_{n+1}: %d/%d"
      % (plural, N, contains_next, N))
print("primes per cell: min %d, mean %.2f, max %d" % (min(sizes), sum(sizes) / N, max(sizes)))
for e in examples:
    print("n=%d T=%s k=%d cell=(%s, %s] primes=%s" % e)
