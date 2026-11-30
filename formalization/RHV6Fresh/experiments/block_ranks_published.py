#!/usr/bin/env python3
"""
Block ranks and grammatical offset of the occurrence, on PUBLISHED zeros
(Odlyzko zeros1, first 300).  Module Direct/MirrorCount §12.

For zero n (β = 1/2, T = T_n, occurrence p_n), cell k = cellStage:
  leftRank  = π(C⁻)        rightRank = π(C⁺)
  foundPrimes = [p_leftRank, …, p_(rightRank−1)]      (ordered)
  offset    = n − leftRank   (0-based position of p_n in the list)
  headroom  = rightRank − 1 − n   (primes after p_n in the list; 0 ⇔ no bond)
Ranks here are 0-based (p_0 = 2) as in RHV3Lean; the file's n is 1-based, so the
0-based source index is n−1.
"""
import math, sys
from collections import Counter
import sympy

path = sys.argv[1]
N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
zs = [float(l) for l in open(path) if l.strip()][:N]

offsets, headrooms, lengths = Counter(), Counter(), Counter()
examples = []
for n, T in enumerate(zs, start=1):
    idx = n - 1                      # 0-based rank of p_n
    p = sympy.prime(n)
    phi = math.atan(2.0 * T)
    k = math.ceil((T * math.log(p) - phi) / math.pi) - 1
    cm = math.exp((phi + k * math.pi) / T)
    cp = math.exp((phi + (k + 1) * math.pi) / T)
    left = sympy.primepi(math.floor(cm))
    right = sympy.primepi(math.floor(cp))
    found = [sympy.prime(r + 1) for r in range(left, right)]
    assert p in found and found == sorted(found)
    off, head = idx - left, right - 1 - idx
    assert off + head + 1 == len(found) and off >= 0 and head >= 0
    offsets[off] += 1; headrooms[head] += 1; lengths[len(found)] += 1
    if n in (20, 26, 100, 300):
        examples.append((n, k, left, right, found, off, head))

print("zeros: %d (Odlyzko published)" % N)
print("list length distribution:", dict(sorted(lengths.items())))
print("offset distribution     :", dict(sorted(offsets.items())))
print("headroom distribution   :", dict(sorted(headrooms.items())))
print("headroom = 0 (no bond)  : %d/%d ; headroom >= 1 (bond): %d/%d"
      % (headrooms[0], N, N - headrooms[0], N))
for n, k, left, right, found, off, head in examples:
    print("n=%d k=%d leftRank=%d rightRank=%d found=%s offset=%d headroom=%d"
          % (n, k, left, right, found, off, head))
