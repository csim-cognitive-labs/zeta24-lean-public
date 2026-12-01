#!/usr/bin/env python3
"""E399 — contenu premier du détour OFF, recensement exact (entiers), aucune statistique, aucune estimation."""
import json, sys, time
LIMIT = 20_000_000
ZEROS = "/opt/zeta24-lean/formalization/RHV6Fresh/experiments/data/odlyzko_zeros6_2001052.txt"
t0 = time.time()
sieve = bytearray([1]) * (LIMIT + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIMIT ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(range(i*i, LIMIT + 1, i)))
primes = [i for i in range(LIMIT + 1) if sieve[i]]   # primes[k] = p_k (rang 0 = 2), exact
N = len(primes)
assert primes[:6] == [2, 3, 5, 7, 11, 13]
eq = gt = lt = 0
first_gt = first_lt = None
for n in range(1, N - 2):          # n ≥ 1 : le premier membre canonique est ON (compilé one_le_n)
    a, b, c = primes[n], primes[n+1], primes[n+2]
    L, R = b*b, a*c                # entiers exacts
    if L == R: eq += 1
    elif L > R:
        gt += 1
        if first_gt is None: first_gt = (n, a, b, c)
    else:
        lt += 1
        if first_lt is None: first_lt = (n, a, b, c)
head = [(n, primes[n], primes[n+1], primes[n+2], ">" if primes[n+1]**2 > primes[n]*primes[n+2] else "<") for n in range(1, 11)]
# Q3 : ordre strict du fichier réel (aucune valeur utilisée)
prev = None; strict = True; count = 0
with open(ZEROS) as f:
    for line in f:
        s = line.strip()
        if not s: continue
        count += 1
        if prev is not None and not (s_float := float(s)) > prev: strict = False; break
        prev = float(s)
res = {"experiment": "E399", "limit_sieve": LIMIT, "n_primes": N, "ranks_tested": N - 3,
       "Q1_equalities": eq, "Q2_gt_amplified": gt, "Q2_lt_attenuated": lt,
       "Q2_first_gt_(n,p_n,p_n+1,p_n+2)": first_gt, "Q2_first_lt_(n,p_n,p_n+1,p_n+2)": first_lt,
       "first_ten_ranks": head, "Q3_real_zeros_count": count, "Q3_real_zeros_strictly_increasing": strict,
       "seconds": round(time.time() - t0, 2)}
json.dump(res, open("e399_results.json", "w"), indent=1)
print(json.dumps(res, indent=1))
