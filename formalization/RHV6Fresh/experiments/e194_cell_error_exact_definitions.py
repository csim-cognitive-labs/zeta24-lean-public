"""E194 — mesures recalculées depuis les définitions Lean exactes (Terminal/PrimeCellError.lean).
Conventions : S(N) = Σ_{3<p<N} log p (N − p) (p < N strict) ; E(N) = S(N) − N²/2 ;
ϑ₃(M) = Σ_{3<p≤M} log p (M inclus) ; p_k = nth Prime k (p_0 = 2, p_2 = 5) ; cellule [p_k, p_{k+1}].
Contrôles : pas exact, identité de cellule, composition 12/24/36, décomposition cumulée (E(5) = −25/2), planchers 3m.
Mesures (observations, aucune borne) : |E|/N^{3/2}, sup |ϑ₃(M) − M|/M^{1/2}, signes des fenêtres, accumulation."""
import math, sys
LIM = 2_000_000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(range(i*i, LIM + 1, i)))
P = [i for i in range(LIM + 1) if sieve[i]]
# E(N) et ϑ₃(M) par le pas exact, vérifiés contre la définition directe en quelques points
theta = [0.0] * (LIM + 1); E = [0.0] * (LIM + 2)
t = 0.0
for M in range(LIM + 1):
    if M > 3 and sieve[M]: t += math.log(M)
    theta[M] = t
S = 0.0
for N in range(LIM + 1):
    E[N] = S - N * N / 2
    S += theta[N]          # S(N+1) = S(N) + ϑ₃(N)
ok = True
def S_direct(N): return sum(math.log(p) * (N - p) for p in P if 3 < p < N)
for N in (0, 1, 5, 6, 47, 1000, 20011):
    d = S_direct(N) - N * N / 2
    ok &= abs(d - E[N]) <= 1e-6 * max(1, abs(d))
print("PAS EXACT (E direct = E récurrent)", "PASS" if ok else "FAIL")
print("E(5) = −25/2", "PASS" if abs(E[5] + 12.5) < 1e-12 else "FAIL")
# identité de cellule
bad = 0
for k in range(len(P) - 1):
    a, b = P[k], P[k + 1]
    if b > LIM: break
    inc = (b - a) * theta[a] - (b * b - a * a) / 2
    if abs(E[b] - E[a] - inc) > 1e-6 * max(1, abs(inc)): bad += 1
print("IDENTITÉ DE CELLULE", "PASS" if bad == 0 else f"FAIL {bad}")
# fenêtres 12/24/36 : composition, planchers, signes, accumulation
for m in (12, 24, 36):
    floor_bad = 0; pos = neg = 0; incs = []
    for k in range(2, len(P) - m, m):
        if P[k + m] > LIM: break
        if P[k + m] - P[k] < 3 * m: floor_bad += 1
        w = E[P[k + m]] - E[P[k]]; incs.append(w)
        pos += w > 0; neg += w < 0
    acc = sum(incs); direct = E[P[2 + m * len(incs)]] - E[5]
    print(f"m={m}: plancher 3m {'PASS' if floor_bad == 0 else 'FAIL'} ; fenêtres {len(incs)} ; "
          f"accrois. >0 : {pos}, <0 : {neg} ; somme des fenêtres = accroissement total : "
          f"{'PASS' if abs(acc - direct) <= 1e-6 * abs(direct) else 'FAIL'} ; Σ|ΔE_w| / |ΣΔE_w| = "
          f"{sum(abs(x) for x in incs) / abs(acc):.3f}")
print("MESURES (objet du but, observation) :")
for N in (15, 47, 200, 2000, 20000, 200000, 2000000):
    print(f"  N={N}: E={E[N]:.4g}, E/N^1.5={E[N] / N ** 1.5:.4f}")
for cut in (10**3, 10**4, 10**5, 10**6, 2 * 10**6):
    r = max(abs(theta[M] - M) / M ** 0.5 for M in range(1, cut + 1))
    rs = max((theta[M] - M) / M ** 0.5 for M in range(1, cut + 1))
    print(f"  M≤{cut}: sup|ϑ₃−M|/√M = {r:.4f} ; sup (ϑ₃−M)/√M = {rs:.4f}")
