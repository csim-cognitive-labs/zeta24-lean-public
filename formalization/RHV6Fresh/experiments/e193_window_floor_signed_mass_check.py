"""E193 (2026-10-11) : vérification d'un texte collé (fenêtres de 12 transitions, plancher 42, table ψ(x) − x,
rapports |E(N)|/N^2, N^1.5). Calcul exact en flottants double ; aucune affirmation asymptotique."""
import math
from sympy import primerange, primepi
P = list(primerange(2, 2_000_001))
# 1. écarts après 3
gaps = [b - a for a, b in zip(P[2:], P[3:])]
print("min écart p>3 :", min(gaps), " tous pairs :", all(g % 2 == 0 for g in gaps))
# 2. plancher de 12 transitions (13 premiers consécutifs > 3), jusqu'à 100000 et 2e6
Q = [p for p in P if p > 3]
def floor12(lim):
    best = None
    for i in range(len(Q) - 12):
        if Q[i + 12] > lim: break
        w = Q[i + 12] - Q[i]
        if best is None or w < best[0]: best = (w, Q[i])
    return best
print("plancher 12 transitions ≤1e5 :", floor12(100_000), " ≤2e6 :", floor12(2_000_000))
# minimum hors des petits premiers (fenêtres commençant après 13)
best = min((Q[i+12]-Q[i], Q[i]) for i in range(len(Q)-12) if Q[i] > 13)
print("plancher 12 transitions, départ > 13 :", best)
print("plancher compilé WindowProgression (m pair) : 3m =", 36)
# 3. table ψ(x) − x aux premiers du groupe
def psi(x):
    s = 0.0
    for p in P:
        if p > x: break
        k = p
        while k <= x: s += math.log(p); k *= p
    return s
G = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
for x in G:
    v = psi(x); print(f"x={x:3d} ψ={v:7.3f} ψ−x={v-x:+.3f} /√x={(v-x)/math.sqrt(x):+.3f}")
# 4. E(N) : objet du but :266 = Σ_{3<p<N} log p (N − p) − N²/2 (premiers seuls, bord exclu)
#    et la version ψ (toutes puissances, n < N) pour comparaison
import bisect
def E_goal(N):
    return sum(math.log(p) * (N - p) for p in P if 3 < p < N) - N * N / 2
def E_psi(N):
    s = 0.0
    for p in P:
        if p >= N: break
        k = p
        while k < N: s += math.log(p) * (N - k); k *= p
    return s - N * N / 2
for N in [15, 47, 200, 2000, 20000, 200000]:
    a, b = E_goal(N), E_psi(N)
    print(f"N={N:6d} but: E={a:+.4g} |E|/N²={abs(a)/N**2:.4f} |E|/N^1.5={abs(a)/N**1.5:.4f} | "
          f"ψ-masse: |E|/N²={abs(b)/N**2:.4f} |E|/N^1.5={abs(b)/N**1.5:.4f}")
