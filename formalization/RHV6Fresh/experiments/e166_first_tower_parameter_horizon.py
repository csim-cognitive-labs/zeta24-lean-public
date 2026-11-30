"""E166 — ce que les seuls paramètres fixent : horizon de la première Tour (auteur, 2026-10-04).

Paramètres d'une Tour : position radiale beta, hauteur T, support |rho|. Rien d'autre.
A. Horizon garanti, borne uniforme (beta -> 1, pire cas ; pas l'horizon de la Tour) : x_h(n) = (|rho_n|/|rho_1|)^2,
   comparé au premier du raccord de la Tour n (occurrence p_n). 300 zéros publiés.
B. Même comparaison prolongée par la formule de comptage (hauteurs approchées, n <= 10^5) : rang à partir
   duquel le raccord tombe sous l'horizon.
C. Horizon exact d'une Tour hypothétique de profondeur d à la hauteur T_n : (|rho_n|/|rho_1|)^(1/d).
D. Budget d'énergie sur la ligne : somme des 1/|rho_n|^2 (300 zéros) contre la constante
   1 + gamma/2 - log(4 pi)/2 ; part de la première Tour ; décroissance terme à terme.
"""
import numpy as np, math, os, time
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
out = []
def P(s=""):
    print(s); out.append(s)

def primes_upto(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for p in range(2, int(N**0.5) + 1):
        if s[p]: s[p*p::p] = False
    return np.nonzero(s)[0]
pr = primes_upto(1_400_000)          # p_100000 = 1 299 709

rho = np.sqrt(0.25 + T**2)
# A
xh = (rho / rho[0])**2
occ = pr[:300].astype(float)
P("A. horizon garanti (borne uniforme pire cas, pas l'horizon de la Tour) contre premier du raccord, 300 zéros publiés")
for n in (2, 3, 10, 50, 100, 200, 300):
    P(f"  n={n:4d}  T={T[n-1]:9.3f}  horizon={xh[n-1]:10.2f}  occurrence p_n={int(occ[n-1]):6d}  "
      f"raccord sous l'horizon : {'oui' if occ[n-1] <= xh[n-1] else 'non'}")
P(f"  raccord sous l'horizon : {int((occ[1:] <= xh[1:]).sum())}/299 ; rapport horizon/p_n : "
  f"min {np.min(xh[1:]/occ[1:]):.3f}  max {np.max(xh[1:]/occ[1:]):.3f}")
P(f"  horizon strictement croissant avec le rang : {bool(np.all(np.diff(xh) > 0))}")

# B
def Tapprox(n):
    t = max(14.0, 2 * math.pi * n / math.log(n + 2))
    for _ in range(60):
        f = t / (2 * math.pi) * math.log(t / (2 * math.pi * math.e)) + 7 / 8 - (n - 0.5)
        fp = math.log(t / (2 * math.pi)) / (2 * math.pi)
        t -= f / fp
    return t
err = max(abs(Tapprox(n) - T[n-1]) for n in range(1, 301))
P()
P(f"B. hauteurs approchées par la formule de comptage (écart max sur les 300 publiés : {err:.2f})")
first_ok = None; last_fail = None
for n in range(2, 100001):
    h = (Tapprox(n)**2 + 0.25) / rho[0]**2
    if pr[n-1] <= h:
        if first_ok is None: first_ok = n
    else:
        last_fail = n
P(f"  premier rang où le raccord tombe sous l'horizon : {first_ok}")
P(f"  dernier rang (<= 10^5) où il est encore au-delà : {last_fail}")
for n in (1000, 10000, 100000):
    h = (Tapprox(n)**2 + 0.25) / rho[0]**2
    P(f"  n={n:6d}  T~{Tapprox(n):10.1f}  horizon={h:14.1f}  p_n={int(pr[n-1]):8d}  horizon/p_n={h/pr[n-1]:.2f}")

# C
P()
P("C. horizon exact du membre haut de profondeur d à la hauteur T_n : (|rho_n|/|rho_1|)^(1/d) ; évasion <=> x^d > |rho_n|/|rho_1|")
for d in (0.4, 0.25, 0.1, 0.05):
    row = "  d=%.2f :" % d
    for n in (2, 10, 100, 300):
        rn = math.sqrt((0.5 + d)**2 + T[n-1]**2)
        row += f"  n={n}: {(rn / rho[0])**(1/d):.3g}"
    P(row)

# D
e = 1 / rho**2
tot = 1 + 0.5772156649015329 / 2 - math.log(4 * math.pi) / 2
P()
P("D. budget d'énergie sur la ligne (somme des 1/|rho|^2, moitié supérieure)")
P(f"  constante 1 + gamma/2 - log(4 pi)/2 = {tot:.7f}")
P(f"  somme sur 300 zéros = {e.sum():.7f}  ({e.sum()/tot:.3f} du total)")
P(f"  première Tour = {e[0]:.7f}  = {e[0]/tot:.4f} du total ; deux premières {e[:2].sum()/tot:.4f} ; dix premières {e[:10].sum()/tot:.4f}")
P(f"  décroissance stricte terme à terme : {bool(np.all(np.diff(e) < 0))}")
P(f"  somme de toutes les Tours suivantes / première Tour = {(tot - e[0]) / e[0]:.3f}")
P()
P(f"durée {time.time() - t0:.1f} s")
open(os.path.join(HERE, "e166_first_tower_parameter_horizon_output.md"), "w").write(
    "# E166 — horizon de la première Tour par les seuls paramètres\n\n```\n" + "\n".join(out) + "\n```\n")
