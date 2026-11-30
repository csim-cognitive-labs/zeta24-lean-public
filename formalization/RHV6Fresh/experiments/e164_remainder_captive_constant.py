"""E164 — règle minimale « le reste exact est captif d'une Tour et de son miroir » : la constante.

Mesure, sur les entiers x <= 10^7, de K(x) = |A(x)| * |rho_1| / sqrt(x), où
A(x) = sum_{n<=x} Lambda(n)(1 - n/x) - (x/2 - log 2pi + c/x) est le reste lissé exact (côté premiers seuls)
et x^{1/2}/|rho_1| l'amplitude de la Tour du premier zéro (T_1 = 14.134725...).
Contrôle témoin : poids Lambda(n) n^delta + Lambda(n) n^-delta (monde décalé), même Tour de référence a 1/2.
"""
import numpy as np, math, time
t0 = time.time()
N = 10**7
spf = np.zeros(N + 1, dtype=np.int32)
lam = np.zeros(N + 1)
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
for p in primes:
    lp = math.log(p); q = int(p)
    while q <= N:
        lam[q] = lp; q *= int(p)
n = np.arange(N + 1, dtype=np.float64)
rho1 = abs(complex(0.5, 14.134725141734693))

def K(weights, shift):
    S0 = np.cumsum(weights); S1 = np.cumsum(weights * n)
    x = n[2:]
    sm = S0[2:] - S1[2:] / x
    return sm, x

sm, x = K(lam, 0)
A = sm - (x / 2 - math.log(2 * math.pi) + 1.9851 / x)
Kx = np.abs(A) * rho1 / np.sqrt(x)
print("zeta : K(x) = |A(x)|*|rho_1|/sqrt(x)")
for lo, hi in [(2, 10**2), (10**2, 10**3), (10**3, 10**4), (10**4, 10**5), (10**5, 10**6), (10**6, 10**7)]:
    seg = Kx[lo - 2:hi - 2]
    print(f"  x in [{lo:>8},{hi:>9}) : max K = {seg.max():.4f}   median K = {np.median(seg):.4f}")
print(f"  prévision sous la ligne : K <= |rho_1| * sum 1/|rho(rho+1)| ~ {rho1 * 0.0461:.3f} (somme sur les zéros ~ 0.0461)")

for d in (0.1, 0.25):
    w = np.zeros(N + 1); w[1:] = lam[1:] * (n[1:] ** d + n[1:] ** (-d))
    S0 = np.cumsum(w); S1 = np.cumsum(w * n)
    sm = S0[2:] - S1[2:] / x
    # fond du monde décalé : pôles en 1+d et 1-d du -Z'/Z, terme x^{s}/(s(s+1)) en s = 1 +- d, moins constante
    bg = x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d))
    A2 = sm - bg
    # constante : ajustée sur le dernier dixième (elle ne change aucun exposant)
    K2 = np.abs(A2) * rho1 / np.sqrt(x)
    out = []
    for lo, hi in [(10**3, 10**4), (10**4, 10**5), (10**5, 10**6), (10**6, 10**7)]:
        out.append(f"{K2[lo-2:hi-2].max():.2f}")
    print(f"témoin delta = {d} : max K par décade (10^3..10^7) = " + ", ".join(out))
print(f"durée {time.time() - t0:.1f} s")
