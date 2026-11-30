"""E165 — hiérarchie de Tour à Tour, raccord par raccord (auteur, 2026-10-03).

A. 300 zéros publiés (Odlyzko), passage n -> n+1, raccord M = p_{n+1} : rapport d'énergie au raccord
   |rho_n|/|rho_{n+1}|, rapport des pas T_n/T_{n+1}, rapport des vitesses de rotation T_{n+1}/T_n,
   avance du décalage de phase arctan(2T), écart de hauteur.
B. Enveloppe de la première Tour : |rho_1|/|rho_n| ; part du premier zéro dans la somme des amplitudes
   et dans la somme des énergies (coefficients du reste lissé 1/|rho(rho+1)|).
C. Lecture depuis les premiers seuls : amplitude du reste lissé exact A(x)/sqrt(x) à la fréquence T_n
   (x <= 10^7, aucune donnée de zéro autre que la fréquence testée), comparée à 1/|rho_n(rho_n+1)|.
D. Paire hypothétique de même hauteur (beta = 1/2 -+ d) aux mêmes raccords : énergie renversée, pas conservé.
"""
import numpy as np, math, os, time
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
N = 10**7
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
out = []
def P(s=""):
    print(s); out.append(s)

# A
rho = np.sqrt(0.25 + T**2)
er = rho[:-1] / rho[1:]; pr = T[:-1] / T[1:]; vr = T[1:] / T[:-1]
dphi = np.arctan(2 * T[1:]) - np.arctan(2 * T[:-1]); dT = np.diff(T)
P("A. 299 passages entre Tours en ligne successives")
P(f"  énergie au raccord (arrivée/départ)   : max {er.max():.6f}  min {er.min():.6f}   < 1 sur {int((er < 1).sum())}/299")
P(f"  pas des contacts (arrivée/départ)     : max {pr.max():.6f}  min {pr.min():.6f}   < 1 sur {int((pr < 1).sum())}/299")
P(f"  vitesse de rotation (arrivée/départ)  : min {vr.min():.6f}  max {vr.max():.6f}   > 1 sur {int((vr > 1).sum())}/299")
P(f"  décalage de phase arctan(2T)          : avance > 0 sur {int((dphi > 0).sum())}/299")
P(f"  écart de hauteur moyen : passages 1-50 {dT[:50].mean():.3f} ; 100-150 {dT[100:150].mean():.3f} ; 250-299 {dT[250:].mean():.3f}")
# B
c = 1 / (rho * np.sqrt(2.25 + T**2))
Tn = T[-1]
tail_amp = (math.log(Tn / (2 * math.pi)) + 1) / (2 * math.pi * Tn)          # int_T^inf log(t/2pi)/(2pi t^2) dt
tail_en = (math.log(Tn / (2 * math.pi)) + 1 / 3) / (6 * math.pi * Tn**3)
P("B. Enveloppe de la première Tour")
for k in (2, 10, 100, 300):
    P(f"  rayon de la Tour {k:>3} / rayon de la Tour 1 (même point de l'axe premier) : {rho[0] / rho[k-1]:.5f}")
P(f"  part du premier zéro : amplitudes {c[0] / (c.sum() + tail_amp):.3f} ; énergies {c[0]**2 / ((c**2).sum() + tail_en):.3f}")
P(f"  somme de toutes les amplitudes / amplitude de la première : {(c.sum() + tail_amp) / c[0]:.2f}")
# C
lam = np.zeros(N + 1)
for p in primes:
    lp = math.log(p); q = int(p)
    while q <= N:
        lam[q] = lp; q *= int(p)
n = np.arange(N + 1, dtype=np.float64)
def spectrum(w, const, d=0.0):
    S0 = np.cumsum(w); S1 = np.cumsum(w * n)
    x = n[100:]; A = S0[100:] - S1[100:] / x - const(x)
    f = A / np.sqrt(x) / x; u = np.log(x); L = u[-1] - u[0]
    return np.array([abs(np.sum(f * np.exp(-1j * t * u))) / L for t in T[:12]])
sp = spectrum(lam, lambda x: x / 2 - math.log(2 * math.pi))
P("C. Amplitude du reste exact lue depuis les premiers seuls, à la fréquence de chaque Tour (x de 10^2 à 10^7)")
P("   n    T_n      mesurée     1/|rho(rho+1)|   mesurée/prévue   mesurée/mesurée(1)")
for k in range(12):
    P(f"  {k+1:>2}  {T[k]:7.3f}   {sp[k]:.6f}    {c[k]:.6f}        {sp[k]/c[k]:.3f}            {sp[k]/sp[0]:.3f}")
P(f"  la première Tour porte la plus grande amplitude mesurée : {bool(sp[0] == sp.max())} ; décroissance stricte sur les 12 : {bool(np.all(np.diff(sp) < 0))}")
# D
P("D. Paire hypothétique de même hauteur aux mêmes raccords (membre gauche 1/2 - d -> membre droit 1/2 + d)")
for d in (0.05, 0.1, 0.25, 0.4):
    M = primes[1:301].astype(float)
    r = M**(2 * d) * np.sqrt((0.5 - d)**2 + T**2) / np.sqrt((0.5 + d)**2 + T**2)
    P(f"  d = {d:<4} : énergie au raccord (arrivée/départ) min {r.min():.3f} max {r.max():.3f} ; > 1 sur {int((r > 1).sum())}/300 ; pas : rapport 1 exactement ; vitesse : rapport 1 exactement")
P(f"durée {time.time() - t0:.1f} s")
open(os.path.join(HERE, "e165_tower_to_tower_hierarchy_output.md"), "w").write("```\n" + "\n".join(out) + "\n```\n")
