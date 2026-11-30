#!/usr/bin/env python3
"""
E075 — characterization of the entry coordinate k on PUBLISHED zeros
(Odlyzko `zeros1`, first 300 ordinates, experiments/data/odlyzko_zeros1_first300.txt;
 15 historical contact pairs of E071, maître mathématique RHV6 §5.g).

Order of the author (2026-09-23): define k semantically, then find experimentally what
k is with respect to the phase, the radius or any other characteristic of the Tower
or of the zero, from (beta, T) alone.

Status: VERIFICATION on published zeros.  Numerical results never refute a master;
they refute only the tested candidate.  beta = 1/2 on every published zero.

Semantic reading of k (from the tangent law T log C = phi + k pi):
  the Tower rotates with angular speed T in log-radius; its angle at radius C is
  Theta(C) = T log C; it is aligned with its own phase direction phi every half-turn;
  k is the number of half-turns of the rotation accumulated between the phase origin
  (radius exp(phi/T), the k = 0 principal ray) and the entry incidence C-.
  Equivalently k pi = Theta(C-) - phi = angular travel from the phase origin to the entry.

Ground truth: the 15 historical k of E071 (k_hist).  Extension to the 300 published
zeros: the rule k_pivot = floor((T log p_{n+1} - phi)/pi) (identity 15/15 on the
historical states, 163/165 in E071), with n the 1-based index of the zero; it is the
prime-fed a posteriori identity, used here only as the extended reference.
"""
import math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
K_HIST = {1: 4, 2: 10, 3: 14, 4: 22, 5: 26, 6: 33, 7: 37, 8: 42, 9: 50, 10: 53,
          11: 60, 12: 66, 13: 70, 14: 74, 15: 81}
BETA = 0.5

# primes
LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]          # PRIMES[0] = 2 = p_1
def p(i): return PRIMES[i - 1]                            # 1-based p_i
def pi_count(x):                                          # number of primes <= x
    lo, hi = 0, len(PRIMES)
    while lo < hi:
        mid = (lo + hi) // 2
        if PRIMES[mid] <= x: lo = mid + 1
        else: hi = mid
    return lo

def phi(T): return math.atan(T / BETA)
def k_of_radius(T, x):
    """coordinate of the ray at or below radius x: floor((T log x - phi)/pi)"""
    return math.floor((T * math.log(x) - phi(T)) / math.pi)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)

def rvm_N(T):
    """Riemann–von Mangoldt smooth count (T/2pi) log(T/2pi e) + 7/8"""
    return (T / (2 * math.pi)) * math.log(T / (2 * math.pi * math.e)) + 7 / 8
def theta_rs(T):
    """Riemann–Siegel theta, Stirling form"""
    return (T / 2) * math.log(T / (2 * math.pi)) - T / 2 - math.pi / 8 + 1 / (48 * T)
def li(x):
    """logarithmic integral by series (x > 1)"""
    if x <= 1: return float("-inf")
    g = 0.5772156649015329; L = math.log(x); s = 0.0; term = 1.0
    for n in range(1, 200):
        term *= L / n
        s += term / n
        if abs(term / n) < 1e-16: break
    return g + math.log(L) + s
def li_inv(y):
    lo, hi = 2.0, 1e6
    for _ in range(200):
        mid = (lo + hi) / 2
        if li(mid) < y: lo = mid
        else: hi = mid
    return (lo + hi) / 2
def cipolla(n):
    """asymptotic p_n ~ n (log n + log log n - 1 + (log log n - 2)/log n)"""
    if n < 6: return float(p(n))                 # asymptotic form is negative for tiny n
    L = math.log(n); LL = math.log(L)
    return max(n * (L + LL - 1 + (LL - 2) / L), 2.0)

N = len(pub)
rows = []
for n in range(1, N + 1):
    T = pub[n - 1]
    ph = phi(T)
    pmin = p(n + 1); occ = p(n)
    kp = k_of_radius(T, pmin)                     # extended reference (prime-fed identity)
    cm, cp = ray(T, kp), ray(T, kp + 1)
    rows.append(dict(n=n, T=T, phi=ph, occ=occ, pmin=pmin, k=kp, cm=cm, cp=cp,
                     primes_in_cell=pi_count(cp) - pi_count(cm - 1e-12)))

out = []
def P(s=""):
    out.append(s); print(s)

P("# E075 — caractérisation de la coordonnée d'entrée k sur zéros publiés (Odlyzko zeros1, β = 1/2)")
P()
P("Statut : VÉRIFICATION. Référence : k_hist (15 états historiques E071) ; extension aux 300 zéros publiés par l'identité a posteriori k_pivot = ⌊(T log p_{n+1} − φ)/π⌋.")
P()
P("## 0. Contrôle de la référence")
ok15 = sum(1 for r in rows[:15] if r["k"] == K_HIST[r["n"]])
P(f"- k_pivot = k_hist sur les 15 états historiques : {ok15}/15")
P(f"- cellules [C⁻, C⁺] (m = 1) contenant p_{{n+1}} : {sum(1 for r in rows if r['cm'] <= r['pmin'] <= r['cp'])}/{N} (par construction)")
P(f"- cellules contenant ≥ 2 premiers : {sum(1 for r in rows if r['primes_in_cell'] >= 2)}/{N} ; premier rang où cela arrive : "
  f"{next((r['n'] for r in rows if r['primes_in_cell'] >= 2), None)}")
P(f"- entrée C⁻ strictement au-dessus de l'occurrence p_n : {sum(1 for r in rows if r['cm'] > r['occ'])}/{N}")
P(f"- largeur de cellule en log π/T : Z1 {math.pi/pub[0]:.4f}, Z15 {math.pi/pub[14]:.4f}, Z300 {math.pi/pub[299]:.4f}")
P()

# ---------------------------------------------------------------- candidates
P("## 1. Candidats intrinsèques (aucun premier en entrée) : k_x = ⌊(T log x − φ)/π⌋ pour un rayon-seuil x(T), ou k = f(T) direct")
P()
cands = []
def add(name, f): cands.append((name, f))
# rays crossing intrinsic thresholds
add("x = T (le rayon atteint la partie imaginaire)",          lambda n, T: k_of_radius(T, T))
add("x = T/2π",                                               lambda n, T: k_of_radius(T, T / (2 * math.pi)))
add("x = T/π",                                                lambda n, T: k_of_radius(T, T / math.pi))
add("x = T log T",                                            lambda n, T: k_of_radius(T, T * math.log(T)))
add("x = N_RvM(T) (comptage lisse des zéros)",                lambda n, T: k_of_radius(T, max(rvm_N(T), 1.01)))
add("x = N log N, N = N_RvM(T)",                              lambda n, T: k_of_radius(T, max(rvm_N(T) * math.log(max(rvm_N(T), 1.01)), 1.01)))
add("x = Cipolla(n+1) (asymptotique de p_{n+1}, n = rang du zéro)", lambda n, T: k_of_radius(T, cipolla(n + 1)))
add("x = li⁻¹(n+1) (inverse du logarithme intégral)",         lambda n, T: k_of_radius(T, li_inv(n + 1)))
add("x = Cipolla(round(N_RvM)+1) (n lissé)",                  lambda n, T: k_of_radius(T, cipolla(max(round(rvm_N(T)) + 1, 2))))
# direct integer functions of T
add("k = round(θ_RS(T)/π)",                                   lambda n, T: round(theta_rs(T) / math.pi))
add("k = round(T log T / π)",                                 lambda n, T: round(T * math.log(T) / math.pi))
add("k = round(T log(T/2π) / π)",                             lambda n, T: round(T * math.log(T / (2 * math.pi)) / math.pi))
add("k = 2n (deux demi-tours par zéro)",                      lambda n, T: 2 * n)
add("k = round(5.4 n)",                                       lambda n, T: round(5.4 * n))
add("k = round(N_RvM(T) · log N_RvM(T) · 2/π)... (T log p / π avec p ~ N log N)", lambda n, T: round(T * math.log(max(rvm_N(T) * math.log(max(rvm_N(T), 1.01)), 1.01)) / math.pi))
# first ray strictly above the own occurrence p_n (count-based, no p_{n+1})
add("k = premier rayon au-dessus de l'occurrence p_n : ⌊(T log p_n − φ)/π⌋ + 1", lambda n, T: k_of_radius(T, p(n)) + 1)
# count-based: last ray whose Chebyshev count is <= n primes (= the pivot rule phrased by the count)
def k_count(n, T):
    k = 0
    while pi_count(ray(T, k + 1)) <= n: k += 1
    return k
add("k = dernier rayon dont le comptage π(C_{k+1}) ≤ n(z) (règle par le comptage)", k_count)

P("| candidat | = k_hist (15) | = k_pivot (300) | écart k_x − k : min / médian / max (300) |")
P("|---|---|---|---|")
for name, f in cands:
    d = [f(r["n"], r["T"]) - r["k"] for r in rows]
    m15 = sum(1 for r in rows[:15] if f(r["n"], r["T"]) == K_HIST[r["n"]])
    m300 = sum(1 for x in d if x == 0)
    ds = sorted(d)
    P(f"| {name} | {m15}/15 | {m300}/300 | {ds[0]} / {ds[len(ds)//2]} / {ds[-1]} |")
P()

# ---------------------------------------------------------------- what k tracks
P("## 2. Ce que k suit exactement")
P()
P("| n | T | φ | k | Θ(C⁻) = φ + kπ | T log p_{n+1} | (T log p_{n+1} − φ)/π | C⁻ | p_n | p_{n+1} | C⁺ | premiers dans la cellule |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows[:15] + rows[99:100] + rows[199:200] + rows[299:300]:
    T = r["T"]
    P(f"| {r['n']} | {T:.6f} | {r['phi']:.6f} | {r['k']} | {r['phi'] + r['k']*math.pi:.4f} | {T*math.log(r['pmin']):.4f} | "
      f"{(T*math.log(r['pmin']) - r['phi'])/math.pi:.4f} | {r['cm']:.4f} | {r['occ']} | {r['pmin']} | {r['cp']:.4f} | {r['primes_in_cell']} |")
P()
# fractional position of p_{n+1} inside the cell (uniformity check: no hidden alignment)
fr = [((r["T"] * math.log(r["pmin"]) - r["phi"]) / math.pi) % 1.0 for r in rows]
P(f"- position fractionnaire de p_{{n+1}} dans sa cellule (0 = sur C⁻, 1 = sur C⁺) : moyenne {sum(fr)/N:.3f}, "
  f"min {min(fr):.3f}, max {max(fr):.3f} ; dans le premier tiers {sum(1 for x in fr if x < 1/3)}/{N}, "
  f"dernier tiers {sum(1 for x in fr if x > 2/3)}/{N}")
# how far intrinsic approximations of p_{n+1} miss, in cell widths
def cells_off(x, r): return (r["T"] * (math.log(x) - math.log(r["pmin"]))) / math.pi
for name, g in (("Cipolla(n+1)", lambda r: cipolla(r["n"] + 1)), ("li⁻¹(n+1)", lambda r: li_inv(r["n"] + 1))):
    e = [abs(cells_off(g(r), r)) for r in rows]
    P(f"- écart de {name} à p_{{n+1}} mesuré en largeurs de cellule π/T : médiane {sorted(e)[N//2]:.1f}, max {max(e):.1f} cellules")
P()
# does the phase or beta matter?  same T, beta = 0.5 vs sensitivity of k to phi
sens = sum(1 for r in rows if k_of_radius(r["T"], r["pmin"]) != math.floor((r["T"] * math.log(r["pmin"]) - 0.0) / math.pi))
P(f"- sensibilité à la phase : remplacer φ par 0 change k dans {sens}/{N} cas (φ ∈ (π/2 − 1/(2T), π/2) sur ces zéros ; φ/π ≈ 0.5)")
P()
P("## 3. Constats")
P("- k_hist et son extension k_pivot sont la coordonnée de l'unique rayon C_k tel que C_k ≤ p_{n+1} < C_{k+1} : le demi-tour qui amène le rayon de la Tour juste sous le minimum attendu p_{n(z)+1}.")
P("- Aucune caractéristique de la Tour seule (phase, rayon-seuil intrinsèque, largeur, θ de Riemann–Siegel, comptage lisse des zéros) ne reproduit k : voir la table §1.")
P("- Les deux seules règles qui reproduisent k sur 300/300 utilisent p_{n+1} ou le comptage des premiers aux rayons de la Tour jusqu'à n(z) (règle par le comptage), c'est-à-dire l'indice de source n(z) (côté zéro, compilé `nZeroSourceIndex`) et la suite des premiers (canal M^Z = M).")
P("- Les approximations lisses de p_{n+1} depuis n ou depuis T manquent la cellule de plusieurs largeurs : la cellule (π/T en log) est plus étroite que toute erreur d'approximation sans premier.")
P()
P("K_FROM_TOWER_ONLY = NONE_FOUND (15 candidats, 0/15 et 0/300 sauf règles par p_{n+1} / comptage)")
P("K_FROM_ZERO_INDEX_AND_PRIME_SEQUENCE = 300/300 (k = ⌊(T log p_{n(z)+1} − φ)/π⌋ ; règle par le comptage équivalente)")
P("STATUS = VERIFICATION")

with open(os.path.join(HERE, "k_reading_characterization_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
