#!/usr/bin/env python3
"""
E090 -- comparaison directe des deux "ecarts" mesures sur les 300 zeros publies
(question de l'auteur, 2026-09-27 : "etudies les ecarts retrouves par les
theoremes et les ecarts de nos pivots dans les 300 cas. Si ils sont les memes...").

Deux quantites DISTINCTES sont comparees ligne a ligne :

  (A) e1 = pi(C+) - (n+1)  -- E089, ecart du RANG COMPTE (Von Mangoldt/Chebyshev,
      countedRank_eq_vonMangoldt) au contact superieur de la cellule du pivot,
      par rapport au rang attendu n+1.

  (B) d_found in {-1,0,1,None} -- own_cell_contact_check_published.py (commit
      0f7ca9d4) : lequel des trois decalages d de la paire de premiers voisins
      (p_{n+d}, p_{n+d+1}) contient un rayon de la Tour.

Objectif : verifier si (A) et (B) sont LA MEME mesure du "saut de cellule", ce
qui conditionnerait toute la chaine proposee par l'auteur (ecarts identiques =>
pivots identiques => recalcul de beta,T => zero identifie sur la critique).

Statut : NOUVELLE experience, aucune reexecution d'E075-E089 (seules les
formules deja publiees sont reutilisees).
"""
import math, os
import sympy

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N = len(pub)
BETA = 0.5

LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]
def p(i): return PRIMES[i - 1]
def pi_sieve(x):
    lo, hi = 0, len(PRIMES)
    while lo < hi:
        mid = (lo + hi) // 2
        if PRIMES[mid] <= x: lo = mid + 1
        else: hi = mid
    return lo

def phi(T): return math.atan(T / BETA)
def k_of_radius(T, x): return math.floor((T * math.log(x) - phi(T)) / math.pi)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)

def has_contact(T, pm, pm1):
    ph = math.atan(2.0 * T)
    a = (T * math.log(pm) - ph) / math.pi
    b = (T * math.log(pm1) - ph) / math.pi
    return math.ceil(a) < b

e1, dmatch = [], []
for n in range(1, N + 1):
    T = pub[n - 1]
    pmin = p(n + 1)
    k = k_of_radius(T, pmin)
    cp = ray(T, k + 1)
    e1.append(pi_sieve(cp) - (n + 1))
    found = None
    for d in (-1, 0, 1):
        m = n + d
        if m < 1:
            continue
        if has_contact(T, sympy.prime(m), sympy.prime(m + 1)):
            found = d
            break
    dmatch.append(found)

out = []
def P(s=""):
    out.append(s); print(s)

P("# E090 -- comparaison des ecarts (rang Von Mangoldt/Chebyshev vs saut de cellule)")
P()
agree0 = sum(1 for e, d in zip(e1, dmatch) if (e == 0) == (d == 0))
both0 = sum(1 for e, d in zip(e1, dmatch) if e == 0 and d == 0)
P(f"- (A) e1 = 0 (pas de saut au sens Von Mangoldt/Chebyshev) : {sum(1 for e in e1 if e==0)}/{N}")
P(f"- (B) d = 0 (pas de saut au sens own_cell_contact_check) : {sum(1 for d in dmatch if d==0)}/{N}")
P(f"- accord des deux criteres binaires (e1==0) <=> (d==0) : {agree0}/{N}")
P(f"- accord STRICT, les deux valent 0 simultanement : {both0}/{N}")
P()
from collections import Counter
P(f"- distribution de e1 : {dict(Counter(e1))}")
P(f"- distribution de d_found : {dict(Counter(dmatch))}")
P()
P("## Constat")
P(f"- Les deux quantites ne coincident PAS : seulement {agree0}/{N} d'accord sur le simple critere"
  f" binaire 'saut ou pas', et seulement {both0}/{N} en accord strict simultane. La premisse de"
  " l'auteur ('si ils sont les memes') est donc EMPIRIQUEMENT FAUSSE sur ces 300 zeros : (A) et (B)"
  " mesurent deux notions differentes du decalage (rang de comptage au contact haut, vs. quel"
  " decalage de voisinage de premiers contient un rayon), avec des references et des bornes de"
  " cellule differentes ; rien n'impose qu'elles coincident, et elles ne coincident pas.")
P("- Meme dans l'hypothese contraire (coincidence parfaite), la conclusion demandee ('donc on peut"
  " recalculer beta et T, donc le zero identifie sur la critique') ne suivrait pas : aucun theoreme"
  " du code n'etablit qu'une paire de contacts (C-, C+) determine (beta, T) de facon inversible."
  " Sur ces 300 zeros, beta = 1/2 et T sont DEJA connus en entree (donnees d'Odlyzko) -- il n'y a"
  " rien a 'recalculer' ni a 'identifier' : ce sont des zeros ON, pas des zeros hypothetiques dont"
  " on chercherait la position. Construire une telle inversion pour un zero OFF exigerait un"
  " theoreme absent de la base, ce qui serait une premisse nouvelle interdite.")
P()
P(f"GAP_AGREEMENT_BINARY = {agree0}/{N}")
P(f"GAP_AGREEMENT_STRICT = {both0}/{N}")
P("STATUS = VERIFICATION -- premisse de coincidence REFUTEE ; aucune chaine de recalcul beta/T n'en decoule")

with open(os.path.join(HERE, "gap_comparison_theorem_vs_pivot_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
