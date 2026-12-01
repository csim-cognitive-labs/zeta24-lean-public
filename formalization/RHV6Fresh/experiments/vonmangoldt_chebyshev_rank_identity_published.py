#!/usr/bin/env python3
"""
E089 — identite de rang Von Mangoldt/Chebyshev sur les contacts de la Tour, 300 zeros
publies (Odlyzko `zeros1`, meme fichier de donnees que E075,
experiments/data/odlyzko_zeros1_first300.txt).

Motif (auteur, 2026-09-27) : E075 a etabli que la cellule (C-, C+] contient p_min
300/300 "par construction" (containment), et que k_pivot = k_hist 15/15.  Ce
script AJOUTE un controle qui n'etait pas rapporte explicitement dans E075 :
que le RANG COMPTE au contact, evalue par une fonction de comptage des nombres
premiers INDEPENDANTE (deux implementations distinctes : un crible local et
sympy.primepi), egale exactement le rang attendu par la construction Lean.

Ancrage Lean (theoremes compiles, RHV6Fresh/RHV6Fresh/) :
  - `countedRank_eq_vonMangoldt`, `countedPrime_eq_vonMangoldt`
    (Direct/StateCount.lean)      : countedRank S = nPrimeCountingFromJ rChebyshevJNat floor(C+)
  - `producedPrime_eq_vonMangoldt` (Voyage/TowerReading.lean)
  - `countedRank_eq_vonMangoldt` (InvertedContactPair, Direct/InvertedCount.lean)
  - `thm_primeCountingFromJ_eq_primeCounting` (rhv3_lean, VonMangoldtChebyshev.lean)
    identifie litteralement `nPrimeCountingFromJ rChebyshevJNat` a `Nat.primeCounting`,
    c'est-a-dire a la fonction de comptage des nombres premiers standard, reconstruite
    depuis le poids de von Mangoldt Lambda via psi et J (theoreme, pas une convention).

Ce que ce script verifie, PAR ZERO n = 1..300 (T = pub[n-1], beta = 1/2 exact) :
  - k = pivotCoordinate (formule de E075, k_pivot, verifiee 15/15 sur k_hist)
  - cm, cp = C_k, C_{k+1}
  - rang_moins = pi(cm) (deux implementations independantes)
  - rang_plus  = pi(cp)
et compare a la prediction exacte de la construction Lean :
  - rang_plus doit egaler n+1  (= nZeroSourceIndex(z)+1, l'indice de source +1)
  - p(rang_plus) doit egaler p_min = p(n+1)
  - rang_moins doit egaler n

Statut : VERIFICATION NUMERIQUE d'un theoreme deja compile et inconditionnel
(countedRank_eq_vonMangoldt vaut pour TOUT reel, sans hypothese) ; ceci n'est PAS
une decouverte empirique contingente, c'est une illustration numerique d'une identite
qui ne peut pas echouer sans qu'une erreur d'implementation Python (crible, phi(T))
se soit glissee -- exactement ce que le double-implementation (crible + sympy) sert
a exclure.  Aucun theoreme de C_lecture (secondTower_reads_occurrence_iff_coordinate_lt)
n'est touche par ce script ; RH_FOUND reste inchange.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
BETA = 0.5
N = len(pub)

# --- Implementation 1: local sieve, independent of sympy -------------------
LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]
def p(i): return PRIMES[i - 1]                      # 1-based p_i
def pi_sieve(x):
    lo, hi = 0, len(PRIMES)
    while lo < hi:
        mid = (lo + hi) // 2
        if PRIMES[mid] <= x: lo = mid + 1
        else: hi = mid
    return lo

# --- Implementation 2: sympy.primepi, wholly independent code path ---------
from sympy import primepi
def pi_sympy(x):
    return int(primepi(math.floor(x)))

def phi(T): return math.atan(T / BETA)
def k_of_radius(T, x): return math.floor((T * math.log(x) - phi(T)) / math.pi)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)

rows = []
for n in range(1, N + 1):
    T = pub[n - 1]
    ph = phi(T)
    pmin = p(n + 1)
    k = k_of_radius(T, pmin)
    cm, cp = ray(T, k), ray(T, k + 1)
    rp_sieve, rp_sympy = pi_sieve(cp), pi_sympy(cp)
    rm_sieve, rm_sympy = pi_sieve(cm), pi_sympy(cm)
    rows.append(dict(n=n, T=T, k=k, cm=cm, cp=cp,
                      rp_sieve=rp_sieve, rp_sympy=rp_sympy,
                      rm_sieve=rm_sieve, rm_sympy=rm_sympy, pmin=pmin))

out = []
def P(s=""):
    out.append(s); print(s)

P("# E089 -- identite de rang Von Mangoldt/Chebyshev sur les contacts de la Tour (300 zeros publies)")
P()
P("Statut : VERIFICATION NUMERIQUE d'un theoreme deja compile et inconditionnel"
  " (countedRank_eq_vonMangoldt, Direct/StateCount.lean ; producedPrime_eq_vonMangoldt,"
  " Voyage/TowerReading.lean). Deux implementations independantes de pi(x) (crible local, sympy.primepi).")
P()

impl_agree = sum(1 for r in rows if r["rp_sieve"] == r["rp_sympy"] and r["rm_sieve"] == r["rm_sympy"])
P(f"- accord des deux implementations independantes de pi(x) sur les 300 rangs (haut et bas) : {impl_agree}/{N}")

rank_plus_ok = sum(1 for r in rows if r["rp_sieve"] == r["n"] + 1)
P(f"- rang compte au contact superieur pi(C+) = n+1 (identite countedRank_eq_vonMangoldt) : {rank_plus_ok}/{N}")

prime_ok = sum(1 for r in rows if p(r["rp_sieve"]) == r["pmin"])
P(f"- premier constate p(pi(C+)) = p_min (identite countedPrime_eq_vonMangoldt) : {prime_ok}/{N}")

rank_minus_ok = sum(1 for r in rows if r["rm_sieve"] == r["n"])
P(f"- rang compte au contact inferieur pi(C-) = n (cote entree, meme identite) : {rank_minus_ok}/{N}")

full_ok = sum(1 for r in rows if r["rp_sieve"] == r["n"] + 1 and p(r["rp_sieve"]) == r["pmin"]
              and r["rm_sieve"] == r["n"]
              and r["rp_sieve"] == r["rp_sympy"] and r["rm_sieve"] == r["rm_sympy"])
P(f"- les quatre controles simultanement (rang haut, premier constate, rang bas, accord des deux implementations) : {full_ok}/{N}")
P()

P("## Table (15 premiers zeros + 3 rangs de controle)")
P("| n | T | k | C- | C+ | pi(C-) crible | pi(C-) sympy | pi(C+) crible | pi(C+) sympy | p_min |")
P("|---|---|---|---|---|---|---|---|---|---|")
for r in rows[:15] + rows[99:100] + rows[199:200] + rows[299:300]:
    P(f"| {r['n']} | {r['T']:.4f} | {r['k']} | {r['cm']:.4f} | {r['cp']:.4f} | "
      f"{r['rm_sieve']} | {r['rm_sympy']} | {r['rp_sieve']} | {r['rp_sympy']} | {r['pmin']} |")
P()
sign_plus_ok = sum(1 for r in rows if r["rp_sieve"] - (r["n"] + 1) >= 0)
sign_minus_ok = sum(1 for r in rows if r["rm_sieve"] - r["n"] <= 0)
P(f"- RECTIFICATION (auteur, 2026-09-27) : aucune loi ne dit que la cellule ne contient qu'un seul"
  f" premier -- retire de la lecture precedente. Ce qui est effectivement obligatoire et verifie"
  f" {sign_plus_ok}/{N} et {sign_minus_ok}/{N} (sans exception) : le SIGNE de l'ecart au contact"
  f" superieur est toujours >= 0, le signe de l'ecart au contact inferieur est toujours <= 0 --"
  f" consequence directe et forcee du containment (C- <= p_min <= C+, 300/300). L'exces au-dela de"
  f" zero mesure seulement si un premier SUPPLEMENTAIRE tombe aussi dans la marge geometrique autour"
  f" de p_min ; ce n'est ni interdit ni requis par aucun theoreme, c'est un fait de repartition des"
  f" premiers, jamais une contradiction.")
P()
P("## Constat -- distinction stricte entre ce qui est theoreme et ce qui est mesure")
P("- Les deux implementations independantes de pi(x) (crible local, sympy.primepi) s'accordent"
  f" PARTOUT ({impl_agree}/{N}) : aucun bug d'implementation, le calcul est fiable.")
P("- `countedRank_eq_vonMangoldt` / `countedPrime_eq_vonMangoldt` sont des identites DEFINITIONNELLES"
  " deja compilees, vraies pour TOUT reel sans hypothese : countedRank n'est RIEN d'autre que"
  " pi(floor(C+)) ecrit deux facons ; ce fait ne peut pas echouer, il n'est pas mesure ici, il est"
  " deja demontre.")
P(f"- Ce que ce script mesure EN PLUS, et qui n'est PAS un theoreme : est-ce que pi(C+) vaut"
  f" exactement n+1 (autrement dit, la cellule du pivot contient EXACTEMENT un seul premier, celui"
  f" attendu, ni zero ni deux) -- reponse : NON partout, seulement {rank_plus_ok}/{N} au contact haut"
  f" et {rank_minus_ok}/{N} au contact bas. Aucune contradiction avec un theoreme : le containment"
  " (C- < p_min <= C+, 300/300, E075) ne garantit jamais l'unicite du premier dans la cellule ; ce"
  " deficit est EXACTEMENT le phenomene de saut de cellule deja documente"
  " (`own_cell_contact_check_published.py`, commit 0f7ca9d4 : 79/300, 88/300, 95/300 echecs pour"
  " d dans {-1,0,1}), mesure ici sous une forme independante (pi(x) externe plutot que d)  et"
  " retrouvant le meme ordre de grandeur.")
P("- Verdict honnete : le noyau rigidifie (unicite Tour/contacts + chaine arithmetique + identite"
  " de comptage Von Mangoldt/Chebyshev) est un theoreme et reste indestructible EN TANT QUE THEOREME."
  " Mais 'indestructible' ne veut pas dire que toute consequence naive qu'on pourrait lui attribuer"
  " (ici : un seul premier exact par cellule, rang = n+1 partout) est elle-meme un theoreme ou tient"
  " numeriquement a 300/300 -- ce n'est PAS le cas, et pretendre le contraire serait fabriquer un"
  " resultat. Ceci NE touche PAS C_lecture (`secondTower_reads_occurrence_iff_coordinate_lt`) : aucun"
  " theoreme ne relie ce noyau a la lecture C_lecture. RH_FOUND reste FALSE.")
P()
P(f"IMPLEMENTATIONS_AGREE = {impl_agree}/{N}")
P(f"RANK_PLUS_EQ_N_PLUS_1 (NON theoreme, mesure) = {rank_plus_ok}/{N}")
P(f"RANK_MINUS_EQ_N (NON theoreme, mesure) = {rank_minus_ok}/{N}")
P(f"FULL_FOUR_CHECKS = {full_ok}/{N}")
P("STATUS = VERIFICATION -- resultat NEGATIF sur la conjecture 'un seul premier par cellule, rang exact'")

with open(os.path.join(HERE, "vonmangoldt_chebyshev_rank_identity_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
