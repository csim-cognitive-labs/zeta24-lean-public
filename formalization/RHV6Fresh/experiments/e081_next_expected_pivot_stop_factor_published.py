#!/usr/bin/env python3
"""
E081 — le « prochain pivot attendu » comme facteur d'arrêt de k : exactitude et circularité
(ordre de l'auteur, 2026-09-23 : « il faut établir le prochain pivot attendu pour trouver le facteur d'arrêt de k ;
vois si c'est circulaire ou pas »).

Règle de l'auteur : le membre algébrique authentique q sélectionne la cellule qui le contient, C_k < q ≤ C_{k+1},
donc k = ⌈(T log q − φ)/π⌉ − 1 ; le pivot est le prochain premier attendu q = p_min(z) = p_{n(z)+1} (Z1 : q = 3, k = 4).

Zéros : Odlyzko zeros1, 300 premiers zéros publiés (β = 1/2).  Aucun zéro synthétique.  Aucun zéro hors ligne évalué :
la conséquence au miroir est l'algèbre de la règle, compilée hors bibliothèque dans experiments/lean/e081_pivot_rule_audit.lean.
Statut : VÉRIFICATION.  Aucun maître modifié.
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e081_next_expected_pivot_stop_factor_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300
BETA = 0.5
K_HIST = {1:4,2:10,3:14,4:22,5:26,6:33,7:37,8:42,9:50,10:53,11:60,12:66,13:70,14:74,15:81}

def primes_upto(N):
    s = bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR = primes_upto(2500)                       # PR[0] = 2 = p_1 ; p_n = PR[n-1]
def phi(T, b=BETA): return math.atan(T/b)
def ray(T, k, b=BETA): return math.exp((phi(T,b)+k*math.pi)/T)
def position(T, q, b=BETA): return (T*math.log(q) - phi(T,b))/math.pi   # demi-tours depuis C_0
def k_pivot(T, q): return math.ceil(position(T, q)) - 1                  # règle de l'auteur : C_k < q ≤ C_{k+1}
def k_floor(T, q): return math.floor(position(T, q))                     # forme E075 : C_k ≤ q < C_{k+1}
def pmin(n): return PR[n]                                                # p_{n+1}
def occ(n): return PR[n-1]                                               # p_n

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E081 — le « prochain pivot attendu » comme facteur d'arrêt de k : exactitude et circularité (Odlyzko zeros1, 300 zéros publiés)")
P()
P("## A. Les nombres de l'auteur pour Z1 (pivot q = 3)")
P()
T1 = pub[0]
pos1 = position(T1, 3)
P(f"- T = {T1:.12f}, φ = atan(2T) = {phi(T1):.12f}")
P(f"- position du pivot : (T log 3 − φ)/π = {pos1:.10f} (auteur : 4.4541565649) ; k = ⌈·⌉ − 1 = {k_pivot(T1,3)} (auteur : 4)")
P(f"- C_4 = {ray(T1,4):.12f} (auteur : 2.711958785357), C_5 = {ray(T1,5):.12f} (auteur : 3.386956682246) ; C_4 < 3 ≤ C_5 : {ray(T1,4) < 3 <= ray(T1,5)}")
P(f"- origine C_0 = {ray(T1,0):.6f}, C_1 = {ray(T1,1):.6f} ; inversion T = π/log(C_1/C_0) = {math.pi/math.log(ray(T1,1)/ray(T1,0)):.12f}, β = T/tan(T log C_0) = {T1/math.tan(T1*math.log(ray(T1,0))):.12f}")
P()

P("## B. Exactitude de la règle sur les zéros publiés (le pivot est p_min(z_n) = p_{n+1})")
P()
kp = [k_pivot(pub[n-1], pmin(n)) for n in range(1, 301)]
kf = [k_floor(pub[n-1], pmin(n)) for n in range(1, 301)]
dist_int = min(abs(position(pub[n-1], pmin(n)) - round(position(pub[n-1], pmin(n)))) for n in range(1, 301))
P(f"- k_pivot = ⌈(T log p_{{n+1}} − φ)/π⌉ − 1 égal à la forme E075 ⌊·⌋ : {sum(a==b for a,b in zip(kp,kf))}/300 (aucune position entière : distance minimale à un entier {dist_int:.2e}).")
hits15 = sum(kp[n-1] == K_HIST[n] for n in range(1, 16))
P(f"- k_pivot = k_hist sur les 15 états publiés : {hits15}/15.")
P()
P("| n | T | p_n (Occ) | p_{n+1} (pivot) | position | k_pivot | k_hist | C_k | C_{k+1} |")
P("|---|---|---|---|---|---|---|---|---|")
for n in range(1, 16):
    T = pub[n-1]; k = kp[n-1]
    P(f"| {n} | {T:.6f} | {occ(n)} | {pmin(n)} | {position(T,pmin(n)):.4f} | {k} | {K_HIST[n]} | {ray(T,k):.4f} | {ray(T,k+1):.4f} |")
P()

P("## C. Ce que la règle rend vrai par construction lorsque le pivot est p_{n+1} (voir F pour un pivot distinct)")
P()
inCell = sum(ray(pub[n-1], kp[n-1]) < pmin(n) <= ray(pub[n-1], kp[n-1]+1) for n in range(1, 301))
r1 = sum(pmin(n) <= ray(pub[n-1], kp[n-1]+1) for n in range(1, 301))
clect = sum(occ(n) <= ray(pub[n-1], kp[n-1]+1) for n in range(1, 301))
occInCell = sum(ray(pub[n-1], kp[n-1]) < occ(n) for n in range(1, 301))
nprimes = [sum(1 for p in PR if ray(pub[n-1], kp[n-1]) < p <= ray(pub[n-1], kp[n-1]+1)) for n in range(1, 301)]
P(f"- C_k < p_{{n+1}} ≤ C_{{k+1}} : {inCell}/300 (définition de la règle).")
P(f"- R₁ « p_min(z) ≤ C⁺ » : {r1}/300 — vraie par définition de la règle lorsque q = p_{n+1} (automatique ; rectifié en F).")
P(f"- C_lecture « Occ(z) ≤ C⁺ » : {clect}/300 — vraie par construction (p_n < p_{{n+1}} ≤ C⁺).")
P(f"- l'occurrence p_n est elle-même dans la cellule (C_k, C_{{k+1}}] : {occInCell}/300 ; nombre de premiers dans la cellule : min {min(nprimes)}, médiane {int(np.median(nprimes))}, max {max(nprimes)}.")
P()

P("## D. Conséquence au miroir (algèbre de la règle ; aucun zéro hors ligne évalué)")
P()
P("- Deux Tours, même mécanisme depuis chaque couple : l'état de w est la cellule contenant p_min(w). Pour le miroir z* d'un zéro z avec β < 1/2 :")
P("  p_min(z) ≤ Occ(z*) < p_min(z*) ≤ C⁺(z*)   (ordre z ≺ z* compilé `expectedMinimum_le_mirror_occurrence` ; `occurrence_lt_expected` ; règle).")
P("  Donc p_min(z) est ATTEINT à la Tour du miroir : le verrou terminal V = « C⁺(z*) < p_min(z) » est réfuté par la règle, pour tout couple hors ligne.")
P("- Variante « même référence » (pivot du miroir = p_min(z)) : C⁺(z*) ≥ p_min(z), V réfutée de même. Tout pivot q* ≥ p_min(z) réfute V.")
P("- Compilé sans hypothèse ni RH : experiments/lean/e081_pivot_rule_audit.lean (`pivotRule_R1`, `pivotRule_C_lecture`, `pivotRule_negates_lock`, `pivotRule_constats` ; axiomes standard).")
P("- Illustration sur Z1 (algèbre de la règle seule) : pivot 3 → k = 4, cellule (2.712, 3.387] ; pivot 5 (prochain pivot attendu du zéro suivant dans l'ordre) → "
  f"k = {k_pivot(T1,5)}, cellule ({ray(T1,k_pivot(T1,5)):.3f}, {ray(T1,k_pivot(T1,5)+1):.3f}] : 3 est atteint ({3 <= ray(T1,k_pivot(T1,5)+1)}).")
P()

P("## E. Où est la circularité")
P()
P("1. Établir le pivot n'est pas circulaire : p_min(z) = p_{n(z)+1} ne dépend que de l'index zéro-source n(z) et de la progression première (M^Z = M, compilé, `expectedMinimumPrime`). La Tour n'y entre pas.")
P("2. Si le pivot est la référence elle-même (q = p_min(z), cas de toutes les données publiées), tester « p_min(z) atteint » ne vérifie rien : R₁ automatique (C). Si le pivot est une donnée distincte sous p_min(z), R₁ n'est pas automatique (F) : pas de circularité de droit, concédé.")
P("3. Au miroir, la règle réfute V dès que le pivot du miroir est au moins l'occurrence du miroir (D, F) ; V exige un pivot du miroir strictement sous son occurrence, et alors C_lecture n'est plus automatique : E ∧ V n'est jamais produit par la règle seule (dichotomie compilée).")
P("4. Texte des maîtres : SEM §9 « on produit d'abord ses deux contacts authentiques sans aucun nombre premier, sans pivot, sans rang » ; MATH §5.g « chaque contact historique provient d'une exigence arithmétique externe (pivot premier) ; ce test ne définit pas l'état » ; CLAUDE.md §4 : la branche nourrie par un premier ⌊(T log p − φ)/π⌋ est retirée comme doctrine, gardée comme identité de fidélité a posteriori (VERIFICATION). La règle du pivot est cette identité (B : même k sur 300/300, 15/15).")
P("5. Ce que la règle établit de vrai et d'utile : k n'est pas choisi mais calculé dès que la cellule est connue (`pivotCoordinate_unique`) ; la bande admissible pour tout événement d'arrêt reste la cellule sous p_{n+1} (E080 D).")
P()
P("## F. Pivot et référence comme deux données distinctes (objection de l'auteur : « le premier suivant peut ou peut ne pas être le pivot »)")
P()
P("Le pivot q(z) sélectionne la cellule ; la référence du test est p_min(z) = p_{n+1}. Si q(z) est une donnée distincte, R₁ n'est automatique que lorsque q(z) ≥ p_min(z) ; en dessous, R₁ demande p_min(z) dans la cellule de q(z) (Lean §5, `R1_of_pivot_ge_expected`). Tableau des candidats de pivot « autre donnée », sur zéros publiés :")
P()
P("| pivot q(z_n) | k = k_hist (15) | R₁ p_{n+1} ≤ C⁺ (300) | C_lecture p_n ≤ C⁺ (300) | q ≥ p_min (300) |")
P("|---|---|---|---|---|")
cands = {"occurrence p_n": lambda n: PR[n-1], "premier suivant p_{n+1} (E071)": lambda n: PR[n], "p_{n+2}": lambda n: PR[n+1],
         "médiane (p_{n−1}, p_n, p_{n+1}) = p_n": lambda n: PR[max(n-1,0)], "médiane (p_n, p_{n+1}, p_{n+2}) = p_{n+1}": lambda n: PR[n]}
for name, f in cands.items():
    h15 = sum(k_pivot(pub[n-1], f(n)) == K_HIST[n] for n in range(1, 16))
    r1c = sum(pmin(n) <= ray(pub[n-1], k_pivot(pub[n-1], f(n))+1) for n in range(1, 301))
    clc = sum(occ(n) <= ray(pub[n-1], k_pivot(pub[n-1], f(n))+1) for n in range(1, 301))
    ge = sum(f(n) >= pmin(n) for n in range(1, 301))
    P(f"| {name} | {h15}/15 | {r1c}/300 | {clc}/300 | {ge}/300 |")
P()
P("- Sur les 15 états publiés (E071 : 165 états = 15 zéros × 11 lignes β dont 150 synthétiques ; 163/165 ; les 2 écarts sont sur des lignes synthétiques), le pivot historique est p_{n+1} dans les 15 cas : aucun cas publié où pivot ≠ premier suivant. Le seul pivot « autre donnée » qui redonne k_hist est p_{n+1} lui-même ; l'occurrence p_n donne k_hist 0/15 et R₁ 88/300.")
P("- Rectification de C : « R₁ tautologique » vaut lorsque q(z) ≥ p_min(z) (de fait sur toutes les données publiées, q = p_{n+1}) ; ce n'est pas une tautologie de droit si le pivot est une donnée indépendante sous p_min(z). Concédé.")
P("- Ce qui ne dépend pas de cette identification (Lean §5, `lock_imp_pivot_lt_occurrence`, `pivot_dichotomy`) : V = « C⁺(z*) < p_min(z) » exige q(z*) < p_min(z) ≤ Occ(z*), un pivot du miroir strictement sous l'occurrence du miroir ; un pivot q(z*) ≥ Occ(z*) réfute V. C_lecture au miroir est automatique si q(z*) ≥ Occ(z*), et n'est plus automatique en dessous. E ∧ V n'est donc jamais produit par la règle : il faudrait un pivot qui distingue le miroir (sous son occurrence) alors que le pivot de tout zéro publié est au-dessus de la sienne. La question « quel est le pivot d'un vrai zéro » est exactement l'événement d'arrêt manquant, déplacé du k au pivot.")
P()
P("```text")
P(f"PIVOT_RULE_EXACT       = k_pivot = k_hist {hits15}/15 ; = k_ref (E075) 300/300 ; Z1 : position {pos1:.10f}, k = 4, (C_4, C_5) = ({ray(T1,4):.12f}, {ray(T1,5):.12f})")
P("PIVOT_ESTABLISHED      = p_min(z) = p_{n(z)+1}, sans la Tour, non circulaire (expectedMinimumPrime, compilé)")
P(f"R1_UNDER_RULE          = AUTOMATIC iff q ≥ p_min(z) (de fait {r1}/300, q = p_{{n+1}}) ; pas une tautologie de droit si le pivot est une donnée sous p_min(z)")
P(f"C_LECTURE_UNDER_RULE   = TRUE_BY_CONSTRUCTION ({clect}/300)")
P("V_UNDER_RULE           = REFUTED if q(z*) ≥ Occ(z*) (Lean pivotRule_negates_lock, pivot_dichotomy) ; V exige q(z*) < p_min(z) ≤ Occ(z*) (lock_imp_pivot_lt_occurrence)")
P("CIRCULAR               = NO_FOR_THE_PIVOT_ITSELF ; NO_DE_JURE_FOR_R1 si pivot ≠ référence (concédé) ; DE_FACTO sur données publiées (q = p_{n+1} 15/15) ; E∧V jamais produit par la règle (dichotomie)")
P("VALID_AS_TRUE_TOWER_OF = FALSE (SEM §9 « sans pivot » ; CLAUDE.md §4 ; E∧V exige un pivot du miroir sous son occurrence = événement d'arrêt manquant, déplacé du k au pivot)")
P("MASTERS_MODIFIED       = FALSE")
P("STATUS                 = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
