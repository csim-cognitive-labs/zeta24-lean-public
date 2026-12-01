#!/usr/bin/env python3
"""
E083 — sélection de la cellule par le premier pointé du zéro PRÉCÉDENT (piste de l'auteur, 2026-09-23) :
« si z(n−1) pointe sur p alors le ring qui coupe l'axe algébrique possède forcément un C⁺ supérieur à p ;
on définit le premier premier à 2 pour le premier zéro ».

Zéros : Odlyzko zeros1, 300 premiers zéros publiés (β = 1/2). Aucun zéro synthétique. Aucun point hors
ligne évalué. Statut : VÉRIFICATION ; aucun maître modifié ; rien installé.

Chaîne : p_pt(Z_0) := 2 (ancrage). Pour Z_j (j ≥ 1) : k_j = plus petit k tel que la cellule (C_k, C_{k+1}]
« dépasse » p_pt(Z_{j−1}) ; p_pt(Z_j) = premier constaté = dernier premier ≤ C_{k_j+1} (MATH §6, countedPrime).
Trois lectures de « C⁺ supérieur à p » :
  A : C_{k+1} > p                          (strict, littéral)
  B : C_{k+1} ≥ nextprime(p)               (la cellule atteint un premier au-delà de p ; = règle du pivot
                                            E081 avec q = nextprime(p_pt(Z_{j−1})), k = ⌈(T log q − φ)/π⌉ − 1)
  C : C_k ≥ p                              (la cellule entière est au-delà de p)
Références : k_hist (E071, 15 états) ; k_ref = k_pivot(p_{n+1}) (E075, identité a posteriori) ; p_min = p_{n+1}.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e083_predecessor_pointed_prime_chain_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(20000); RANK = {p: r for r, p in enumerate(PR)}
def nextprime(p): return PR[RANK[p] + 1]
def counted(x): return max(p for p in PR if p <= x)   # dernier premier ≤ x

KH = {1:4,2:10,3:14,4:22,5:26,6:33,7:37,8:42,9:50,10:53,11:60,12:66,13:70,14:74,15:81}
BETA = 0.5
def phi(T): return math.atan(T / BETA)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)
def kmin_ray_ge(T, x, shift):   # plus petit k avec C_{k+shift} ≥ x
    return math.ceil((T * math.log(x) - phi(T)) / math.pi) - shift
def kmin_ray_gt(T, x, shift):   # plus petit k avec C_{k+shift} > x
    v = (T * math.log(x) - phi(T)) / math.pi
    return math.floor(v) + 1 - shift

def run(variant):
    p_prev = 2; rows = []
    for j, T in enumerate(pub, start=1):
        n = j - 1; pmin = PR[n + 1]
        if variant == "A": k = kmin_ray_gt(T, p_prev, 1)
        elif variant == "B": k = kmin_ray_ge(T, nextprime(p_prev), 1)
        else: k = kmin_ray_ge(T, p_prev, 0)
        cm, cp = ray(T, k), ray(T, k + 1)
        if variant == "A": assert cp > p_prev and ray(T, k) <= p_prev
        if variant == "B": assert cp >= nextprime(p_prev) and ray(T, k) < nextprime(p_prev)
        if variant == "C": assert cm >= p_prev and ray(T, k - 1) < p_prev
        ppt = counted(cp)
        kref = kmin_ray_ge(T, pmin, 1)
        rows.append(dict(j=j, n=n, k=k, cm=cm, cp=cp, prev=p_prev, ppt=ppt, pmin=pmin, kref=kref,
                         drift=RANK[ppt] - (n + 1), incell=[p for p in PR if cm < p <= cp]))
        p_prev = ppt
    return rows

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E083 — cellule choisie par le premier pointé du zéro précédent (ancrage 2), chaîne sur 300 zéros publiés d'Odlyzko")
P()
P("| lecture de « C⁺ supérieur à p » | k = k_hist (15) | k = k_ref E075 (300) | p_pt = p_min = p_{n+1} (300) | p_pt(Z_j) > p_pt(Z_{j−1}) (300) | p_pt bloqué (jamais avancé) | dérive rang(p_pt) − (n+1) en Z300 |")
P("|---|---|---|---|---|---|---|")
RES = {}
for v in "ABC":
    rows = run(v); RES[v] = rows
    kh = sum(r["k"] == KH[r["j"]] for r in rows[:15])
    kr = sum(r["k"] == r["kref"] for r in rows)
    eq = sum(r["ppt"] == r["pmin"] for r in rows)
    adv = sum(r["ppt"] > r["prev"] for r in rows)
    stuck = sum(r["ppt"] == 2 for r in rows)
    P(f"| {v} | {kh}/15 | {kr}/300 | {eq}/300 | {adv}/300 | {stuck}/300 restent sur 2 | {rows[-1]['drift']} |")
P()
for v in "ABC":
    rows = RES[v]
    P(f"## Lecture {v} : premières lignes et premiers écarts à k_ref")
    P()
    P("| zéro | p pointé par le précédent | k | (C⁻, C⁺] | premiers dans la cellule | p pointé | p_min | k_ref | k_hist |")
    P("|---|---|---|---|---|---|---|---|---|")
    shown = rows[:5] + [r for r in rows if r["k"] != r["kref"]][:6] + [rows[299]]
    seen = set()
    for r in shown:
        if r["j"] in seen: continue
        seen.add(r["j"])
        P(f"| Z{r['j']} | {r['prev']} | {r['k']} | ({r['cm']:.4f}, {r['cp']:.4f}] | {r['incell']} | {r['ppt']} | {r['pmin']} | {r['kref']} | {KH.get(r['j'], '—')} |")
    P()

B = RES["B"]
firstdiv = next((r["j"] for r in B if r["k"] != r["kref"]), None)
P("## Constats")
P()
P(f"1. Lecture A (C⁺ > p strict) : la cellule choisie contient encore p (le dernier premier ≤ C⁺ reste p) ; la chaîne reste sur 2 à {sum(r['ppt']==2 for r in RES['A'])}/300 zéros et contredit la progression compilée (l'occurrence avance strictement à chaque passage). Réfutée comme lecture.")
P(f"2. Lecture C (cellule entière au-delà de p) : k = k_hist {sum(r['k']==KH[r['j']] for r in RES['C'][:15])}/15 ; la chaîne avance {sum(r['ppt']>r['prev'] for r in RES['C'])}/300.")
P(f"3. Lecture B (la cellule atteint un premier au-delà de p) : c'est la règle du pivot E081 avec q = nextprime(p_pt(Z_{{j−1}})), donc k = ⌈(T log q − φ)/π⌉ − 1 : k_hist {sum(r['k']==KH[r['j']] for r in B[:15])}/15 ; identique à k_ref (référence p_{{n+1}} de l'index) jusqu'à Z{(firstdiv or 301) - 1}, puis divergente ({sum(r['k']!=r['kref'] for r in B)}/300 écarts) : dès qu'une cellule porte un bond (Z19 pointe 73, pas 71), la chaîne porte le bond en avant et ne revient jamais au minimum de l'index ; dérive finale rang(p_pt) − (n+1) = {B[-1]['drift']} en Z300 (p_pt = {B[-1]['ppt']}, p_min = {B[-1]['pmin']}).")
P(f"3bis. Dérive de la chaîne B par rapport à l'index (rang(p_pt) − (n+1)) : " + ", ".join(f"Z{j} : {B[j-1]['drift']}" for j in (15, 19, 20, 50, 100, 150, 200, 250, 300)) + ". La progression compilée impose Occ(Z_j) = p_{j−1} et p_min(Z_j) = p_j exactement ; un premier pointé qui s'éloigne de 152 rangs n'est ni l'occurrence ni le minimum de l'index : porter les bonds en avant contredit la rigidité compilée de l'occurrence (n(b) = n(a) + 1). Si au contraire le premier pointé du prédécesseur est son occurrence p_{n}, la règle est exactement E081 (q = p_{n+1}, k_ref 300/300).")
P("4. Circularité : la règle prend en entrée un premier (le premier pointé du prédécesseur) et rend un état dont le premier constaté est ≥ ce premier ; R₁ « p_min ≤ C⁺ » y est automatique par récurrence (p_pt(Z_j) ≥ nextprime(p_pt(Z_{j−1})) ≥ p_{n+1}). Elle ne mesure donc pas R₁ ; elle le réalise par construction, comme la règle du pivot (E081 `R1_of_pivot_ge_expected`). Le k est calculé par la même formule que le pivot : la piste n'apporte pas de nouvelle sélection, elle change la référence (premier pointé du prédécesseur avec ses bonds, au lieu de p_{n+1}).")
P("5. Ancrage : « premier premier = 2 pour le premier zéro » est exactement la convention compilée p_0 = 2 = Occ(Z1) (`thm_primeAtRank_zero_eq_two`, MATH §3) ; la chaîne de la lecture B reproduit alors les 15 états historiques (Z1 : q = 3, k = 4).")
P("6. Miroir : la règle demande le premier pointé du prédécesseur de z* dans l'ordre des zéros ; ce prédécesseur n'est pas calculable (aucun zéro hors ligne n'est calculé) ; algébriquement, sous la lecture B, C⁺(z*) ≥ nextprime(p_pt(pred(z*))) et V exige C⁺(z*) < p_min(z) : V demanderait nextprime(p_pt(pred(z*))) < p_min(z) ≤ Occ(z*), c'est-à-dire un prédécesseur du miroir pointant strictement sous l'occurrence du miroir moins un rang ; rien de tel n'est produit ni réfuté ici.")
P()
P("```text")
P(f"READING_A_STRICT           = REFUTED (chaîne bloquée sur 2 : {sum(r['ppt']==2 for r in RES['A'])}/300)")
P(f"READING_B_NEXT_PRIME       = k_hist {sum(r['k']==KH[r['j']] for r in B[:15])}/15 ; = k_ref jusqu'à Z{(firstdiv or 301)-1} ; écarts à k_ref {sum(r['k']!=r['kref'] for r in B)}/300 ; dérive Z300 = {B[-1]['drift']}")
P(f"READING_C_WHOLE_CELL_ABOVE = k_hist {sum(r['k']==KH[r['j']] for r in RES['C'][:15])}/15 ; = k_ref {sum(r['k']==r['kref'] for r in RES['C'])}/300")
P("SAME_FORMULA_AS_PIVOT      = TRUE (lecture B : k = ⌈(T log nextprime(p_pt(Z_j−1)) − φ)/π⌉ − 1)")
P("R1_UNDER_CHAIN             = AUTOMATIC by construction (prime-fed) ; circulaire pour le test R₁ ; non circulaire pour l'ancrage 2 (= p_0 compilé)")
P("MIRROR                     = NOT_EVALUABLE (prédécesseur du miroir non calculable) ; V ⇔ nextprime(p_pt(pred z*)) < p_min(z)")
P("MASTERS_MODIFIED           = FALSE")
P("STATUS                     = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
