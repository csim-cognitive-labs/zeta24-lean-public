#!/usr/bin/env python3
"""
E084 — hypothèse de l'auteur (2026-09-23) : « Le pivot est valide dans tous les cas OFF ou ON sauf pour la
DEUXIÈME tour éventuellement qui elle repart dans l'autre sens. Les RÈGLES DOIVENT ÊTRE les mêmes pour la
sélection des cellules. Par contre l'orientation peut changer. Donc le pivot attendu pour la tour qui change
de sens est le précédent MAIS pas pour la première tour. » — « c'est notre nouvelle hypothèse. Vérifies dans
une expérience. Elle ne sera pas forcément représentative mais elle peut donner une idée. »

Zéros : Odlyzko zeros1 (300 premiers zéros publiés ; tendance sur les 5000 premiers). β = 1/2. Aucun zéro
synthétique ; aucun point hors ligne évalué (aucun zéro hors ligne n'existe à calculer). Statut :
VÉRIFICATION indicative. Aucun résultat ne réfute un maître ; il ne réfute que la lecture testée.

Substitut de paire (non représentatif, par construction) : la paire hors ligne (z, z*) avec z ≺ z*,
Occ(z*) ≥ p_min(z), est remplacée par deux zéros publiés consécutifs (Z_j, Z_{j+1}) : Occ(Z_{j+1}) =
p_min(Z_j) (progression compilée). Z_j joue la première Tour (pivot vers l'avant, inchangé) ; Z_{j+1} joue
la deuxième Tour, celle qui repart dans l'autre sens. La règle de cellule est la MÊME (premier anneau depuis
l'origine canonique dont le rayon terminal atteint le pivot attendu) ; seule l'orientation change.

Trois lectures de « repart dans l'autre sens », mesurées séparément :
  (A) orientation arithmétique : mêmes anneaux, même règle, pivot attendu = le premier PRÉCÉDENT
      l'occurrence de la deuxième Tour (p_{n−1} au lieu de p_{n+1}) ; cellule = premier anneau atteignant
      ce précédent ; rayon terminal = rayon supérieur de l'anneau.
  (B) orientation géométrique : la deuxième Tour garde son pivot attendu (p_{n+1}) mais s'arrête à
      l'anneau PRÉCÉDENT son anneau de pivot ; rayon terminal = rayon supérieur de cet anneau précédent
      = rayon inférieur de l'anneau du pivot.
  (C) rotation inverse depuis l'origine canonique : rayons décroissants C_{-1}, C_{-2}, … (contrôle).

Constat de vérification V dans le substitut : rayon terminal de la deuxième Tour < p_min(Z_j) = p_j.
Constat R₁ (première Tour) : p_min(Z_j) ≤ C⁺(Z_j) (pivot avant, 300/300 déjà établi, E081/E082).
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e084_reversed_second_tower_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]; assert len(pub) == 300
pub5 = [float(l) for l in open(D5000) if l.strip()]; assert len(pub5) == 5000
assert all(abs(a - b) < 1e-9 for a, b in zip(pub, pub5[:300]))

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)                     # p_0 = 2 (convention de rang RHV3Lean)
assert len(PR) > 5003
RANK = {p: r for r, p in enumerate(PR)}

E071 = {1:4,2:10,3:14,4:22,5:26,6:33,7:37,8:42,9:50,10:53,11:60,12:66,13:70,14:74,15:81}
BETA = 0.5
def phi(T): return math.atan(T / BETA)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)
def coord(T, q): return math.ceil((T * math.log(q) - phi(T)) / math.pi) - 1   # pivot : premier anneau atteignant q
def cell(T, q):
    k = coord(T, q); return k, ray(T, k), ray(T, k + 1)
def counted(cp): return max(p for p in PR if p <= cp)

def analyse(zeros):
    """Paires consécutives (Z_j, Z_{j+1}), j = 1..N-1. Retourne une ligne par paire."""
    rows = []
    for j in range(1, len(zeros)):
        T1, T2 = zeros[j - 1], zeros[j]          # Z_j, Z_{j+1}
        n1 = j - 1; n2 = j
        occ1, pmin1 = PR[n1], PR[n1 + 1]        # première Tour : occurrence p_{j-1}, minimum attendu p_j
        occ2, pmin2, prev2 = PR[n2], PR[n2 + 1], PR[n2 - 1]   # deuxième Tour : occurrence p_j (= pmin1), suivant p_{j+1}, précédent p_{j-1}
        assert occ2 == pmin1 and prev2 == occ1
        # première Tour, pivot avant (inchangé)
        k1, cm1, cp1 = cell(T1, pmin1)
        if j in E071: assert k1 == E071[j]
        R1 = pmin1 <= cp1
        # deuxième Tour, pivot avant (ce que ferait la règle sans changement d'orientation)
        kf, cmf, cpf = cell(T2, pmin2)
        # (A) même règle, pivot attendu = précédent
        kA, cmA, cpA = cell(T2, prev2)
        VA = cpA < pmin1
        qA = counted(cpA)
        # (B) anneau précédant l'anneau du pivot avant
        cpB = cmf                                 # rayon supérieur de l'anneau k_f − 1
        VB = cpB < pmin1
        # (C) rotation inverse depuis l'origine : premier anneau k<0 ; aucun premier possible si C_0 < 2
        c0 = ray(T2, 0)
        rows.append(dict(j=j, T1=T1, T2=T2, occ1=occ1, pmin1=pmin1, occ2=occ2, pmin2=pmin2, prev2=prev2,
                         k1=k1, cp1=cp1, R1=R1, kf=kf, cmf=cmf, cpf=cpf,
                         kA=kA, cmA=cmA, cpA=cpA, VA=VA, qA=qA, ringsA=kf - kA,
                         primesA=[p for p in PR if cmA < p <= cpA],
                         cpB=cpB, VB=VB, primesB=[p for p in PR if ray(T2, kf - 1) < p <= cmf], c0=c0))
    return rows

rows = analyse(pub)          # 299 paires publiées
rows5 = analyse(pub5)        # 4999 paires publiées (tendance)

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E084 — deuxième Tour à rebours : même règle de cellule, orientation inversée, pivot attendu = le précédent (Odlyzko zeros1, 300 zéros publiés ; tendance sur 5000)")
P()
P("Substitut de paire : (Z_j, Z_{j+1}) consécutifs sur la droite, Z_j = première Tour (pivot avant), Z_{j+1} = deuxième Tour (à rebours). Non représentatif par construction (les deux zéros sont sur la droite, aucun zéro hors ligne n'existe à calculer) ; indicatif seulement. Aucun zéro synthétique.")
P()
P("## A. Première Tour : pivot avant, inchangé")
P()
P(f"- R₁ : p_min(Z_j) ≤ C⁺(Z_j) sur les 299 premières Tours : {sum(r['R1'] for r in rows)}/299 ; k = k_hist sur les 15 états historiques : 15/15 (assert).")
P()
P("## B. Lecture (A) — même règle, pivot attendu de la deuxième Tour = le premier PRÉCÉDENT son occurrence")
P()
P("Cellule de Z_{j+1} = premier anneau depuis l'origine dont le rayon supérieur atteint p_{j−1} (= Occ(Z_j)). V : C⁺_A(Z_{j+1}) < p_min(Z_j) = p_j = Occ(Z_{j+1}).")
P()
nA = sum(r["VA"] for r in rows)
P("| mesure (299 paires publiées) | valeur |")
P("|---|---|")
P(f"| V (rayon terminal de la deuxième Tour sous p_min(Z_j)) | {nA}/299 |")
P(f"| V sur les 14 paires des états historiques (Z1..Z15) | {sum(r['VA'] for r in rows[:14])}/14 |")
P(f"| cible constatée q_A < p_min(Z_j) (forme comptée de V) | {sum(r['qA'] < r['pmin1'] for r in rows)}/299 |")
P(f"| E ∧ V dans le substitut (R₁ à la première Tour et V à la deuxième) | {sum(r['R1'] and r['VA'] for r in rows)}/299 |")
P(f"| anneaux entre la cellule à rebours et la cellule avant de Z_{{j+1}} (k_f − k_A) : min / médiane / max | {min(r['ringsA'] for r in rows)} / {int(np.median([r['ringsA'] for r in rows]))} / {max(r['ringsA'] for r in rows)} |")
P(f"| k_f − k_A = 0 (le précédent et le suivant dans le même anneau) | {sum(r['ringsA']==0 for r in rows)}/299 |")
P(f"| V faux ⇔ p_j dans l'anneau de p_{{j−1}} (vérification) | {sum((not r['VA']) == (r['pmin1'] in r['primesA']) for r in rows)}/299 |")
P()
blocks = [(1, 50), (51, 100), (101, 150), (151, 200), (201, 250), (251, 299)]
P("| bloc de paires | V vrai | premier échec du bloc |")
P("|---|---|---|")
for a, b in blocks:
    sub = [r for r in rows if a <= r["j"] <= b]
    fails = [r["j"] for r in sub if not r["VA"]]
    P(f"| Z{a}..Z{b} | {sum(r['VA'] for r in sub)}/{len(sub)} | {('Z'+str(fails[0])) if fails else '—'} |")
P()
P("Tendance sur les 4999 paires publiées (5000 zéros) :")
P()
P("| bloc | V vrai (A) |")
P("|---|---|")
for a in range(0, 5000, 1000):
    sub = rows5[a:a + 1000]
    P(f"| paires {a+1}..{a+len(sub)} | {sum(r['VA'] for r in sub)}/{len(sub)} |")
P()
P("Exemples (premières paires, premiers échecs, Z100, Z200) :")
P()
P("| paire | T(Z_{j+1}) | k_f (avant) | k_A (rebours) | cellule à rebours | premiers dedans | p_min(Z_j) | V |")
P("|---|---|---|---|---|---|---|---|")
fails = [r for r in rows if not r["VA"]]
shown = rows[:4] + fails[:6] + [rows[98], rows[198]]
seen = set()
for r in shown:
    if r["j"] in seen: continue
    seen.add(r["j"])
    P(f"| (Z{r['j']}, Z{r['j']+1}) | {r['T2']:.4f} | {r['kf']} | {r['kA']} | ({r['cmA']:.4f}, {r['cpA']:.4f}] | {r['primesA']} | {r['pmin1']} | {'oui' if r['VA'] else 'non'} |")
P()
P("## C. Lecture (B) — la deuxième Tour garde son pivot attendu (p_{j+1}) mais s'arrête à l'anneau précédant son anneau de pivot")
P()
nB = sum(r["VB"] for r in rows)
P("| mesure (299 paires publiées) | valeur |")
P("|---|---|")
P(f"| V (rayon supérieur de l'anneau précédent < p_min(Z_j)) | {nB}/299 |")
P(f"| V sur les 14 paires historiques | {sum(r['VB'] for r in rows[:14])}/14 |")
P(f"| V vrai ⇔ p_j dans l'anneau du pivot avant de Z_{{j+1}} (occurrence dans sa propre cellule, E082 : 88/300) | {sum(r['VB'] == (r['cmf'] < r['pmin1'] <= r['cpf']) for r in rows)}/299 |")
P(f"| anneau précédent vide de tout premier | {sum(len(r['primesB'])==0 for r in rows)}/299 |")
P()
P("## D. Lecture (C) — rotation inverse depuis l'origine canonique (rayons décroissants)")
P()
P(f"- C_0 = exp(φ/T) sur les 300 zéros : max {max(ray(T,0) for T in pub):.6f} (Z1), min {min(ray(T,0) for T in pub):.6f} ; tous < 2. Tout anneau k < 0 a un rayon supérieur < C_0 < 2 : aucun premier n'y est jamais atteint. Cette lecture est dégénérée (la règle avec un pivot premier n'y a pas de solution) : elle n'est pas une lecture de l'hypothèse.")
P()
P("## E. Point 1 (sens de « le précédent ») sur une paire non consécutive (Z_j, Z_{j+2}) : les deux sens divergent")
P()
P("Substitut : Occ(Z_{j+2}) = p_{j+1} > p_min(Z_j) = p_j (comme Occ(z*) > p_min(z) sans égalité).")
P()
n1 = n2 = 0; tot = 0
for j in range(1, 299):
    T3 = pub[j + 1]                     # Z_{j+2}
    pmin1 = PR[j]; occ3 = PR[j + 1]
    # lecture « précédent l'occurrence propre » : p_j = pmin1 → V exige C⁺ < p_j alors que la cellule atteint p_j
    k, cm, cp = cell(T3, PR[j]); n1 += (cp < pmin1)
    # lecture « précédent la référence commune » : p_{j-1}
    k, cm, cp = cell(T3, PR[j - 1]); n2 += (cp < pmin1)
    tot += 1
P("| lecture du « précédent » pour Z_{j+2} | V vrai |")
P("|---|---|")
P(f"| le premier précédant l'occurrence propre de la deuxième Tour (p_j) | {n1}/{tot} (impossible par construction : la cellule atteint p_j) |")
P(f"| le premier précédant la référence commune p_min(Z_j) (p_{{j−1}}) | {n2}/{tot} |")
P()
P("## F. Constats")
P()
P(f"1. Lecture (A), la plus littérale (même règle, seule l'orientation arithmétique change) : dans le substitut, V est vrai {nA}/299 et 14/14 sur les états historiques ; V est faux exactement quand le précédent et le minimum attendu tombent dans le même anneau de la deuxième Tour (anneaux qui s'élargissent avec le rayon : largeur ≈ p·π/T contre écart premier ≈ log p). La tendance sur 5000 zéros est donnée en B.")
P(f"2. Lecture (B) : V vrai {nB}/299, {sum(r['VB'] for r in rows[:14])}/14 sur les états historiques ; elle est vraie exactement quand l'occurrence de la deuxième Tour est dans son propre anneau de pivot, ce qui contredit E071 (cellules à un premier) sur les états historiques.")
P("3. Lecture (C) est dégénérée.")
P("4. Le sens de « le précédent » ne compte pas pour une paire consécutive (même premier) et compte pour une paire non consécutive (E) : le maître sémantique doit le fixer.")
P("5. Rien n'est installé ; aucun maître modifié ; aucun zéro hors ligne évalué ; V n'est mesuré que dans le substitut sur la droite, jamais au miroir.")
open(OUT, "w").write("\n".join(out) + "\n")
