#!/usr/bin/env python3
"""
E082 — deux données distinctes : le minimum attendu p_min(z) = p_{n(z)+1} et la cible constatée
q(z) = dernier premier ≤ C⁺ (premier constaté, `countedPrime`) ; les bonds (ordre de l'auteur,
2026-09-23 : « on a bien deux données DIFFÉRENTES et INÉGALES et la raison ce sont les FAMEUX BONDS …
retrouve ces éléments … révise ta conclusion et ton approche »).

Zéros : Odlyzko zeros1, 300 premiers zéros publiés (β = 1/2). Aucun zéro synthétique. Aucun point
hors ligne évalué. Statut : VÉRIFICATION. Aucun résultat numérique ne réfute un maître ; il ne réfute
que l'implémentation testée et, ici, une affirmation du signataire (E081).

Éléments retrouvés (texte des maîtres et théorèmes compilés) :
  SEM §7 (l. 92) : « L'histoire première comporte des sauts … Le saut qui suit l'occurrence du zéro
    courant n'est pas prévisible … C'est pourquoi la démonstration établit un premier minimal ».
  MATH §7 « Sauts » (l. 390) : g_n = p_{n+1} − p_n imprévisible ; p_min(a) = p_{n(a)+1} = minimum.
  MATH §6 (l. 299–316) : p_constaté = p_{N−1}, dernier premier ≤ C⁺ ; « p atteint ⇔ p ≤ p_constaté »
    (reaches_iff_le_countedPrime) ; la lecture terminale porte sur atteint / non atteint, jamais sur
    l'égalité d'un premier désigné avec p_constaté.
  CLAUDE.md §2 : (C⁻, C⁺) → comptage → p_observed ; §4 : « borne » p_min ≤ p_observed retirée comme
    OBJET D'ÉTUDE (troisième correction), non comme fait.
  Archives RHV5 (maîtres archivés, l. 216) : « Aucun résultat ne suppose que deux zéros consécutifs
    correspondent à deux premiers successifs ; un bond grammatical peut traverser plusieurs
    événements et avoir une taille arbitrairement supérieure à 1. »
  AUDIT_COMPTAGE_DIRECT_MIROIR_20260922 §2quater : « la cellule (70,49, 73,42] contient 71 et 73 :
    un bond, pas un échec » ; §2quinquies : headroom = 0 ⇔ pas de bond.
  Théorèmes compilés qui rigidifient l'avance (RHV3Lean, base sanctionnée) : sur tout passage
    consécutif, n(b) = n(a) + 1 (thm_zeroSourceIndex_succ_of_passage), Occ(a) < Occ(b)
    (thm_memberCanonicalAnchors_strict_of_passage), Occ(a) ≠ Occ(b) (thm_primeGrammarTransition_nonNull),
    Occ(b) = p_min(a) (progression_occurrence, RHV6Fresh). Ils rigidifient l'OCCURRENCE (avance
    exacte d'un rang) ; ils ne disent rien de la cible constatée au dernier rayon, qui est lue.

Cellules : les 15 cellules historiques E071 (k_hist) pour Z1–Z15 ; au-delà, la cellule est celle de
l'identité a posteriori k = ⌈(T log p_{n+1} − φ)/π⌉ − 1 (E075/E081 ; = k_hist 15/15). Aucun producteur
indépendant n'existe : les cellules Z16–Z300 sont des contrôles de formule, non des états produits.
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e082_two_data_min_vs_target_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(6000)                      # p_0 = 2 (convention de rang RHV3Lean)
RANK = {p: r for r, p in enumerate(PR)}

E071 = {1:(4,2.711958785357,3.386956682246),2:(10,4.797132274455,5.570367919385),3:(14,6.175152195952,7.001627926974),
        4:(22,10.203703046818,11.313628568043),5:(26,12.519750118410,13.772789780756),6:(33,16.439726768932,17.872880198571),
        7:(37,17.793212164201,19.213121613095),8:(42,21.787932306575,23.426433450072),9:(50,27.238888230768,29.081100356062),
        10:(53,29.270397379051,31.177417414409),11:(60,36.161272714734,38.370820037842),12:(66,40.487406789284,42.804675692522),
        13:(70,41.755998180273,44.025942761549),14:(74,46.868149741354,49.352196508088),15:(81,51.016414041189,53.538235430116)}
BETA = 0.5
def phi(T): return math.atan(T / BETA)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)
def coord(T, q): return math.ceil((T * math.log(q) - phi(T)) / math.pi) - 1

rows = []
for j, T in enumerate(pub, start=1):
    n = j - 1
    occ, pmin = PR[n], PR[n + 1]
    k = coord(T, pmin)
    cm, cp = ray(T, k), ray(T, k + 1)
    if j in E071:
        kh, cmh, cph = E071[j]
        assert k == kh and abs(cm - cmh) < 1e-6 and abs(cp - cph) < 1e-6, (j, k, kh, cm, cmh)
    incell = [p for p in PR if cm < p <= cp]
    assert incell and pmin in incell
    below_occ = [p for p in incell if p < occ]
    target = max(p for p in PR if p <= cp)           # p_constaté = dernier premier ≤ C⁺
    jump = RANK[target] - (n + 1)                     # rangs sautés au-delà du minimum
    same_k_all = all(coord(T, q) == k for q in incell)
    rows.append(dict(j=j, n=n, T=T, k=k, cm=cm, cp=cp, occ=occ, pmin=pmin, incell=incell,
                     target=target, jump=jump, occ_in_cell=(cm < occ), below_occ=below_occ, same_k=same_k_all))

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E082 — deux données distinctes : minimum attendu p_{n+1} et cible constatée au dernier rayon ; les bonds (Odlyzko zeros1, 300 zéros publiés)")
P()
P("## A. Les deux données par zéro")
P()
P("- p_min(z) = p_{n(z)+1} : minimum attendu, fixé par la progression première seule (compilé `expectedMinimumPrime`, `progression_occurrence`).")
P("- q(z) = p_constaté = dernier premier ≤ C⁺(z) : cible effectivement atteinte par le comptage au dernier rayon (compilé `countedPrime`, MATH §6).")
P("- Bond J(z) = rang(q(z)) − (n+1) ≥ 0 : nombre de premiers sautés au-delà du minimum dans la même cellule (= headroom de l'audit du 2026-09-22).")
P()
nj = sum(r["jump"] > 0 for r in rows); n0 = 300 - nj
first = next(r["j"] for r in rows if r["jump"] > 0)
dist = {}
for r in rows: dist[r["jump"]] = dist.get(r["jump"], 0) + 1
P("| mesure (300 zéros publiés) | valeur |")
P("|---|---|")
P(f"| q(z) = p_min(z) (aucun bond, une seule donnée de fait) | {n0}/300 |")
P(f"| q(z) > p_min(z) (bond : deux données inégales) | {nj}/300 |")
P(f"| premier zéro avec bond | Z{first} |")
P(f"| distribution du bond J | {dict(sorted(dist.items()))} |")
P(f"| premiers par cellule (min / moyenne / max) | {min(len(r['incell']) for r in rows)} / {np.mean([len(r['incell']) for r in rows]):.2f} / {max(len(r['incell']) for r in rows)} |")
P(f"| cellule contenant aussi l'occurrence p_n (C⁻ < p_n) | {sum(r['occ_in_cell'] for r in rows)}/300 |")
P(f"| cellule contenant des premiers strictement sous l'occurrence | {sum(bool(r['below_occ']) for r in rows)}/300 (premier cas Z{next((r['j'] for r in rows if r['below_occ']), None)}) |")
P(f"| sur les 15 états historiques E071 : cellules à un seul premier, q = p_min | {sum(r['jump']==0 for r in rows[:15])}/15 |")
P(f"| q(z) ≥ p_min(z) (le bond va vers l'avant) | {sum(r['target'] >= r['pmin'] for r in rows)}/300 |")
P()
P("## B. Les cas publiés où les deux données diffèrent (premiers bonds, puis Z100, Z200, Z300)")
P()
P("| zéro | n | k | (C⁻, C⁺] | premiers dans la cellule | p_min | q = p_constaté | bond J |")
P("|---|---|---|---|---|---|---|---|")
shown = [r for r in rows if r["jump"] > 0][:12] + [rows[99], rows[199], rows[299]]
for r in shown:
    P(f"| Z{r['j']} | {r['n']} | {r['k']} | ({r['cm']:.4f}, {r['cp']:.4f}] | {r['incell']} | {r['pmin']} | {r['target']} | {r['jump']} |")
P()
P("## C. La règle du pivot est aveugle au premier choisi dans la cellule")
P()
P(f"- Pour tout premier q' de la cellule, ⌈(T log q' − φ)/π⌉ − 1 = k : {sum(r['same_k'] for r in rows)}/300 (théorème `pivotCoordinate_eq_of_same_cell`, hors bibliothèque).")
P(f"- En particulier la règle avec q = p_constaté donne le même k que la règle avec q = p_min : 300/300. Le pivot de la règle n'est pas UN premier, c'est le bloc de premiers de la cellule ; le minimum le fixe, la cible est lue ensuite.")
P()
P("## D. Avance et bonds sur les passages consécutifs publiés Z_j → Z_{j+1}")
P()
occ_adv = sum(rows[i+1]["occ"] == rows[i]["pmin"] for i in range(299))
tgt_ge = sum(rows[i+1]["target"] >= rows[i]["target"] for i in range(299))
tgt_gt = sum(rows[i+1]["target"] > rows[i]["target"] for i in range(299))
tgt_eq = sum(rows[i+1]["target"] == rows[i]["target"] for i in range(299))
cp_inc = sum(rows[i+1]["cp"] > rows[i]["cp"] for i in range(299))
pmin_reached_next = sum(rows[i]["pmin"] <= rows[i+1]["cp"] for i in range(299))
P("| passage (299 passages publiés) | valeur |")
P("|---|---|")
P(f"| Occ(Z_{{j+1}}) = p_min(Z_j) (avance exacte d'un rang, compilée) | {occ_adv}/299 |")
P(f"| p_min(Z_j) atteint par Z_{{j+1}} | {pmin_reached_next}/299 |")
P(f"| q(Z_{{j+1}}) ≥ q(Z_j) (cible jamais en arrière) | {tgt_ge}/299 |")
P(f"| q(Z_{{j+1}}) > q(Z_j) (cible strictement en avant) | {tgt_gt}/299 |")
P(f"| q(Z_{{j+1}}) = q(Z_j) (même cible constatée à deux zéros consécutifs) | {tgt_eq}/299 |")
P(f"| C⁺(Z_{{j+1}}) > C⁺(Z_j) | {cp_inc}/299 |")
P()
same = [(rows[i]["j"], rows[i]["target"]) for i in range(299) if rows[i+1]["target"] == rows[i]["target"]][:8]
back = [(rows[i]["j"], rows[i]["target"], rows[i]["jump"], rows[i+1]["target"], rows[i+1]["jump"]) for i in range(299) if rows[i+1]["target"] < rows[i]["target"]]
P(f"- Les {len(back)} passages où la cible du zéro suivant est SOUS la cible du zéro courant (j, q(Z_j), J(Z_j), q(Z_j+1), J(Z_j+1)) : {back}. Dans chacun, q(Z_j+1) ≥ p_min(Z_j+1) : la cible du suivant n'est jamais sous son propre minimum ; c'est le bond du courant qui dépassait la cible du suivant.")
assert all(rows[i+1]["target"] >= rows[i+1]["pmin"] for i in range(299))
P(f"- Exemples de cible constatée identique à deux zéros consécutifs (bond du premier, minimum du second) : {same}")
P()
P("## E. Ce que les bonds changent à E081 (révision)")
P()
P("1. E081 affirmait « aucun cas publié où pivot ≠ premier suivant ». C'est faux dès que le pivot est la cible constatée : "
  f"{nj}/300 zéros publiés (premier cas Z{first}) ont q(z) > p_min(z). L'affirmation venait des 15 états historiques, seul régime où la cellule ne contient qu'un premier (largeur log π/T : 0,222 en Z1, 0,048 en Z15, 0,006 en Z300, contre des écarts premiers qui croissent).")
P("2. Les deux données sont distinctes et inégales : le minimum p_{n+1} est imposé par la progression (rigidifiée : n avance de un, l'occurrence avance d'un rang, théorèmes RHV3Lean/RHV6Fresh) ; la cible q(z) est lue au dernier rayon et saute des premiers au-delà du minimum. R₁ = « p_min(z) ≤ C⁺(z) » mesure la non-régression sous le minimum, pas « le pivot est atteint » : ce n'est pas une tautologie, c'est le sens de l'avance ; E081 l'avait confondu parce que sur Z1–Z15 les deux données coïncident.")
P("3. Ce que rigidifient les théorèmes : l'occurrence (avance exacte d'un rang à chaque passage). Ce qui est mesuré, jamais compilé : la cible constatée ne recule pas d'un zéro publié au suivant "
  f"({tgt_ge}/299) et reste au-dessus du minimum ({sum(r['target'] >= r['pmin'] for r in rows)}/300). Aucun énoncé de maître ne fait de « q(z) ≥ p_min(z) » un théorème ; c'est le constat R₁ lui-même.")
P("4. Au miroir (algèbre compilée, aucun point hors ligne) : V = « C⁺(z*) < p_min(z) » équivaut à q(z*) < p_min(z) ≤ Occ(z*) (`lock_imp_counted_lt_occurrence`) : la cible constatée du miroir doit être STRICTEMENT SOUS SA PROPRE OCCURRENCE, alors que chez tout zéro publié la cible est au-dessus du minimum, donc au-dessus de l'occurrence. V est donc exactement un bond en arrière du miroir par rapport à sa propre occurrence. La rigidité compilée porte sur l'occurrence, non sur la cible ; V reste NON_PRODUIT, ni réfuté ni prouvé par les bonds.")
P("5. Ce qui manque n'est pas « quel pivot » : c'est la cible constatée d'un vrai zéro depuis (β, T), c'est-à-dire le dernier rayon C⁺ lui-même (trueTowerOf). Les bonds montrent que cette cible n'est pas déterminée par le minimum : la même cellule porte 1 à 4 premiers.")
P()
P("```text")
P(f"TWO_DATA_DISTINCT          = TRUE : q(z) > p_min(z) sur {nj}/300 zéros publiés (premier cas Z{first}) ; = sur {n0}/300 ; E071 15/15 coïncidence")
P(f"JUMPS_FORWARD_MEASURED     = q(z) ≥ p_min(z) {sum(r['target'] >= r['pmin'] for r in rows)}/300 ; q(Z_j+1) ≥ q(Z_j) {tgt_ge}/299 ; jamais compilé (rigidité compilée = occurrence seule)")
P(f"OCCURRENCE_RIGID_COMPILED  = Occ(Z_j+1) = p_min(Z_j) {occ_adv}/299 (progression_occurrence)")
P("PIVOT_RULE_BLIND_IN_CELL   = 300/300 (même k pour tout premier de la cellule ; pivotCoordinate_eq_of_same_cell)")
P("E081_CLAIM_NO_PUBLISHED_CASE = FALSE (rectifié)")
P("R1_MEANING                 = non-régression sous le minimum, distincte de « pivot atteint » ; pas une tautologie")
P("V_MEANING                  = cible constatée du miroir < Occ(z*) (bond en arrière) ; NON_PRODUIT")
P("MASTERS_MODIFIED           = FALSE")
P("STATUS                     = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
