# E084 — deuxième Tour à rebours : même règle de cellule, orientation inversée, pivot attendu = le précédent (Odlyzko zeros1, 300 zéros publiés ; tendance sur 5000)

Substitut de paire : (Z_j, Z_{j+1}) consécutifs sur la droite, Z_j = première Tour (pivot avant), Z_{j+1} = deuxième Tour (à rebours). Non représentatif par construction (les deux zéros sont sur la droite, aucun zéro hors ligne n'existe à calculer) ; indicatif seulement. Aucun zéro synthétique.

## A. Première Tour : pivot avant, inchangé

- R₁ : p_min(Z_j) ≤ C⁺(Z_j) sur les 299 premières Tours : 299/299 ; k = k_hist sur les 15 états historiques : 15/15 (assert).

## B. Lecture (A) — même règle, pivot attendu de la deuxième Tour = le premier PRÉCÉDENT son occurrence

Cellule de Z_{j+1} = premier anneau depuis l'origine dont le rayon supérieur atteint p_{j−1} (= Occ(Z_j)). V : C⁺_A(Z_{j+1}) < p_min(Z_j) = p_j = Occ(Z_{j+1}).

| mesure (299 paires publiées) | valeur |
|---|---|
| V (rayon terminal de la deuxième Tour sous p_min(Z_j)) | 220/299 |
| V sur les 14 paires des états historiques (Z1..Z15) | 14/14 |
| cible constatée q_A < p_min(Z_j) (forme comptée de V) | 220/299 |
| E ∧ V dans le substitut (R₁ à la première Tour et V à la deuxième) | 220/299 |
| anneaux entre la cellule à rebours et la cellule avant de Z_{j+1} (k_f − k_A) : min / médiane / max | 0 / 2 / 7 |
| k_f − k_A = 0 (le précédent et le suivant dans le même anneau) | 9/299 |
| V faux ⇔ p_j dans l'anneau de p_{j−1} (vérification) | 299/299 |

| bloc de paires | V vrai | premier échec du bloc |
|---|---|---|
| Z1..Z50 | 44/50 | Z17 |
| Z51..Z100 | 41/50 | Z52 |
| Z101..Z150 | 35/50 | Z103 |
| Z151..Z200 | 37/50 | Z151 |
| Z201..Z250 | 32/50 | Z201 |
| Z251..Z299 | 31/49 | Z254 |

Tendance sur les 4999 paires publiées (5000 zéros) :

| bloc | V vrai (A) |
|---|---|
| paires 1..1000 | 586/1000 |
| paires 1001..2000 | 473/1000 |
| paires 2001..3000 | 437/1000 |
| paires 3001..4000 | 381/1000 |
| paires 4001..4999 | 374/999 |

Exemples (premières paires, premiers échecs, Z100, Z200) :

| paire | T(Z_{j+1}) | k_f (avant) | k_A (rebours) | cellule à rebours | premiers dedans | p_min(Z_j) | V |
|---|---|---|---|---|---|---|---|
| (Z1, Z2) | 21.0220 | 10 | 4 | (1.9569, 2.2723] | [2] | 3 | oui |
| (Z2, Z3) | 25.0109 | 14 | 8 | (2.9063, 3.2953] | [3] | 5 | oui |
| (Z3, Z4) | 30.4249 | 22 | 15 | (4.9528, 5.4915] | [5] | 7 | oui |
| (Z4, Z5) | 32.9351 | 26 | 19 | (6.4211, 7.0638] | [7] | 11 | oui |
| (Z17, Z18) | 72.0672 | 95 | 93 | (58.8981, 61.5224] | [59, 61] | 61 | non |
| (Z20, Z21) | 79.3374 | 109 | 107 | (70.5763, 73.4270] | [71, 73] | 73 | non |
| (Z33, Z34) | 111.0295 | 176 | 173 | (135.5256, 139.4151] | [137, 139] | 139 | non |
| (Z41, Z42) | 127.5167 | 212 | 210 | (178.7518, 183.2104] | [179, 181] | 181 | non |
| (Z45, Z46) | 134.7565 | 229 | 226 | (196.4466, 201.0802] | [197, 199] | 199 | non |
| (Z50, Z51) | 146.0010 | 254 | 252 | (228.8745, 233.8527] | [229, 233] | 233 | non |
| (Z99, Z100) | 236.5242 | 474 | 470 | (517.6643, 524.5859] | [521, 523] | 541 | oui |
| (Z199, Z200) | 396.3819 | 897 | 895 | (1208.8639, 1218.4831] | [1213, 1217] | 1223 | oui |

## C. Lecture (B) — la deuxième Tour garde son pivot attendu (p_{j+1}) mais s'arrête à l'anneau précédant son anneau de pivot

| mesure (299 paires publiées) | valeur |
|---|---|
| V (rayon supérieur de l'anneau précédent < p_min(Z_j)) | 88/299 |
| V sur les 14 paires historiques | 0/14 |
| V vrai ⇔ p_j dans l'anneau du pivot avant de Z_{j+1} (occurrence dans sa propre cellule, E082 : 88/300) | 299/299 |
| anneau précédent vide de tout premier | 79/299 |

## D. Lecture (C) — rotation inverse depuis l'origine canonique (rayons décroissants)

- C_0 = exp(φ/T) sur les 300 zéros : max 1.114748 (Z1), min 1.002901 ; tous < 2. Tout anneau k < 0 a un rayon supérieur < C_0 < 2 : aucun premier n'y est jamais atteint. Cette lecture est dégénérée (la règle avec un pivot premier n'y a pas de solution) : elle n'est pas une lecture de l'hypothèse.

## E. Point 1 (sens de « le précédent ») sur une paire non consécutive (Z_j, Z_{j+2}) : les deux sens divergent

Substitut : Occ(Z_{j+2}) = p_{j+1} > p_min(Z_j) = p_j (comme Occ(z*) > p_min(z) sans égalité).

| lecture du « précédent » pour Z_{j+2} | V vrai |
|---|---|
| le premier précédant l'occurrence propre de la deuxième Tour (p_j) | 0/298 (impossible par construction : la cellule atteint p_j) |
| le premier précédant la référence commune p_min(Z_j) (p_{j−1}) | 217/298 |

## F. Constats

1. Lecture (A), la plus littérale (même règle, seule l'orientation arithmétique change) : dans le substitut, V est vrai 220/299 et 14/14 sur les états historiques ; V est faux exactement quand le précédent et le minimum attendu tombent dans le même anneau de la deuxième Tour (anneaux qui s'élargissent avec le rayon : largeur ≈ p·π/T contre écart premier ≈ log p). La tendance sur 5000 zéros est donnée en B.
2. Lecture (B) : V vrai 88/299, 0/14 sur les états historiques ; elle est vraie exactement quand l'occurrence de la deuxième Tour est dans son propre anneau de pivot, ce qui contredit E071 (cellules à un premier) sur les états historiques.
3. Lecture (C) est dégénérée.
4. Le sens de « le précédent » ne compte pas pour une paire consécutive (même premier) et compte pour une paire non consécutive (E) : le maître sémantique doit le fixer.
5. Rien n'est installé ; aucun maître modifié ; aucun zéro hors ligne évalué ; V n'est mesuré que dans le substitut sur la droite, jamais au miroir.
