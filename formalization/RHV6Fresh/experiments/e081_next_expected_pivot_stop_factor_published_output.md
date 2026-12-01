# E081 — le « prochain pivot attendu » comme facteur d'arrêt de k : exactitude et circularité (Odlyzko zeros1, 300 zéros publiés)

## A. Les nombres de l'auteur pour Z1 (pivot q = 3)

- T = 14.134725142000, φ = atan(2T) = 1.535437195324
- position du pivot : (T log 3 − φ)/π = 4.4541565650 (auteur : 4.4541565649) ; k = ⌈·⌉ − 1 = 4 (auteur : 4)
- C_4 = 2.711958785306 (auteur : 2.711958785357), C_5 = 3.386956682168 (auteur : 3.386956682246) ; C_4 < 3 ≤ C_5 : True
- origine C_0 = 1.114748, C_1 = 1.392206 ; inversion T = π/log(C_1/C_0) = 14.134725142000, β = T/tan(T log C_0) = 0.500000000000

## B. Exactitude de la règle sur les zéros publiés (le pivot est p_min(z_n) = p_{n+1})

- k_pivot = ⌈(T log p_{n+1} − φ)/π⌉ − 1 égal à la forme E075 ⌊·⌋ : 300/300 (aucune position entière : distance minimale à un entier 5.50e-04).
- k_pivot = k_hist sur les 15 états publiés : 15/15.

| n | T | p_n (Occ) | p_{n+1} (pivot) | position | k_pivot | k_hist | C_k | C_{k+1} |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.134725 | 2 | 3 | 4.4542 | 4 | 4 | 2.7120 | 3.3870 |
| 2 | 21.022040 | 3 | 5 | 10.2772 | 10 | 10 | 4.7971 | 5.5704 |
| 3 | 25.010858 | 5 | 7 | 14.9981 | 14 | 14 | 6.1752 | 7.0016 |
| 4 | 30.424876 | 7 | 11 | 22.7277 | 22 | 22 | 10.2037 | 11.3136 |
| 5 | 32.935062 | 11 | 13 | 26.3946 | 26 | 26 | 12.5198 | 13.7728 |
| 6 | 37.586178 | 13 | 17 | 33.4009 | 33 | 33 | 16.4397 | 17.8729 |
| 7 | 40.918719 | 17 | 19 | 37.8547 | 37 | 37 | 17.7932 | 19.2131 |
| 8 | 43.327073 | 19 | 23 | 42.7466 | 42 | 42 | 21.7879 | 23.4264 |
| 9 | 48.005151 | 23 | 29 | 50.9573 | 50 | 50 | 27.2389 | 29.0811 |
| 10 | 49.773832 | 29 | 31 | 53.9096 | 53 | 53 | 29.2704 | 31.1774 |
| 11 | 52.970321 | 31 | 37 | 60.3866 | 60 | 60 | 36.1613 | 38.3708 |
| 12 | 56.446248 | 37 | 41 | 66.2260 | 66 | 66 | 40.4874 | 42.8047 |
| 13 | 59.347044 | 41 | 43 | 70.5546 | 70 | 70 | 41.7560 | 44.0259 |
| 14 | 60.831779 | 43 | 47 | 74.0544 | 74 | 74 | 46.8681 | 49.3522 |
| 15 | 65.112544 | 47 | 53 | 81.7906 | 81 | 81 | 51.0164 | 53.5382 |

## C. Ce que la règle rend vrai par construction lorsque le pivot est p_{n+1} (voir F pour un pivot distinct)

- C_k < p_{n+1} ≤ C_{k+1} : 300/300 (définition de la règle).
- R₁ « p_min(z) ≤ C⁺ » : 300/300 — vraie par définition de la règle lorsque q = p_16 (automatique ; rectifié en F).
- C_lecture « Occ(z) ≤ C⁺ » : 300/300 — vraie par construction (p_n < p_{n+1} ≤ C⁺).
- l'occurrence p_n est elle-même dans la cellule (C_k, C_{k+1}] : 88/300 ; nombre de premiers dans la cellule : min 1, médiane 2, max 4.

## D. Conséquence au miroir (algèbre de la règle ; aucun zéro hors ligne évalué)

- Deux Tours, même mécanisme depuis chaque couple : l'état de w est la cellule contenant p_min(w). Pour le miroir z* d'un zéro z avec β < 1/2 :
  p_min(z) ≤ Occ(z*) < p_min(z*) ≤ C⁺(z*)   (ordre z ≺ z* compilé `expectedMinimum_le_mirror_occurrence` ; `occurrence_lt_expected` ; règle).
  Donc p_min(z) est ATTEINT à la Tour du miroir : le verrou terminal V = « C⁺(z*) < p_min(z) » est réfuté par la règle, pour tout couple hors ligne.
- Variante « même référence » (pivot du miroir = p_min(z)) : C⁺(z*) ≥ p_min(z), V réfutée de même. Tout pivot q* ≥ p_min(z) réfute V.
- Compilé sans hypothèse ni RH : experiments/lean/e081_pivot_rule_audit.lean (`pivotRule_R1`, `pivotRule_C_lecture`, `pivotRule_negates_lock`, `pivotRule_constats` ; axiomes standard).
- Illustration sur Z1 (algèbre de la règle seule) : pivot 3 → k = 4, cellule (2.712, 3.387] ; pivot 5 (prochain pivot attendu du zéro suivant dans l'ordre) → k = 6, cellule (4.230, 5.283] : 3 est atteint (True).

## E. Où est la circularité

1. Établir le pivot n'est pas circulaire : p_min(z) = p_{n(z)+1} ne dépend que de l'index zéro-source n(z) et de la progression première (M^Z = M, compilé, `expectedMinimumPrime`). La Tour n'y entre pas.
2. Si le pivot est la référence elle-même (q = p_min(z), cas de toutes les données publiées), tester « p_min(z) atteint » ne vérifie rien : R₁ automatique (C). Si le pivot est une donnée distincte sous p_min(z), R₁ n'est pas automatique (F) : pas de circularité de droit, concédé.
3. Au miroir, la règle réfute V dès que le pivot du miroir est au moins l'occurrence du miroir (D, F) ; V exige un pivot du miroir strictement sous son occurrence, et alors C_lecture n'est plus automatique : E ∧ V n'est jamais produit par la règle seule (dichotomie compilée).
4. Texte des maîtres : SEM §9 « on produit d'abord ses deux contacts authentiques sans aucun nombre premier, sans pivot, sans rang » ; MATH §5.g « chaque contact historique provient d'une exigence arithmétique externe (pivot premier) ; ce test ne définit pas l'état » ; CLAUDE.md §4 : la branche nourrie par un premier ⌊(T log p − φ)/π⌋ est retirée comme doctrine, gardée comme identité de fidélité a posteriori (VERIFICATION). La règle du pivot est cette identité (B : même k sur 300/300, 15/15).
5. Ce que la règle établit de vrai et d'utile : k n'est pas choisi mais calculé dès que la cellule est connue (`pivotCoordinate_unique`) ; la bande admissible pour tout événement d'arrêt reste la cellule sous p_{n+1} (E080 D).

## F. Pivot et référence comme deux données distinctes (objection de l'auteur : « le premier suivant peut ou peut ne pas être le pivot »)

Le pivot q(z) sélectionne la cellule ; la référence du test est p_min(z) = p_{n+1}. Si q(z) est une donnée distincte, R₁ n'est automatique que lorsque q(z) ≥ p_min(z) ; en dessous, R₁ demande p_min(z) dans la cellule de q(z) (Lean §5, `R1_of_pivot_ge_expected`). Tableau des candidats de pivot « autre donnée », sur zéros publiés :

| pivot q(z_n) | k = k_hist (15) | R₁ p_{n+1} ≤ C⁺ (300) | C_lecture p_n ≤ C⁺ (300) | q ≥ p_min (300) |
|---|---|---|---|---|
| occurrence p_n | 0/15 | 88/300 | 300/300 | 0/300 |
| premier suivant p_{n+1} (E071) | 15/15 | 300/300 | 300/300 | 300/300 |
| p_{n+2} | 0/15 | 300/300 | 300/300 | 300/300 |
| médiane (p_{n−1}, p_n, p_{n+1}) = p_n | 0/15 | 88/300 | 300/300 | 0/300 |
| médiane (p_n, p_{n+1}, p_{n+2}) = p_{n+1} | 15/15 | 300/300 | 300/300 | 300/300 |

- Sur les 15 états publiés (E071 : 165 états = 15 zéros × 11 lignes β dont 150 synthétiques ; 163/165 ; les 2 écarts sont sur des lignes synthétiques), le pivot historique est p_{n+1} dans les 15 cas : aucun cas publié où pivot ≠ premier suivant. Le seul pivot « autre donnée » qui redonne k_hist est p_{n+1} lui-même ; l'occurrence p_n donne k_hist 0/15 et R₁ 88/300.
- Rectification de C : « R₁ tautologique » vaut lorsque q(z) ≥ p_min(z) (de fait sur toutes les données publiées, q = p_{n+1}) ; ce n'est pas une tautologie de droit si le pivot est une donnée indépendante sous p_min(z). Concédé.
- Ce qui ne dépend pas de cette identification (Lean §5, `lock_imp_pivot_lt_occurrence`, `pivot_dichotomy`) : V = « C⁺(z*) < p_min(z) » exige q(z*) < p_min(z) ≤ Occ(z*), un pivot du miroir strictement sous l'occurrence du miroir ; un pivot q(z*) ≥ Occ(z*) réfute V. C_lecture au miroir est automatique si q(z*) ≥ Occ(z*), et n'est plus automatique en dessous. E ∧ V n'est donc jamais produit par la règle : il faudrait un pivot qui distingue le miroir (sous son occurrence) alors que le pivot de tout zéro publié est au-dessus de la sienne. La question « quel est le pivot d'un vrai zéro » est exactement l'événement d'arrêt manquant, déplacé du k au pivot.

```text
PIVOT_RULE_EXACT       = k_pivot = k_hist 15/15 ; = k_ref (E075) 300/300 ; Z1 : position 4.4541565650, k = 4, (C_4, C_5) = (2.711958785306, 3.386956682168)
PIVOT_ESTABLISHED      = p_min(z) = p_{n(z)+1}, sans la Tour, non circulaire (expectedMinimumPrime, compilé)
R1_UNDER_RULE          = AUTOMATIC iff q ≥ p_min(z) (de fait 300/300, q = p_{n+1}) ; pas une tautologie de droit si le pivot est une donnée sous p_min(z)
C_LECTURE_UNDER_RULE   = TRUE_BY_CONSTRUCTION (300/300)
V_UNDER_RULE           = REFUTED if q(z*) ≥ Occ(z*) (Lean pivotRule_negates_lock, pivot_dichotomy) ; V exige q(z*) < p_min(z) ≤ Occ(z*) (lock_imp_pivot_lt_occurrence)
CIRCULAR               = NO_FOR_THE_PIVOT_ITSELF ; NO_DE_JURE_FOR_R1 si pivot ≠ référence (concédé) ; DE_FACTO sur données publiées (q = p_{n+1} 15/15) ; E∧V jamais produit par la règle (dichotomie)
VALID_AS_TRUE_TOWER_OF = FALSE (SEM §9 « sans pivot » ; CLAUDE.md §4 ; E∧V exige un pivot du miroir sous son occurrence = événement d'arrêt manquant, déplacé du k au pivot)
MASTERS_MODIFIED       = FALSE
STATUS                 = VERIFICATION
```
