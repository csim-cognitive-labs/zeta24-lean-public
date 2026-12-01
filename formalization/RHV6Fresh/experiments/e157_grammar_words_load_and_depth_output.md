# E157 — grammaire première : mots (magnitude, transition), canaux, profondeur des contrôles, budget global

Premiers ≤ 1e+07, poids exacts log p (puissances de premiers hors canaux, négligeables ici), 300 hauteurs d'Odlyzko. Script : `e157_grammar_words_load_and_depth.py`.

## A. La grammaire exacte et ses attentes

664577 premiers > 3, 664576 transitions. Classes : r = 0 : 286009, r = 2 : 189284, r = 4 : 189283. Alternance des classes non nulles : 0 violation sur 378566 paires (compilé : aucune).

| transition | classe | effectif | fréquence | magnitude moyenne a | écart moyen |
|---|---|---|---|---|---|
| AA | 0 | 143099 | 0.2153 | 2.758 | 16.546 |
| AB | 2 | 189284 | 0.2848 | 1.847 | 13.084 |
| BA | 4 | 189283 | 0.2848 | 1.779 | 14.673 |
| BB | 0 | 142910 | 0.2150 | 2.774 | 16.644 |

Deux pas : min p_(n+2) − p_n = 6 (plancher compilé 6). Deux changements consécutifs : 208718 cas (0.314), égalité p_(n+2) − p_n = 6(a_n + a_(n+1) + 1) : exacte partout. Retour à l'état de départ ⟺ deux pas ≡ 0 mod 6 : exact partout.

Les maintiens (AA, BB) sont moins fréquents que les changements et portent une magnitude plus grande : un maintien exige un écart multiple de 6, au moins 6. C'est l'attente grammaticale : la classe fixe le reste de l'écart modulo 6, la magnitude porte tout le reste.

* mot de longueur 2 : dette miroir énergétique Σ 4d·g sur le mot − 4d·log(p_fin/p_début) : max 5.5e-16 (d = 0.1)
* mot de longueur 10 : dette miroir énergétique Σ 4d·g sur le mot − 4d·log(p_fin/p_début) : max 4.5e-16 (d = 0.1)
* mot de longueur 1000 : dette miroir énergétique Σ 4d·g sur le mot − 4d·log(p_fin/p_début) : max 9.3e-16 (d = 0.1)

Sur tout mot, la dette miroir énergétique est 4d fois le logarithme du rapport des extrémités : la structure interne du mot (transitions, magnitudes, ordre) n'y entre pas. C'est la translation rigide déjà compilée, lue mot par mot. Elle est positive pour tout d non nul et tend vers 0 avec d.

## B. Contrôles à profondeur grammaticale croissante (échelle de bloc fixée)

Tr = ⟨G²⟩/⟨Σ_cellule w²⟩, G = Σ_cellule w − largeur exacte, moyenne sur les décades [10⁴,10⁵], [10⁵,10⁶], [10⁶,10⁷] ; dérive = écart maximal du rang de position, en écarts moyens. Les surrogats G1 à G3 satisfont exactement la grammaire modulo 6 (même suite d'états, mêmes transitions, alternance) ; G2, G3 conservent en plus le voisinage de magnitude d'origine.

| échelle de bloc | monde | T_1 | T_10 | T_100 | T_300 | dérive |
|---|---|---|---|---|---|---|
| — | ζ | 0.058 | 0.147 | 0.210 | 0.286 | 0 |
| 1000 | G0 écarts permutés (grammaire détruite) | 0.044 | 0.249 | 0.455 | 0.493 | 70 |
| 1000 | G1 même classe r à chaque rang (trajectoire A/B et transitions conservées) | 0.072 | 0.247 | 0.400 | 0.450 | 61 |
| 1000 | G2 + même magnitude précédente | 0.220 | 0.183 | 0.398 | 0.465 | 69 |
| 1000 | G3 + mêmes magnitudes précédente et suivante | 0.066 | 0.177 | 0.339 | 0.424 | 61 |
| 1000 | M magnitudes conservées à chaque rang, classes permutées (grammaire détruite) | 0.059 | 0.144 | 0.222 | 0.320 | 9 |
| 100000 | G0 écarts permutés (grammaire détruite) | 14.999 | 5.150 | 1.683 | 1.147 | 2613 |
| 100000 | G1 même classe r à chaque rang (trajectoire A/B et transitions conservées) | 16.024 | 5.829 | 1.760 | 1.159 | 2750 |
| 100000 | G2 + même magnitude précédente | 17.710 | 6.055 | 1.814 | 1.221 | 2802 |
| 100000 | G3 + mêmes magnitudes précédente et suivante | 17.104 | 6.038 | 1.778 | 1.149 | 2867 |
| 100000 | M magnitudes conservées à chaque rang, classes permutées (grammaire détruite) | 0.071 | 0.178 | 0.235 | 0.321 | 81 |

Lecture : à échelle de bloc fixée, conserver toute la grammaire modulo 6 (G1 : même suite d'états, mêmes transitions, alternance exacte) ne ramène pas ζ : le transfert reste celui des écarts permutés sans grammaire (G0), jusqu'à 16 à la résolution la plus grossière pour des blocs de 100 000. Conserver en plus le voisinage immédiat de magnitude (G2, G3) ne change rien d'appréciable. Conserver les magnitudes à leur rang en détruisant la grammaire (M) ramène ζ à toutes les résolutions. La régularité de ζ aux résolutions des Tours est portée par l'ordre à longue portée des magnitudes, pas par la grammaire modulo 6 : la classe ne déplace un événement que d'au plus quatre unités, la dérive vient de la suite des magnitudes.

## C. Canaux de transition de ζ : énergie de canal et croisés entre canaux

Pour chaque cellule exacte de la Tour de ligne : G_τ = poids du canal τ dans la cellule − largeur × densité du canal (densité empirique de la décade). Tr_τ = ⟨G_τ²⟩/⟨Σ w² du canal⟩ ; croisés = ⟨G²⟩ − Σ_τ⟨G_τ²⟩.

| monde | T_j | Tr_AA | Tr_AB | Tr_BA | Tr_BB | Σ canaux / total | croisés / total |
|---|---|---|---|---|---|---|---|
| ζ | T_1 | 0.441 | 0.296 | 0.297 | 0.397 | 16.758 | -15.758 |
| ζ | T_100 | 0.479 | 0.213 | 0.212 | 0.530 | 1.737 | -0.737 |
| signes aléatoires | T_1 | 0.287 | 1.455 | 1.447 | 1.412 | 1.405 | -0.405 |
| signes aléatoires | T_100 | 1.014 | 1.259 | 1.097 | 1.046 | 1.055 | -0.055 |
| signes cohérents β₀ = 0,8 | T_1 | 16.398 | 17.387 | 17.006 | 15.233 | 0.257 | +0.743 |
| signes cohérents β₀ = 0,8 | T_100 | 1.780 | 1.555 | 1.498 | 1.697 | 0.315 | +0.685 |

Lecture : dans ζ chaque canal pris seul est plus régulier que le hasard (Tr_τ de 0,2 à 0,5) ; les canaux AB et BA sont les plus réguliers, parce que l'alternance stricte verrouille leurs effectifs à une unité près sur toute fenêtre (la grammaire se voit ici). Mais la somme est bien plus régulière que chaque canal : les croisés entre canaux sont fortement négatifs (−15,8 fois l'énergie totale à T_1) ; les canaux se compensent entre eux et seule leur somme suit le fond. Signes aléatoires : canaux poissonniens, croisés faibles. Signes cohérents (même grammaire, membres hors ligne) : canaux non bornés, croisés positifs, les canaux se renforcent : le membre hors ligne est présent dans chaque canal à la fois. Séparer par transition ne crée pas de contrainte nouvelle : la compensation passe entre les canaux, et la grammaire, identique dans les trois mondes, ne sépare pas ; ce qui sépare est encore l'organisation des poids signés.

## D. Profondeur radiale → 0 : ce que voient le budget global, la Tour et l'exposant

Inégalité rang–trace de zeta23 au paramètre 2 : prix d'un zéro simple en ligne 3, d'un zéro double en ligne 4, d'une paire hors ligne 4, quelle que soit sa profondeur (tension compilée dans zeta23). Dette locale de la Tour sur deux pas alternés au premier p : 4d·log(1 + 6(a + a' + 1)/p). Excès d'exposant du reste : d.

| profondeur d | prix rang–trace d'une paire | prix d'un double en ligne | dette sur deux pas (p ≈ 10⁶, a + a' + 1 = 3) | dette sur [10⁶, 10⁷] | excès d'exposant |
|---|---|---|---|---|---|
| 0.25 | 4 | 4 | 1.80e-05 | 2.30e+00 | 0.25 |
| 0.1 | 4 | 4 | 7.20e-06 | 9.21e-01 | 0.1 |
| 0.01 | 4 | 4 | 7.20e-07 | 9.21e-02 | 0.01 |
| 0.0001 | 4 | 4 | 7.20e-09 | 9.21e-04 | 0.0001 |

Le budget global ne voit pas la profondeur (une paire coûte comme un double en ligne) ; la dette locale et l'excès d'exposant la voient, mais linéairement, et tendent vers 0 avec elle. Un résultat de densité (proportion sur une fenêtre de hauteurs) est aveugle à tout ensemble de zéros de proportion nulle, en particulier à une seule paire ; une seule paire suffit à porter l'exposant au-dessus d'un demi (compilé).

## Verdict

* A : la grammaire est exacte et ses attentes se calculent (classe, magnitude, retour d'état, plancher à deux pas, égalité des deux changements consécutifs) ; sur tout mot la dette miroir est fixée par les extrémités.
* B : la régularité de ζ aux résolutions des Tours n'est pas restaurée par la grammaire modulo 6 ; elle l'est par l'ordre des magnitudes. La grammaire n'est pas inutile — elle fixe exactement le reste modulo 6 de chaque sollicitation — mais la part qui organise les compensations est la suite des magnitudes, c'est-à-dire la position exacte des premiers.
* C : par canal de transition, ζ est plus régulière que le hasard (AB et BA verrouillés par l'alternance), mais sa régularité d'ensemble est faite de compensations entre canaux ; un monde à membres hors ligne de même grammaire renforce entre canaux. La grammaire, la même partout, ne sépare pas.
* D : budget global (densité) et dette locale (Tour) s'annulent ensemble quand la profondeur tend vers 0 ; aucun des deux, ni leur réunion, n'interdit une paire isolée : il faut l'exposant critique du reste.

Temps : 3.5 s.
