# E155 — tentative de réfutation de E154 sur l'axe algébrique exact (sans Li)

Premiers ≤ 1e+07 et puissances de premiers, poids exacts, 300 hauteurs d'Odlyzko. Script : `e155_diagonal_refutation_exact_axis.py`. Aucune moyenne de comptage (Li) n'entre dans les mesures : chaque cellule est l'intervalle exact entre deux contacts, chaque masse de fond est la largeur exacte de la cellule.

## A. Le même écart exact lu trois fois ; télescopage sur une chaîne

Sur les 664578 écarts consécutifs ≤ 10⁷ : max |g_n − (Λ(p_(n+1)) − Λ(p_n))| = 0.0e+00 (identité exacte). Lecture verticale (T/π)·g_n, radiale β·g_n, énergétique 2β·g_n.

| hauteur | écart premier fixé (p, p') | demi-tours (T/π)·g | radial β = 1/2 | radial témoin 1/2 + 0,1 | énergie 2β·g en ligne |
|---|---|---|---|---|---|
| T_1 = 14.13 | (2, 3) | 1.8243 | 0.20273 | 0.24328 | 0.40547 |
| T_1 = 14.13 | (1000003, 1000033) | 0.0001 | 0.00001 | 0.00002 | 0.00003 |
| T_100 = 236.52 | (2, 3) | 30.5267 | 0.20273 | 0.24328 | 0.40547 |
| T_100 = 236.52 | (1000003, 1000033) | 0.0023 | 0.00001 | 0.00002 | 0.00003 |
| T_300 = 541.85 | (2, 3) | 69.9328 | 0.20273 | 0.24328 | 0.40547 |
| T_300 = 541.85 | (1000003, 1000033) | 0.0052 | 0.00001 | 0.00002 | 0.00003 |

À écart fixé, le nombre de demi-tours croît comme la hauteur : la Tour sur-résout le même axe discret ; la lecture radiale de ce même écart ne dépend pas de la hauteur.

Chaîne des 586081 premiers de [10⁶, 10⁷] : écart radial miroir cumulé Σ 2d·g_n = 0.460516238600 ; 2d·log(p_b/p_a) = 0.460516238600 ; même somme sur les écarts permutés = 0.460516238600. L'accumulation radiale sur les écarts exacts est le facteur d'amplitude des extrémités ; aucun écart intermédiaire, aucun ordre n'y laisse de trace. C'est la translation rigide (facteur x^{2d}) déjà compilée, pas une contrainte nouvelle.

## C. Mondes de contrôle : la diagonale contrôle-t-elle le transfert ?

Signes cohérents : chaque poids garde sa valeur absolue exacte Λ(n) ; le signe vaut −1 avec probabilité ½·n^(β₀−1)·(1 − cos(T₀ log n)), T₀ = T_1 = 14.1347. Espérance du poids : Λ(n)·(1 − n^(β₀−1)(1 − cos(T₀ log n))), série de Dirichlet = −ζ'/ζ(s) − (−ζ'/ζ)(s + 1 − β₀) + ½[(−ζ'/ζ)(s + 1 − β₀ − iT₀) + (−ζ'/ζ)(s + 1 − β₀ + iT₀)] : pôles en β₀ et β₀ ± iT₀, membres hors ligne. Même support, |w| = Λ, w² = Λ² exactement : la diagonale est identique à celle de ζ, terme à terme.

| monde | Σw²/(x log x) à 10⁷ | exposant local de ∫A(e^u)² du par demi-décade, [10⁴, 10⁷] | max |A|/√(x log x) sur [10⁴, 10⁷] |
|---|---|---|---|
| ζ (poids exacts) | 0.9377 | 1.0051 | 0.01 |
| signes aléatoires (|w| = Λ) | 0.9377 | 1.1455 | 0.38 |
| signes cohérents β₀ = 0.8 (|w| = Λ) | 0.9377 | 1.5773 | 21.89 |
| signes cohérents β₀ = 0.65 (|w| = Λ) | 0.9377 | 1.1650 | 2.59 |
| écarts permutés par blocs de 10 | 0.9377 | 0.6195 | 0.02 |
| écarts permutés par blocs de 1000 | 0.9377 | 0.5100 | 0.37 |
| écarts permutés par blocs de 100000 | 0.9391 | 0.0379 | 11.50 |
| Cramér (densité seule) | 0.9386 | 0.4991 | 1.08 |

ζ : exposant 1 (critique) ; un membre de partie réelle β₀ impose 2β₀ (signes cohérents 0,8 : 1,58). Pour les mondes aléatoires (signes, écarts permutés, Cramér) l'exposant est celui d'une seule trajectoire et n'est pas significatif ; la colonne de droite dit la taille : bornée (ordre 1) pour les signes aléatoires et Cramér, très grande pour les écarts permutés sur de longs blocs (dérive de marche aléatoire : la position du n-ième événement s'écarte de l'ordre de √B écarts).

### Transfert Tr = ⟨G²⟩/⟨Σ_cellule w²⟩ aux résolutions π/T_j (cellules exactes de la Tour de ligne)

G = Σ_cellule w − largeur exacte de la cellule (fond de densité 1 ; 0 pour les signes aléatoires).

| monde | T_1 | T_10 | T_30 | T_100 | T_200 | T_300 | pente de Tr par décade (T_100) |
|---|---|---|---|---|---|---|---|
| ζ (poids exacts) | 0.053 | 0.144 | 0.161 | 0.208 | 0.268 | 0.285 | -0.023 (0.22, 0.21, 0.19) |
| signes aléatoires (|w| = Λ) | 0.854 | 1.150 | 1.307 | 1.118 | 1.113 | 1.093 | -0.041 (1.14, 1.28, 0.94) |
| signes cohérents β₀ = 0.8 (|w| = Λ) | 91.762 | 26.941 | 13.268 | 5.908 | 3.716 | 2.828 | +0.428 (1.65, 4.26, 11.82) |
| signes cohérents β₀ = 0.65 (|w| = Λ) | 1.260 | 0.492 | 0.324 | 0.304 | 0.316 | 0.334 | -0.004 (0.30, 0.32, 0.29) |
| écarts permutés par blocs de 10 | 0.044 | 0.144 | 0.175 | 0.229 | 0.277 | 0.291 | -0.077 (0.28, 0.22, 0.19) |
| écarts permutés par blocs de 1000 | 0.088 | 0.192 | 0.329 | 0.390 | 0.448 | 0.482 | -0.148 (0.49, 0.43, 0.25) |
| écarts permutés par blocs de 100000 | 15.423 | 5.341 | 3.167 | 1.807 | 1.337 | 1.169 | -0.240 (2.99, 1.44, 0.99) |
| Cramér (densité seule) | 0.869 | 0.925 | 0.909 | 0.979 | 0.921 | 0.908 | +0.008 (0.98, 0.93, 1.02) |

Lecture :
* ζ : Tr nettement sous 1 à toutes les résolutions mesurées (0,05 à 0,29), sans croissance par décade : plus régulier que le hasard.
* Signes aléatoires et Cramér : Tr voisin de 1 (variance de Poisson), borné, plat : le hasard est critique ; détruire l'ordre localement ne fait pas exploser le transfert, il ramène au niveau poissonnien.
* Écarts permutés : blocs de 10, Tr identique à ζ (l'ordre interne de dix écarts ne compte pas) ; blocs de 1000, Tr monte vers le niveau poissonnien aux résolutions fines ; blocs de 100 000, Tr explose aux résolutions grossières (15 à T_1) et redescend vers 1 aux résolutions fines : une réorganisation à longue portée est invisible à résolution fine et énorme à résolution grossière. Même distribution d'écarts, même diagonale à 0,2 % près, transfert non borné : le contrôle doit tenir à toutes les résolutions, grossières comprises.
* Signes cohérents : même support, même diagonale terme à terme, |w| = Λ ; Tr explose (β₀ = 0,8 : 92 à T_1, croissance +0,43 par décade à T_100) et l'énergie prend l'exposant 2β₀. La diagonale ne contrôle pas le transfert.

## B. Exposition aux contacts propres (sinus, cosinus, carré)

Au contact propre de la Tour (β, T), Θ = kπ : sin Θ = 0, cos Θ = ±1, la projection réelle du terme vaut ± son rayon et son énergie le carré du rayon, x^{2β}/(β² + T²) (compilé, terme propre). Échantillonnage du reste non lissé Σ_{n ≤ x} w(n) − (x − log 2π) (sa phase est celle de la Tour ; le lissage la décale) aux contacts propres, comparé aux milieux de cellule (Θ = kπ + π/2, cos Θ = 0).

| monde | Tour lue | exposant de ⟨A²⟩ aux contacts, [10³, 10⁷] | aux milieux | rapport contacts/milieux |
|---|---|---|---|---|
| ζ | (β = 0.5, T_1) | 0.836 | 1.109 | 0.52 |
| signes cohérents β₀ = 0,8 | (β = 0.8, T_1) | 1.578 | 1.579 | 0.86 |

Pour un terme seul, l'exposition au contact est exacte (compilée) : la projection réelle vaut le rayon. Dans le reste entier, la Tour d'un seul membre n'isole pas ce membre : dans ζ le membre T_1 n'est qu'un terme parmi tous (rapport contacts/milieux < 1) ; dans le monde cohérent l'exposant 2β₀ se lit aux contacts comme aux milieux, porté par le membre réel. L'échantillonnage aux contacts est une lecture, pas un mécanisme.

## Verdict

* A : l'accumulation radiale miroir sur les écarts exacts se télescope en facteur d'amplitude des extrémités ; écarts et ordre n'y laissent aucune trace ; aucune contrainte nouvelle (identité compilée).
* C : la diagonale (|w| = Λ, w² = Λ²), le support, la densité et la distribution des écarts ne contrôlent pas le transfert. Deux témoins : signes cohérents (même support, même diagonale terme à terme, membres hors ligne, exposant 2β₀, Tr croissant) ; écarts permutés sur de longs blocs (même distribution d'écarts, Tr non borné aux résolutions grossières). La route « diagonale petite + transfert ⟹ énergie critique » de E154 reste vraie comme implication, mais la diagonale n'apporte rien au transfert : la pièce manquante n'est pas une borne quadratique, c'est une loi de corrélation des poids signés exacts, à toutes les résolutions.
* Ce que les mondes séparent : ordre détruit localement → Tr ≈ 1 (poissonnien, critique) ; ζ → Tr nettement sous 1, sans croissance ; organisation cohérente ou dérive à longue portée → Tr non borné. Le troisième niveau (w = Λ exactement) est zêta elle-même : aucun témoin n'y existe sans contre-exemple ; la loi cherchée doit lire ce qui fixe à la fois les signes et l'ordre des événements, c'est-à-dire la structure multiplicative (le produit d'Euler), à toutes les résolutions des Tours.

Temps : 4.5 s.
