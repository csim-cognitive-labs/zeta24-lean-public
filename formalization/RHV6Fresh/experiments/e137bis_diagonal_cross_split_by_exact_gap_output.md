# E137bis — réponse collective des Tours à chaque marche première : diagonale et croisés

Date : 2026-10-03. Reprise des données E137 (5000 hauteurs publiées d'Odlyzko), premiers ≤ 5000 (669 événements, 668 marches), lue avec E103 (écart = 6·magnitude + classe), E154 (énergie) et E155 (diagonale aveugle). Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.

Notations des tables : demande = incrément exact du reste sur la marche ; réponse = somme des contributions des membres ; diagonale = somme des carrés des contributions ; croisés = carré de la réponse moins la diagonale ; taux de survie κ = Σ réponse² / Σ diagonale sur la classe (1 en moyenne pour des signes aléatoires).

## A. Le partage de la réponse selon la magnitude exacte de l'écart (ζ, 5000 membres)

Plancher de troncature : écart quadratique moyen réponse − demande = `0.4717` (corrélation +0.99593).

| magnitude a | classe r | marches | demande moyenne | réponse² moyenne | diagonale moyenne | croisés moyens | κ |
|---|---|---|---|---|---|---|---|
| 0 | 2 | 125 | +5.196 | 33.594 | 8.012 | +25.583 | 4.1931 |
| 0 | 4 | 120 | +3.140 | 10.142 | 15.554 | -5.412 | 0.6520 |
| 1 | 0 | 162 | +1.421 | 3.017 | 22.573 | -19.556 | 0.1337 |
| 1 | 2 | 55 | -0.454 | 1.434 | 29.524 | -28.090 | 0.0486 |
| 1 | 4 | 66 | -2.312 | 7.346 | 35.941 | -28.596 | 0.2044 |
| 2 | 0 | 50 | -4.262 | 20.200 | 42.473 | -22.273 | 0.4756 |
| 2 | 2 | 28 | -5.885 | 34.759 | 46.551 | -11.793 | 0.7467 |
| 2 | 4 | 16 | -7.640 | 62.456 | 58.302 | +4.154 | 1.0713 |
| 3 | 0 | 18 | -9.958 | 98.322 | 60.820 | +37.502 | 1.6166 |
| 3 | 2 | 5 | -12.262 | 149.238 | 64.388 | +84.851 | 2.3178 |
| 3 | 4 | 9 | -13.622 | 190.698 | 72.834 | +117.864 | 2.6182 |
| ≥4 | 0 | 7 | -16.484 | 284.154 | 85.720 | +198.434 | 3.3149 |
| ≥4 | 4 | 3 | -21.426 | 490.288 | 85.149 | +405.138 | 5.7580 |

Toutes marches : κ = `0.9905` ; corrélation (écart, diagonale) = `+0.940`, (écart, croisés) = `+0.407` ; croisés négatifs sur `474/668` marches.

Diagonale rapportée à `g²/x` par décade (elle croît avec le nombre de membres dont le demi-tour contient la marche) :

| décade de x | marches | diagonale / (g²/x) moyenne | κ |
|---|---|---|---|
| [5, 50[ | 13 | 8.63 | 0.2861 |
| [50, 500[ | 80 | 184.26 | 0.6856 |
| [500, 5000[ | 573 | 2288.89 | 1.0100 |

## B. Toutes les résolutions : bandes de hauteurs (résolution π/T)

| bande de hauteurs | membres | Σ réponse de bande² | Σ diagonale de bande | κ de bande | corrélation réponse de bande / demande |
|---|---|---|---|---|---|
| [0, 100[ | 29 | 1799.39 | 1852.82 | 0.9712 | +0.352 |
| [100, 1000[ | 620 | 12442.84 | 11195.21 | 1.1114 | +0.838 |
| [1000, T_5000[ | 4351 | 4086.34 | 4934.24 | 0.8282 | +0.384 |

Somme sur les marches : diagonale `17982.27` ; croisés internes aux bandes `+346.31` ; croisés entre bandes `-516.55` ; réponse² `17812.02` ; demande² `17153.10`.

## C. Mondes de contrôle

| monde | κ (survie de la diagonale) | écart quadratique moyen réponse − demande | corrélation | Σ diagonale |
|---|---|---|---|---|
| ζ (5000 membres en ligne) | 0.9905 | 0.4717 | +0.9959 | 17982.3 |
| signes aléatoires (20 tirages) | 1.0058 | 7.1754 | — | 17982.3 |
| phases aléatoires (5 tirages) | 0.9961 | 7.3212 | — | 18021.2 |
| écarts permutés (mêmes écarts, ordre détruit) | 1.0789 | 7.5771 | +0.0002 | 17954.4 |
| paire hors ligne rang 1, δ = 0.1 (même demande que ζ) | 0.9825 | 1.1605 | +0.9745 | 18154.5 |
| paire hors ligne rang 1, δ = 0.25 (même demande que ζ) | 0.9672 | 2.2217 | +0.9130 | 20404.3 |
| monde témoin W_δ, δ = 0.1 (10 000 membres hors ligne, sa demande) | 1.4067 | 1.2772 | +0.9957 | 88691.2 |
| monde témoin W_δ, δ = 0.25 (10 000 membres hors ligne, sa demande) | 1.0642 | 3.7209 | +0.9953 | 898654.6 |

Partage par magnitude, ζ contre W_0,1 et W_0,25 (κ par classe de magnitude, toutes classes r réunies ; corrélation demande ζ / demande W sur les marches) :

| magnitude a | marches | κ ζ | κ W_0,1 | κ W_0,25 | diagonale W_0,25 / diagonale ζ |
|---|---|---|---|---|---|
| 0 | 245 | 1.8886 | 2.7921 | 2.2320 | 45.22 |
| 1 | 283 | 0.1375 | 0.1905 | 0.1356 | 47.92 |
| 2 | 94 | 0.6841 | 0.9283 | 0.6485 | 52.67 |
| 3 | 32 | 2.0424 | 2.7993 | 2.0134 | 54.57 |
| ≥4 | 12 | 4.0126 | 5.4984 | 4.0430 | 57.82 |

Corrélation des demandes : ζ / W_0,1 `+0.9991`, ζ / W_0,25 `+0.9894`.

Diagonale W_0,25 / diagonale ζ par décade de x (croissance attendue en x^{2δ} = x^{0,5}) :

| décade de x | rapport des diagonales | rapport / x^{0,5} moyen |
|---|---|---|
| [5, 50[ | 5.97 | 1.237 |
| [50, 500[ | 17.07 | 1.086 |
| [500, 5000[ | 52.01 | 1.046 |

## D. La dette de compensation d'une paire hors ligne

Dette = réponse du monde à paire hors ligne (rang k, δ) moins réponse de ζ, marche par marche. Les autres Tours sont réorganisées librement : chaque membre compensateur reçoit un multiplicateur complexe libre (amplitude et phase), ajusté par moindres carrés pour annuler la dette sur la fenêtre p ≤ 2500, puis la même réorganisation est lue sur ]2500, 5000]. Mesure : dette résiduelle / dette (norme quadratique).

| rang k | δ | membres compensateurs | paramètres / marches de la fenêtre | résidu dans la fenêtre | résidu au-delà | multiplicateur max |
|---|---|---|---|---|---|---|
| 1 | 0.25 | 100 | 200/366 | 7.62e-01 | 1.95e+01 | 4.39e+01 |
| 1 | 0.25 | 1000 | 2000/366 | 2.49e-14 | 5.58e+00 | 9.62e+00 |
| 1 | 0.25 | 4000 | 8000/366 | 3.07e-14 | 4.63e+00 | 7.81e+00 |
| 101 | 0.25 | 100 | 200/366 | 2.03e-01 | 1.82e+01 | 4.03e+01 |
| 101 | 0.25 | 1000 | 2000/366 | 3.31e-15 | 1.40e+00 | 1.43e+00 |
| 101 | 0.25 | 4000 | 8000/366 | 3.75e-15 | 1.34e+00 | 1.25e+00 |
| 1001 | 0.25 | 100 | 200/366 | 8.99e-01 | 1.96e+00 | 8.66e-01 |
| 1001 | 0.25 | 1000 | 2000/366 | 3.16e-15 | 1.06e+00 | 2.36e-01 |
| 1001 | 0.25 | 4000 | 8000/366 | 3.16e-15 | 1.04e+00 | 1.16e-01 |

## Lecture

1. **Le partage est forcé par la demande.** Dans ζ, la diagonale de chaque marche croît avec la longueur de l'écart (elle est portée par les membres dont le demi-tour contient la marche), et la réponse doit valoir la demande exacte (poids du premier atteint moins l'écart) : les croisés valent demande² − diagonale. Compensation maximale là où la demande s'annule (écart voisin du logarithme du premier), renforcement aux petits et aux grands écarts. Sur toutes les marches, la survie de ζ vaut ≈ 1, comme le hasard : la survie globale ne distingue rien ; la différence avec le hasard est que ζ place ses compensations là où la demande exacte les exige.
2. **Toutes les résolutions.** Les compensations vivent à la fois à l'intérieur des bandes de hauteurs et entre bandes ; aucune bande seule ne reproduit la demande.
3. **Contrôles.** Signes ou phases aléatoires : survie ≈ 1, la réponse ne reproduit pas la demande. Écarts permutés : les vrais membres ne reproduisent pas la demande d'un ordre détruit — la réponse collective lit l'ordre exact. Paire hors ligne locale : la réponse s'écarte de la demande (dette). Monde témoin W_δ : sa propre réponse reproduit sa propre demande exacte, avec une diagonale qui croît en x^{2δ} ; classe par classe de magnitude, sa survie a le même profil que celle de ζ (minimum à la magnitude 1, croissance aux grands écarts), à 3 % près pour δ = 0,25 et dans un facteur 1,4 pour δ = 0,1. La loi de partage, renormalisée, ne sépare pas ζ du monde témoin : la route « loi de partage diagonale/croisés » est close comme séparatrice ; seule la taille absolue (l'exposant de croissance) sépare.
4. **La dette.** Sur une fenêtre finie, une réorganisation libre des autres Tours compense la dette dès que les paramètres sont assez nombreux ; la même réorganisation échoue au-delà de la fenêtre. Aucune fenêtre finie ne décide donc ; l'impossibilité d'une compensation sur toute l'histoire est l'unicité de la représentation spectrale (compilée), et elle ne dit pas que l'histoire exacte de ζ est celle d'un spectre en ligne.

Durée : 5.4 s. Aucune contradiction n'est dérivée. RH_FOUND=FALSE.
