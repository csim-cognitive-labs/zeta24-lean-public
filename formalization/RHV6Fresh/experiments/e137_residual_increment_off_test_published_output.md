# E137 — le reste arithmétique, ses états successifs, et le test hors ligne sur l'incrément résiduel

Date : 2026-09-30. Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.

Données : 5000 hauteurs publiées d'Odlyzko ; premiers ≤ 2000 (303 événements, 302 marches).

## Temps 1 à 3 — le fond lisse retiré, le reste, deux états successifs

Fond lisse `S(x) = x − log 2π − ½·log(1 − x^{−2})` ; reste `R(x) = ψ(x) − S(x)` ; états `x_n = p_n + ½` ; incrément exigé par la marche `n → n+1` : `ΔR_n = [ψ(p_{n+1}) − ψ(p_n)] − [S(x_{n+1}) − S(x_n)]`.

| grandeur | valeur |
|---|---|
| reste R : minimum / maximum sur les 303 états | -21.7018 / +23.5148 |
| max de \|R(x)\|/√x | 0.6006 |
| incrément exigé ΔR : minimum / maximum | -24.3861 / +5.6004 |
| marches à incrément > 0 / < 0 | 181 / 121 |
| marches sans puissance de premier intercalée (ψ avance de log p_{n+1} exactement) | 275 / 302 |
| sur ces marches : écart max entre ΔR_n et log p_{n+1} − g_n | 4.46e-02 |

| écart g | marches | ΔR moyen | log p moyen − g |
|---|---|---|---|
| 2 | 60 | +4.1892 | +4.1891 |
| 4 | 59 | +2.3973 | +2.3973 |
| 6 | 71 | +0.5989 | +0.5989 |
| 8 | 25 | -1.2429 | -1.2429 |
| 10 | 25 | -3.2520 | -3.2520 |
| 12 | 17 | -5.0729 | -5.0730 |
| 14 | 6 | -7.3983 | -7.3983 |

Ligne factuelle : l'incrément exigé est le poids du premier atteint moins la longueur de l'écart, à `0,045` près au plus (terme des zéros triviaux, aux petits x) ; il est positif pour les petits écarts, négatif pour les grands.

## Temps 4 — la contribution différentielle du passage spectral

Chaque membre `ρ` apporte à la marche `[x_n, x_{n+1}]` la contribution `c_ρ(n) = −2·Re[(x_{n+1}^ρ − x_n^ρ)/ρ]` ; la somme sur les membres doit valoir `ΔR_n`. Préfixes : K premières hauteurs.

| K | écart quadratique moyen entre Σ c_ρ(n) et ΔR_n | écart max | corrélation |
|---|---|---|---|
| 10 | 3.8743 | 16.2950 | +0.3656 |
| 100 | 2.6549 | 12.2182 | +0.7705 |
| 1000 | 0.7278 | 2.6624 | +0.9853 |
| 5000 | 0.1526 | 0.6166 | +0.9993 |

Plancher de troncature (monde réel, 5000 hauteurs) : écart quadratique moyen `0.1526`, écart max `0.6166`.

Amplitude de la contribution d'un seul membre, moyenne quadratique sur les marches :

| rang du membre | hauteur | β = 1/2 | β = 1/2 − 0,25 | β = 1/2 + 0,25 | rapport (haut / en ligne) |
|---|---|---|---|---|---|
| 1 | 14.135 | 0.45269 | 0.12037 | 2.09770 | 4.634 |
| 101 | 237.770 | 0.23150 | 0.04220 | 1.32855 | 5.739 |
| 1001 | 1420.417 | 0.04269 | 0.00737 | 0.25604 | 5.998 |
| 4001 | 4507.745 | 0.01307 | 0.00228 | 0.07802 | 5.969 |

## Temps 5 — un passage hors ligne peut-il produire l'incrément exigé ?

Monde modifié : les deux zéros de rangs k, k+1 sont remplacés par deux membres à leur hauteur moyenne, en `1/2 ∓ δ` (comptage gardé). `δ = 0` isole l'effet du seul déplacement de hauteur ; `δ > 0` ajoute le passage horizontal. Mesure : écart quadratique moyen entre l'incrément produit et l'incrément exigé, sur toutes les marches.

| rang k | hauteur | δ | écart quadratique moyen | rapport au plancher | écart max | marche du plus grand écart (p_n → p_{n+1}) |
|---|---|---|---|---|---|---|
| 1 | 17.578 | 0.0 | 1.0578 | 6.93 | 5.8793 | 113 → 127 |
| 1 | 17.578 | 0.05 | 1.0872 | 7.13 | 5.9804 | 113 → 127 |
| 1 | 17.578 | 0.25 | 2.1788 | 14.28 | 9.8508 | 523 → 541 |
| 1 | 17.578 | 0.45 | 7.7287 | 50.66 | 28.5965 | 887 → 907 |
| 101 | 238.663 | 0.0 | 0.1942 | 1.27 | 0.6991 | 1879 → 1889 |
| 101 | 238.663 | 0.05 | 0.2032 | 1.33 | 0.7587 | 1879 → 1889 |
| 101 | 238.663 | 0.25 | 0.9625 | 6.31 | 3.5230 | 1951 → 1973 |
| 101 | 238.663 | 0.45 | 5.0332 | 32.99 | 20.5300 | 1951 → 1973 |
| 1001 | 1421.134 | 0.0 | 0.1597 | 1.05 | 0.6597 | 1277 → 1279 |
| 1001 | 1421.134 | 0.05 | 0.1613 | 1.06 | 0.6712 | 1277 → 1279 |
| 1001 | 1421.134 | 0.25 | 0.2745 | 1.80 | 1.0266 | 1277 → 1279 |
| 1001 | 1421.134 | 0.45 | 1.0899 | 7.14 | 3.3179 | 1811 → 1823 |
| 4001 | 4507.978 | 0.0 | 0.1567 | 1.03 | 0.6058 | 1879 → 1889 |
| 4001 | 4507.978 | 0.05 | 0.1571 | 1.03 | 0.6051 | 1879 → 1889 |
| 4001 | 4507.978 | 0.25 | 0.1764 | 1.16 | 0.6189 | 1987 → 1993 |
| 4001 | 4507.978 | 0.45 | 0.3620 | 2.37 | 1.2666 | 1913 → 1931 |

Excès propre au passage horizontal (incrément du monde `δ` moins incrément du monde `δ = 0`), comparé à la formule `−2·Re ∫ x^{ρ₀−1}·(x^δ + x^{−δ} − 2) dx` sur chaque marche (`ρ₀ = 1/2 + iT`) :

| rang k | δ | excès mesuré (moyenne quadratique) | écart max à la formule | facteur moyen (x^δ + x^{−δ})/2 sur les marches |
|---|---|---|---|---|
| 1 | 0.05 | 0.04307 | 7.11e-15 | 1.0536 |
| 1 | 0.25 | 1.33703 | 3.20e-14 | 2.6818 |
| 1 | 0.45 | 7.04386 | 1.15e-13 | 9.9900 |
| 101 | 0.05 | 0.02799 | 4.95e-15 | 1.0536 |
| 101 | 0.25 | 0.89622 | 7.55e-15 | 2.6818 |
| 101 | 0.45 | 4.98518 | 9.77e-15 | 9.9900 |
| 1001 | 0.05 | 0.00571 | 5.20e-15 | 1.0536 |
| 1001 | 0.25 | 0.18407 | 6.00e-15 | 2.6818 |
| 1001 | 0.45 | 1.03661 | 4.22e-15 | 9.9900 |
| 4001 | 0.05 | 0.00162 | 4.00e-15 | 1.0536 |
| 4001 | 0.25 | 0.05204 | 5.42e-15 | 2.6818 |
| 4001 | 0.45 | 0.29147 | 2.94e-15 | 9.9900 |

Seuil de visibilité : amplitude `2·x^{1/2+δ}/‖ρ‖` du membre haut, comparée au plancher de troncature (`0.1526`) et à la taille mesurée du reste (`max |R|/√x = 0.6006`).

| rang k | hauteur T | δ | x où 2·x^{1/2+δ}/T = plancher | x où 2·x^{1/2+δ}/T = √x |
|---|---|---|---|---|
| 1 | 17.6 | 0.05 | 1.7 | 7.57e+18 |
| 1 | 17.6 | 0.25 | 1.48 | 5.97e+03 |
| 1 | 17.6 | 0.45 | 1.36 | 125 |
| 101 | 238.7 | 0.05 | 196 | 3.43e+41 |
| 101 | 238.7 | 0.25 | 47.9 | 2.03e+08 |
| 101 | 238.7 | 0.45 | 21.2 | 4.12e+04 |
| 1001 | 1421.1 | 0.05 | 5.01e+03 | 1.08e+57 |
| 1001 | 1421.1 | 0.25 | 517 | 2.55e+11 |
| 1001 | 1421.1 | 0.45 | 139 | 2.17e+06 |
| 4001 | 4508.0 | 0.05 | 4.09e+04 | 1.15e+67 |
| 4001 | 4508.0 | 0.25 | 2.41e+03 | 2.58e+13 |
| 4001 | 4508.0 | 0.45 | 468 | 2.82e+07 |

## Temps 6 — le même test avec toutes les rigidités ensemble

Un passage hors ligne placé entre deux zéros en ligne doit satisfaire en même temps : le quartet (paire symétrique à même hauteur), l'ordre des membres et le rang, l'événement premier complet du raccord, le comptage des membres, la somme globale `Σ 1/ρ`, l'orientation du raccord, la neutralité de la charge de la fibre, la séparation par un préfixe analytique, et l'incrément résiduel exigé par chaque marche première. Deux façons de le placer : **insertion** (la paire s'ajoute aux 5000 zéros) ou **remplacement** (la paire prend la place de deux zéros voisins, comptage gardé).

| rang k | δ | placement | quartet | événement du raccord légal | comptage (excès de membres) | Δ(Σ 1/ρ) relatif | transport au raccord horizontal M^{2δ} | log charge de la fibre | séparé par un préfixe | incrément résiduel : écart / plancher |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0.05 | insertion | oui | oui | +2 | +2.83e-01 | 1.116 (> 1 : renversé) | -5.27e-03 (≠ 0) | non | 6.35 |
| 1 | 0.05 | remplacement | oui | oui | +0 | -3.47e-02 | 1.116 (> 1 : renversé) | -5.27e-03 (≠ 0) | non | 7.13 |
| 1 | 0.25 | insertion | oui | oui | +2 | +2.83e-01 | 1.732 (> 1 : renversé) | -2.63e-02 (≠ 0) | non | 14.51 |
| 1 | 0.25 | remplacement | oui | oui | +0 | -3.49e-02 | 1.732 (> 1 : renversé) | -2.63e-02 (≠ 0) | non | 14.28 |
| 1 | 0.45 | insertion | oui | oui | +2 | +2.82e-01 | 2.688 (> 1 : renversé) | -4.74e-02 (≠ 0) | non | 51.55 |
| 1 | 0.45 | remplacement | oui | oui | +0 | -3.52e-02 | 2.688 (> 1 : renversé) | -4.74e-02 (≠ 0) | non | 50.66 |
| 101 | 0.05 | insertion | oui | oui | +2 | +1.54e-03 | 1.882 (> 1 : renversé) | +3.70e-04 (≠ 0) | non | 3.36 |
| 101 | 0.05 | remplacement | oui | oui | +0 | -6.47e-08 | 1.882 (> 1 : renversé) | +3.70e-04 (≠ 0) | non | 1.33 |
| 101 | 0.25 | insertion | oui | oui | +2 | +1.54e-03 | 23.601 (> 1 : renversé) | +1.85e-03 (≠ 0) | non | 8.92 |
| 101 | 0.25 | remplacement | oui | oui | +0 | -6.95e-08 | 23.601 (> 1 : renversé) | +1.85e-03 (≠ 0) | non | 6.31 |
| 101 | 0.45 | insertion | oui | oui | +2 | +1.54e-03 | 295.985 (> 1 : renversé) | +3.33e-03 (≠ 0) | non | 35.63 |
| 101 | 0.45 | remplacement | oui | oui | +0 | -8.08e-08 | 295.985 (> 1 : renversé) | +3.33e-03 (≠ 0) | non | 32.99 |
| 1001 | 0.05 | insertion | oui | oui | +2 | +4.33e-05 | 2.454 (> 1 : renversé) | +1.26e-05 (≠ 0) | non | 1.14 |
| 1001 | 0.05 | remplacement | oui | oui | +0 | -3.32e-11 | 2.454 (> 1 : renversé) | +1.26e-05 (≠ 0) | non | 1.06 |
| 1001 | 0.25 | insertion | oui | oui | +2 | +4.33e-05 | 89.067 (> 1 : renversé) | +6.31e-05 (≠ 0) | non | 1.99 |
| 1001 | 0.25 | remplacement | oui | oui | +0 | -3.71e-11 | 89.067 (> 1 : renversé) | +6.31e-05 (≠ 0) | non | 1.80 |
| 1001 | 0.45 | insertion | oui | oui | +2 | +4.33e-05 | 3232.166 (> 1 : renversé) | +1.14e-04 (≠ 0) | non | 7.38 |
| 1001 | 0.45 | remplacement | oui | oui | +0 | -4.61e-11 | 3232.166 (> 1 : renversé) | +1.14e-04 (≠ 0) | non | 7.14 |
| 4001 | 0.05 | insertion | oui | oui | +2 | +4.30e-06 | 2.869 (> 1 : renversé) | +1.32e-05 (≠ 0) | non | 1.03 |
| 4001 | 0.05 | remplacement | oui | oui | +0 | -3.61e-14 | 2.869 (> 1 : renversé) | +1.32e-05 (≠ 0) | non | 1.03 |
| 4001 | 0.25 | insertion | oui | oui | +2 | +4.30e-06 | 194.543 (> 1 : renversé) | +6.61e-05 (≠ 0) | non | 1.15 |
| 4001 | 0.25 | remplacement | oui | oui | +0 | -7.42e-14 | 194.543 (> 1 : renversé) | +6.61e-05 (≠ 0) | non | 1.16 |
| 4001 | 0.45 | insertion | oui | oui | +2 | +4.30e-06 | 13189.499 (> 1 : renversé) | +1.19e-04 (≠ 0) | non | 2.36 |
| 4001 | 0.45 | remplacement | oui | oui | +0 | -1.63e-13 | 13189.499 (> 1 : renversé) | +1.19e-04 (≠ 0) | non | 2.37 |

Ligne factuelle : « événement légal » = état, classes des deux écarts dans la grammaire mod 6 (rangs 1 et 2 : premiers 2 et 3, hors grammaire mod 6, comptés légaux) ; Δ(Σ 1/ρ) rapporté à la somme des 5000 zéros en ligne ; charge calculée aux trois premiers des raccords de la fibre.

Meilleur ajustement sous comptage gardé : pour chaque rang, la paire de remplacement est cherchée sur une grille (hauteur entre les deux zéros remplacés, δ de 0 à 0,45) ; on retient la paire qui reproduit le mieux l'incrément exigé.

| rang k | meilleur δ | meilleure hauteur | écart / plancher au meilleur point | écart / plancher à δ = 0 (meilleure hauteur) | plus grand δ dont l'écart reste ≤ 1,05 × celui de δ = 0 |
|---|---|---|---|---|---|
| 1 | 0.0 | 21.022 | 4.118 | 4.118 | 0.05 |
| 101 | 0.0 | 238.663 | 1.273 | 1.273 | 0.05 |
| 1001 | 0.0 | 1421.134 | 1.047 | 1.047 | 0.075 |
| 4001 | 0.0 | 4508.211 | 1.005 | 1.005 | 0.2 |

Ligne factuelle : la paire de remplacement est à une seule hauteur (contrainte du quartet) ; les deux zéros remplacés avaient deux hauteurs distinctes, d'où un écart supérieur au plancher même à δ = 0.

## Lecture

1. **Le reste et sa marche.** Une fois le fond lisse retiré, l'incrément que les zéros doivent produire sur une marche est le poids du premier atteint moins la longueur de l'écart. C'est une donnée de la grammaire : l'écart y entre par sa longueur.
2. **Le passage spectral.** La somme des contributions de tous les membres reproduit cet incrément, au plancher de troncature près ; un préfixe court ne le reproduit pas. La contribution d'un membre seul est petite devant l'incrément exigé.
3. **Le test hors ligne.** Un passage horizontal multiplie la densité du passage en ligne de même hauteur par `(x^δ + x^{−δ})/2 > 1` ; l'excès mesuré suit la formule à la précision machine. Il ne produit donc jamais le même incrément qu'un passage en ligne de même hauteur.
4. **Toutes les rigidités ensemble** (temps 6). Le passage hors ligne satisfait le quartet, l'ordre, le rang et l'événement premier complet du raccord. Il viole le comptage s'il est inséré ; s'il remplace deux zéros, il déplace la somme globale, renverse le transport au raccord, porte une charge de fibre non nulle, n'est séparé par aucun préfixe analytique, et s'écarte de l'incrément résiduel exigé.
   Sous comptage gardé, la paire qui reproduit le mieux l'incrément exigé est en ligne (δ = 0) aux quatre rangs testés ; la résolution en δ va de 0,05 (rangs 1 et 101) à 0,2 (rang 4001) sur les premiers ≤ 2000.
5. **Ce que le test décide et ce qu'il ne décide pas.** Aux rangs bas, l'écart dépasse largement le plancher : un passage hors ligne y est incompatible avec la marche première mesurée. Aux rangs hauts et aux petits δ, l'écart reste au niveau du plancher sur la plage calculée (premiers ≤ 2000) : le test ne tranche pas. L'incrément exigé ne fixe que la somme sur tous les membres ; il n'exclut un passage hors ligne que là où la taille du reste est connue, et borner cette taille à toute hauteur est RH. Les rigidités violées par le passage hors ligne (orientation, charge neutre, séparation par un préfixe) sont celles dont l'exigence universelle équivaut à RH ; aucune n'est imposée par un théorème.

Aucune contradiction n'est dérivée. RH_FOUND=FALSE.

