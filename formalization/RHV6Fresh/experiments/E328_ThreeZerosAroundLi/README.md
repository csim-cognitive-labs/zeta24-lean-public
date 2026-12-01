# E328 — Trois zéros ON dans le champ de comptage autour de li(x)

Date : 2026-10-17. Références vérifiées : E163b corrigée, E204, E205, E322 et E327.

## Statut de publication et exécution

Le script `e328_three_zeros_around_li.py` est publié dans ce dossier et régénère les graphiques PNG/SVG, le CSV et le JSON par une seule exécution :

```bash
python formalization/RHV6Fresh/experiments/E328_ThreeZerosAroundLi/e328_three_zeros_around_li.py
```

Dépendances : Python 3, numpy, scipy, matplotlib. Les graphiques binaires et SVG ont été produits et inspectés dans l'environnement de travail initial ; ils ne sont **pas encore joints au dépôt** au moment de cette publication. Le script les régénère sans dépendre d'un accès réseau. Ne pas présenter les images comme déjà commitées.

Mise à jour 2026-10-17 (E329) : les deux PNG et les deux SVG sont régénérés et joints au dépôt, avec le journal `E328_journal_execution.txt`. Les valeurs sont vérifiées indépendamment (mpmath) dans `../E329_PrimeGapWindowsThreeZeros/e328_verification.json` : b_j à 10⁻¹¹, complément J → 6·10⁻⁴ avec 5000 zéros. La clé `prime_count_300` du JSON n'est pas produite par le script.

## Définitions, canaux et exactitude

Pour les trois premiers zéros ON publiés, `rho_j=1/2+iT_j`, hauteurs `T=(14.134725141734693,21.022039638771555,25.01085758014569)`.

Le signal complexe ON normalisé `q_j(x)=exp(i T_j log x)/rho_j` possède le rayon constant `1/|rho_j|` en variable `u=log x`, et la fréquence propre constante `T_j`. Sur l'axe linéaire des premiers, la fréquence locale est `T_j/(2 pi x)`, décroissante en `x`. Cela ne signifie pas que `T_j` change.

Le canal de comptage pondéré des puissances premières est :

```text
F(x) = li(x) - log(2) + sum_{k>=1} E1(2 k log x)
b_j(x) = -2 Re Ei(rho_j log x)
J_3(x) = F(x) + b_1(x) + b_2(x) + b_3(x).
```

Le canal de comptage des premiers est obtenu **par inversion de Möbius**, non en ajoutant directement `b_j` à `li` :

```text
M(x) = floor(log(x)/log(2))
B_M(x) = sum_{m=1}^{M(x)} mu(m)/m * F(x^(1/m))
a_j(x) = sum_{m=1}^{M(x)} mu(m)/m * b_j(x^(1/m))
Pi_3(x) = B_M(x) + a_1(x) + a_2(x) + a_3(x).
```

Les comptages arithmétiques `J_0` et `pi_0` proviennent d'un crible indépendant ; aux sauts on emploie la convention de demi-saut. `Ei` est la contribution analytique exacte du zéro au canal choisi (sous la convention de branche), et non une sinusoïde approximative. L'enveloppe `2 sqrt(x)/(|rho_j| log x)` est seulement le premier terme asymptotique ; elle n'est pas une borne globale, ni l'amplitude constante du canal de comptage.

## Paramètres initiaux : x0 = 10.25

| Zéro | T | Rayon ON constant | Fréquence locale en cycles/x |
|---|---:|---:|---:|
| Z1 | 14.134725 | 0.070704 | 0.219474 |
| Z2 | 21.022040 | 0.047556 | 0.326416 |
| Z3 | 25.010858 | 0.039975 | 0.388351 |

Dans le canal `J`, contributions initiales calculées :
`b_1=-0.193747`, `b_2=+0.127294`, `b_3=-0.109522`, somme `-0.175974` (valeurs arrondies).

La dérivée exacte est `b'_j(x)=-2 Re[x^(rho_j-1)/log x]` ; pente de somme initiale `-0.0619953`.

La résultante du **premier terme asymptotique** est `2 sqrt(x)/log(x) * |sum_j exp(i T_j log x)/rho_j|`, initialement `0.179742`. Ce n'est ni l'amplitude exacte de `sum Ei` ni une fréquence unique : les trois fréquences sont distinctes.

Dans le canal `pi` à `x0` : `sum a_j=-0.433392`, correction arithmétique attendue `pi_0-B_M=-0.510339`, complément `-0.076947` (arrondis). Sur la grille linéaire `x in [10.25,300]`, erreur RMS `pi_0-Pi_3` environ `0.4572` unité de comptage. Les valeurs précises et la convention d'échantillonnage sont régénérées dans `E328_resultats.json`.

## Graphiques produits par le script

1. `E328_comparaison_li_trois_zeros.png/.svg` : fond li, fond corrigé, additions successives des trois zéros dans le canal pi, comptage arithmétique, contributions individuelles et somme dans pi et J, signaux ON normalisés.
2. `E328_frequences_amplitudes.png/.svg` : contributions exactes Ei, enveloppes asymptotiques clairement distinguées, résultante de premier ordre, correction collective arithmétique, fréquences locales décroissantes.

## Portée et garde-fous

E328 **ne prouve pas RH** et ne démontre aucune loi de compensation des zéros omis. Une identité de reconstruction globale ne borne pas chaque terme. Le complément comprend les autres zéros et les effets de troncature. Le signal normalisé ON a un rayon constant, mais la contribution de comptage autour de li a une enveloppe variable. Une somme de fréquences distinctes n'a pas de fréquence propre unique. Le terme « exact » qualifie la formule analytique des trois contributions retenues, non la reconstruction totale par trois zéros.

Le Lean global au HEAD `ebda3301` était signalé FAIL sur `arrival_low_contradiction : False` (ligne 479, zéro hypothèse consommée). Le script E328 ne modifie pas le Lean. Les résultats E327 au poids `1/p` ne ferment pas la borne critique au poids 1.

## Suite expérimentale

Étendre aux 50 puis 300 premiers écarts, par fenêtres définies **uniquement par les premiers**, avec colonnes `p_n,p_(n+1),g_n`, variation de chaque `b_j` et `a_j`, variation de la somme, variation de `J_0-F` et `pi_0-B_M`, complément et contacts de chaque canal. Mesurer la covariance et les compensations sans identifier contact individuel et événement premier. Garder les données arithmétiques séparées des zéros de contrôle. Toute proposition candidate pour Lean doit être formulée comme inégalité arithmétique indépendante, puis testée contre les contrôles avant de devenir hypothèse.
