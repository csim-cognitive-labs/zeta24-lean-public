# E332 — Mêmes écarts premiers, sommes successives S_3 … S_5000, canal J exact

Date : 2026-10-17. Demande de l'auteur : garder les mêmes intervalles premiers et suivre les sommes successives
S_3, S_10, S_100, S_1000, S_5000 jusqu'à la correction arithmétique exacte, dans un seul canal, puis examiner la limite spectrale.

Exécution (≈ 3,5 min) : `python3 e332_successive_sums.py`.
Sorties : `E332_journal.txt`, `E332_resultats.json`, `E332_ecarts.csv` (167 écarts), `E332_sommes_successives.png/.svg`, `E332_limite_spectrale_23.png`.

## Repère et objets

- Canal J : `J0(x) = F(x) + Σ_ρ b_ρ(x)`, avec :
  - `F = li − log 2 + ∫_x^∞ dt/(t(t²−1) log t)` ;
  - `b_ρ = −2 Re Ei(ρ log x)` ;
  - `J0` pris au demi-saut.
- Chaque `b_ρ` est continue sur `x > 1`. Aucun seuil `2^m`.
- Tous les zéros contribuent au même écart. Aucun écart n'est attribué à un zéro.
- Sur chaque écart `[p_n, p_{n+1}]`, deux quantités distinctes :
  - la longueur `g_n` ;
  - la correction exacte `D_n = Δ(J0 − F)`, où `ΔJ0 = 1 + Σ` des `1/k` des puissances `p^k` internes.
- La formule reconstruit `D_n`. Les écarts `g_n` se retrouvent ensuite par la localisation des événements.

## Résultats (x ≤ 1000, 167 écarts)

| N | reste par écart, RMS | max | signes concordants | corrélation ΔS_N / D_n |
|---|---|---|---|---|
| 3 | 0,488 | 1,82 | 0,587 | 0,362 |
| 10 | 0,446 | 1,46 | 0,713 | 0,523 |
| 100 | 0,248 | 0,917 | 0,892 | 0,882 |
| 1000 | 0,065 | 0,332 | 0,982 | 0,992 |
| 5000 | 0,015 | 0,059 | 0,988 | 0,9996 |

- La RMS de la correction elle-même vaut 0,523.
- Pente log-log du reste en N (de 100 à 5000) :
  - −0,65 sur les écarts de `[2, 30]` ;
  - −0,80 sur `[30, 200]` ;
  - −0,71 sur `[200, 1000]`.
- Le reste d'un écart décroît d'autant plus tard que l'écart est haut. La résolution en x vaut `x·π/T_N`.

## Limite spectrale

Une somme finie de contributions continues ne porte pas les sauts. On mesure seulement là où la fenêtre de mesure (6 résolutions) ne contient pas d'autre saut.

- **Valeur au premier.** `F + S_N` tend vers le demi-saut de `J0`. On mesure `|·| ≤ 3·10⁻³` à N = 5000 pour p = 11, 97 et 997.
- **Dépassement.** Il tend vers la constante de Gibbs, 0,0895 du saut. On mesure 0,0898 (p = 11), 0,0864 (p = 97) et 0,0888 (p = 997) à N = 5000. Le dépassement ne décroît pas avec N : seule sa largeur décroît.
- **Largeur 10–90 %.** Elle vaut `0,87 à 0,89 × p·π/T_N`.

## Localisation des événements

On cherche les pics de la densité exacte `S_N'`, sans lissage. Un saut unité donne un pic de hauteur `≈ T_N/(πx)`. On retient les pics dont la hauteur réduite est au moins 0,6, sur la plage où `xπ/T_N < 1`.

| N | plage | premiers retrouvés | pics hors premier | écarts g_n retrouvés à l'entier près |
|---|---|---|---|---|
| 100 | [2, 75] | 20 / 21 | 0 | 19 / 20 |
| 1000 | [2, 452] | 86 / 87 | 0 | 85 / 86 |
| 5000 | [2, 1000] | 167 / 168 | 0 | 166 / 167 |

Le seul premier manqué est 2, au bord de la grille.

## Lecture

- Les contributions de tous les zéros s'additionnent sur chaque écart. La somme se rapproche de la correction exacte écart par écart.
- La limite porte les sauts au demi-saut, avec le dépassement de Gibbs.
- Les événements premiers, donc les écarts, se lisent à la résolution `xπ/T_N`.
- Ce sont des identités de la formule explicite, vérifiées numériquement. Rien n'y fixe la position radiale d'un zéro.

## Corrections des expériences antérieures

- Les contacts individuels dans le canal π, calculés zéro par zéro avec les seuils `x^{1/n} ≥ 2`, sont des artefacts. Cela vaut pour la figure de référence `E238.png.png` comme pour mon calcul du 2026-10-17. Les seuils sont exacts pour la somme (vérifié : 0,0009 à N = 5000), pas pour une courbe isolée.
- La version continue `−2 Re R(x^ρ)` (tous les n) ne se referme pas quand on la somme zéro par zéro dans mon calcul. C'est une mesure, non une démonstration.
- Le canal π s'obtient donc par Möbius sur la somme, jamais zéro par zéro.
