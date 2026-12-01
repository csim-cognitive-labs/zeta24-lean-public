# E182 — Couplage rétrécissement–fréquence–amplitude (ON), variations conjointes, fenêtres, interactions

Script : `e182_coupling_pitch_frequency_amplitude.py` ; durée 0.1 s ; Python 3.12.3, numpy 2.5.3. Zéros publiés d'Odlyzko (300, ON), premiers ≤ 10⁴.

## Démontré (compilé) et observé

- DÉMONTRÉ : W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) (`onLine_coupling_ratios`) ; T_n/T_{n+1} < A_{n+1}/A_n < 1 (`onLine_amplitude_ratio_between`) ;
  Σ_r Δθ_{n,r} = T_n log(p_fin/p_début) (`phaseIncrement_window_sum`), cellules = (T_n/π) log(p_fin/p_début) (`window_cells_eq`), rapport T_n/T_1 (`window_cells_ratio`). L'augmentation de fréquence, le rétrécissement et l'atténuation sont acquis dès que la hauteur augmente.
- OBSERVÉ seulement : la décroissance moyenne des écarts de hauteur ; aucune monotonie des variations des rapports (« accélération ») ; la variation réelle de L_r ; l'annulation des sommes oscillantes par fenêtre.

## Contrôles

- PASS — W_{n+1}/W_n = T_n/T_{n+1} et f_{n+1}/f_n = T_{n+1}/T_n (identités) : 299 passages
- PASS — A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) : 299 passages
- PASS — T_n/T_{n+1} < A_{n+1}/A_n < 1 (onLine_amplitude_ratio_between) : écart max A/W − W/W : 2.30e-04 (rang 1), min 6.62e-10
- PASS — rW · rF = 1 : les trois rapports sont trois lectures d'une seule quantité, T_{n+1}/T_n
- PASS — fenêtres de 12 : Σ_r Δθ_{n,r} = T_n log(p_fin/p_début) (somme explicite des L_r) : 102 blocs, n = 1
- PASS — fenêtres de 12 : cellules_n / cellules_1 = T_n/T_1 (window_cells_ratio) : indépendant de la fenêtre
- PASS — fenêtres de 24 : Σ_r Δθ_{n,r} = T_n log(p_fin/p_début) (somme explicite des L_r) : 51 blocs, n = 1
- PASS — fenêtres de 24 : cellules_n / cellules_1 = T_n/T_1 (window_cells_ratio) : indépendant de la fenêtre
- PASS — fenêtres de 36 : Σ_r Δθ_{n,r} = T_n log(p_fin/p_début) (somme explicite des L_r) : 34 blocs, n = 1
- PASS — fenêtres de 36 : cellules_n / cellules_1 = T_n/T_1 (window_cells_ratio) : indépendant de la fenêtre

## Mesures

- mesure : variation du rapport de fréquence rF_{n+1}/rF_n (« accélération ») ; aucun seuil posé : > 1 sur 149/298, < 1 sur 149/298 ; min 0.8000, max 1.0542 : aucune monotonie, l'accélération n'est pas observée comme loi
- mesure : écarts de hauteur ΔT_n = T_{n+1} − T_n ; aucun seuil posé : moyenne 1..99 : 2.246, 100..199 : 1.599, 200..299 : 1.455 (décroissance en moyenne) ; ΔT_{n+1} > ΔT_n sur 152/298 passages : pas de monotonie
- mesure : rapport cumulé des enveloppes A_300/A_1 et des intervalles W_300/W_1 : A_300/A_1 = 0.0261, W_300/W_1 = 0.0261, écart relatif 6.25e-04
- mesure : variation réelle de l'écart logarithmique L_r = log(p_{r+1}/p_r) entre événements successifs (p ≤ 10⁴) : L_{r+1} > L_r sur 589/1228 événements, < sur 639, = sur 0 ; L décroît en moyenne (g/p) : la raréfaction n'augmente pas L automatiquement
- mesure : variation de L_fenêtre entre fenêtres consécutives de 12 ; aucun seuil posé : L décroît sur 59/101 transitions de fenêtre, croît sur 42 ; cellules du zéro 1 par fenêtre : de 10.08 à 0.045 ; plancher log(1+3W/p_a) tenu sur 102/102
- mesure : variation de L_fenêtre entre fenêtres consécutives de 24 ; aucun seuil posé : L décroît sur 34/50 transitions de fenêtre, croît sur 16 ; cellules du zéro 1 par fenêtre : de 13.61 à 0.091 ; plancher log(1+3W/p_a) tenu sur 51/51
- mesure : variation de L_fenêtre entre fenêtres consécutives de 36 ; aucun seuil posé : L décroît sur 27/33 transitions de fenêtre, croît sur 6 ; cellules du zéro 1 par fenêtre : de 15.79 à 0.141 ; plancher log(1+3W/p_a) tenu sur 34/34
- mesure : annulation |Σ c_1 c_n| / Σ |c_1 c_n| par fenêtre contre cellules de battement |T_n − T_1| L/π ; aucun seuil posé : 2618 (fenêtre, rang) ; annulation médiane 0.968, max 1.000 ; battement médian 0.33 demi-tours ; corrélation (log battement, annulation) -0.625 : aucune loi lue ; la borne triviale B = Σ|c_1||c_n| ≤ W·A_1·A_n n'est jamais dépassée (identité)
- mesure : annulation selon le battement (< 0,5 demi-tour contre > 4 demi-tours) ; aucun seuil posé : battement < 0,5 : médiane |S|/B = 1.000 (1688 cas) ; > 4 : 0.131 (123 cas) : l'annulation suit le nombre de demi-tours de battement en moyenne ; une fenêtre de douze événements est souvent trop courte (battement < 1/2 demi-tour) pour observer une compensation : ces observations montrent une compensation très faible sur ces fenêtres, elles ne prouvent PAS qu'aucune amélioration de la borne n'y soit possible (correction de l'auteur, relecture 2026-10-08)
- échantillonné : max sur (fenêtre, rang) de |Σ_fenêtre cos((T_n − T_1) log p − Δφ)| / W : 1.000 (1 = aucune annulation observée sur cette fenêtre) ; valeur de grille, pas un supremum ; c'est la quantité dont une borne uniforme < 1 manque sur des plages de fenêtres adaptées aux battements (longueur logarithmique ≥ π/|T_n − T_1|) ; aucune impossibilité d'amélioration n'est établie

## Rapports entre passages successifs (extrait, n = 1..12)

| n | T_n → T_{n+1} | W_{n+1}/W_n | f_{n+1}/f_n | A_{n+1}/A_n | A/W − W/W | rF_{n+1}/rF_n |
|---|---|---|---|---|---|---|
| 1 | 14.135 → 21.022 | 0.67238 | 1.48726 | 0.67261 | 2.3e-04 | 0.8000 |
| 2 | 21.022 → 25.011 | 0.84052 | 1.18974 | 0.84059 | 7.0e-05 | 1.0225 |
| 3 | 25.011 → 30.425 | 0.82205 | 1.21647 | 0.82211 | 5.3e-05 | 0.8899 |
| 4 | 30.425 → 32.935 | 0.92378 | 1.08250 | 0.92380 | 1.8e-05 | 1.0542 |
| 5 | 32.935 → 37.586 | 0.87625 | 1.14122 | 0.87628 | 2.3e-05 | 0.9539 |
| 6 | 37.586 → 40.919 | 0.91856 | 1.08866 | 0.91857 | 1.3e-05 | 0.9726 |
| 7 | 40.919 → 43.327 | 0.94441 | 1.05886 | 0.94442 | 7.6e-06 | 1.0464 |
| 8 | 43.327 → 48.005 | 0.90255 | 1.10797 | 0.90256 | 1.1e-05 | 0.9358 |
| 9 | 48.005 → 49.774 | 0.96447 | 1.03684 | 0.96447 | 3.7e-06 | 1.0264 |
| 10 | 49.774 → 52.970 | 0.93966 | 1.06422 | 0.93966 | 5.5e-06 | 1.0013 |
| 11 | 52.970 → 56.446 | 0.93842 | 1.06562 | 0.93843 | 5.0e-06 | 0.9866 |
| 12 | 56.446 → 59.347 | 0.95112 | 1.05139 | 0.95113 | 3.6e-06 | 0.9749 |

## Fenêtres : cellules parcourues par le zéro 1 et battement (extrait, W = 12, premiers blocs)

| a | p_a | p_b | L | cellules_1 = T_1 L/π | cellules_15 | annulation médiane sur n = 2..15 | battement médian |
|---|---|---|---|---|---|---|---|
| 2 | 5 | 47 | 2.2407 | 10.081 | 46.441 | 0.192 | 22.49 |
| 14 | 47 | 103 | 0.7846 | 3.530 | 16.261 | 0.128 | 7.87 |
| 26 | 103 | 167 | 0.4833 | 2.174 | 10.016 | 0.249 | 4.85 |
| 38 | 167 | 233 | 0.3330 | 1.498 | 6.903 | 0.274 | 3.34 |
| 50 | 233 | 307 | 0.2758 | 1.241 | 5.716 | 0.301 | 2.77 |
| 62 | 307 | 379 | 0.2107 | 0.948 | 4.367 | 0.166 | 2.11 |
| 74 | 379 | 449 | 0.1695 | 0.763 | 3.513 | 0.334 | 1.70 |
| 86 | 449 | 523 | 0.1526 | 0.686 | 3.162 | 0.429 | 1.53 |

## Raccord démontré et obligation manquante

Démontré : les trois rapports sont trois lectures d'une seule quantité, T_{n+1}/T_n ; dans une fenêtre, la sollicitation exacte et le nombre de cellules
parcourues sont proportionnels à T_n ; l'enveloppe s'atténue moins vite que les cellules ne rétrécissent. Aucune de ces identités ne borne une interaction.
Obligation exacte manquante : une borne UNIFORME, par fenêtre première, sur |Σ_{p ∈ fenêtre} cos((T_n − T_1) log p − (φ_n − φ_1))| strictement meilleure
que le compte W des événements (mesurée ici jusqu'à 1.000 × W sur une grille), dérivée des propriétés acquises des premiers (g = 6M + a, alternance, planchers)
et des hauteurs ; elle seule ferait passer du couplage à une borne de 2(I_1 − I_n) puis à la captivité (E_n ≤ E_1 ⟺ 2(I_1 − I_n) ≤ D_1 − D_n). Elle n'est pas dérivée ;
aucune accélération n'est démontrée ni nécessaire aux identités ci-dessus. Configuration entièrement ON : observations, aucune dérivation de la captivité.

Portée de l'obligation : sur une fenêtre où l'argument de différence avance de moins d'un demi-tour (|T_n − T_1| L/π < 1/2 ; 1688 cas sur 2618 ici,
annulation médiane 1,000), AUCUNE borne par fenêtre meilleure que le compte n'est possible : la somme ne s'annule qu'à travers plusieurs fenêtres,
sur un horizon logarithmique d'au moins π/|T_n − T_1|. L'obligation porte donc sur des plages de fenêtres, pas sur chaque fenêtre.
