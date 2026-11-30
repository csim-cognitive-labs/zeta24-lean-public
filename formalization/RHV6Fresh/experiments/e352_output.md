# E352 — stabilité de la grammaire autour de 5000 écarts

Les métriques comparent la suite authentique à huit permutations aléatoires de la même suite d'écarts.
La permutation conserve la distribution et détruit l'ordre. Ce test ne démontre aucune borne uniforme.

| écarts | énergie basse fréquence vraie | contrôle permuté | pic/médiane vrai | contrôle permuté |
|---:|---:|---:|---:|---:|
| 256 | 0.0626473 | 0.0565502 | 2.33622 | 2.84526 |
| 512 | 0.0568051 | 0.0459764 | 2.98275 | 3.20354 |
| 1024 | 0.0530767 | 0.0470768 | 3.22069 | 3.09903 |
| 2048 | 0.0488936 | 0.0514131 | 4.19735 | 3.3687 |
| 4096 | 0.0477942 | 0.0492105 | 5.36414 | 3.53229 |
| 5000 | 0.0461327 | 0.0461479 | 5.66015 | 3.4876 |

Transitions mod 6 observées : 4998; entropie : 1.97315 bits.
Comptages : `{'5->1': 1490, '1->5': 1489, '5->5': 1025, '1->1': 994}`.

## Interprétation

Le résultat est classé MESURE. Une différence persistante entre la suite authentique et les permutations indiquerait une dépendance à l'ordre grammatical. Elle ne fournirait pas encore la compensation inter-fenêtres ni une borne du reste. Une absence de différence réfuterait cette lecture Fourier simple.
