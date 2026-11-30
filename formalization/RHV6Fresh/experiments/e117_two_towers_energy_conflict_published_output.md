# E117 -- deux Tours harmoniques, energie, et localisation du residu (donnees Odlyzko, jamais rejouees pour E075-E092)

T1 (e, l_horizontal) = 14.134725142 ; T2 (l_vertical, REEL) = 21.022039639 ; q1=3, q2=5

## Amplitudes aux deux raccords
| Tour | β | T | amplitude(q1) | amplitude(q2) |
|---|---|---|---|---|
| e | 0.5 | 14.134725 | 0.1224621023 | 0.1580978943 |
| candidat hors ligne | 0.6 | 14.134725 | 0.1366452256 | 0.1856537440 |
| successeur vertical réel | 0.5 | 21.022040 | 0.0823688438 | 0.1063377201 |

- rapport candidat_hors_ligne/e à q1 = 1.1158164287 ; à q2 = 1.1742961213 (théorème `amplitude_ratio_sameHeight` : ce rapport vaut exactement q^(β_l−β_e)·‖ρ_e‖/‖ρ_l‖ ; prédit q1=1.1158164287, q2=1.1742961213 — vérifié à 1e-9 : True / True)
- rapport successeur_vertical/e à q1 = 0.6726068088 ; à q2 = 0.6726068088 (Δβ=0 ⟹ rapport = q^0 = 1 exactement à ‖ρ‖ égal ; ici ‖ρ_e‖≠‖ρ_l_vertical‖ car T1≠T2, donc le rapport réel est ‖ρ_e‖/‖ρ_l_vertical‖ = 0.6726068088 aux DEUX raccords identiquement — aucune dépendance à q, donc AUCUN mécanisme de contradiction possible, quel que soit q1,q2 : pas de résidu de type `energy_balance_two_primes_false` sur ce couple.)

## Vérification directe du mécanisme d'`energy_balance_two_primes_false` (Δβ=0,1>0)
Si l'on supposait (hypothétiquement, jamais établi) que le candidat hors ligne réalisait l'égalité d'amplitude avec e aux DEUX raccords, on aurait besoin de q1^Δ = q2^Δ avec Δ=0,1 : 1.1161231740 ≠ 1.1746189431 — contradiction immédiate, exactement le mécanisme du théorème compilé (x ↦ x^Δ strictement croissante sur x>0 pour Δ>0, `Real.rpow_lt_rpow`). Ce mécanisme ne dépend d'aucune géométrie de Tour : c'est un fait sur deux nombres réels positifs distincts élevés à la même puissance strictement positive.

## Localisation : rayons vs raccords
- sin(π·towerPos) de la Tour e en q1,q2 : 0.989647, 0.701588 (nul seulement si q1 ou q2 est un rayon exact — non nul ici : q1,q2 ne sont PAS des rayons de la Tour e).
- sin(π·towerPos) de la Tour candidate hors ligne en q1,q2 : 0.990636, 0.696537 (idem, non nul).
- Les deux Tours n'ont, à cette hauteur, JAMAIS de rayon en commun quel que soit k (`mirror_contacts_never_coincide`, théorème) : la dissymétrie géométrique (fig.1) est permanente, pas localisée à un rayon particulier — mais NUMÉRIQUEMENT petite ici (fig.3, les deux courbes de sinus se distinguent à peine à l'œil, car φ=atan(T/β) varie peu quand β passe de 0,5 à 0,6 à T aussi grand que T1≈14,13) : la non-coïncidence est garantie sans condition, mais sa taille numérique à un T donné n'est pas elle-même un résultat établi ici, seulement une observation sur ce cas particulier.

## Conclusion (vérifiée, sans extrapolation)
1. **Comment se repoussent les deux Tours ?** Jamais par une collision géométrique : leurs rayons (les zéros de sin(π·towerPosition), fig.3) ne coïncident à aucune hauteur, aucun k (`mirror_contacts_never_coincide`, `contactMinus_eq_iff_radial_eq` — déjà compilés). La 'répulsion' recherchée par l'auteur est une incompatibilité de GRANDEUR de leurs termes énergétiques (fig.2, colonne gauche) évaluée aux deux nombres premiers du raccord — jamais une incompatibilité de position.
2. **À quel endroit précis, quel rayon ?** À AUCUN rayon : les deux raccords q1=3, q2=5 ne sont, en général, des rayons d'AUCUNE des deux Tours (sin(π·towerPos) y est non nul pour les deux, ci-dessus). Le conflit d'énergie se joue à deux points de l'axe réel (q=3, q=5) qui sont des événements de la grammaire première (occurrence, minimum attendu), pas des contacts géométriques de Tour.
3. **Relation avec sinus, π et T ?** Oui, mais elle gouverne un objet DIFFÉRENT : sin(π·towerPosition(q)), avec towerPosition(q)=(T·log q − φ)/π, dit OÙ SONT LES RAYONS (fig.3) — c'est la géométrie des contacts. Le conflit d'énergie (fig.2) porte sur l'AMPLITUDE q^β/‖ρ‖, qui ne contient ni sinus ni π : c'est une fonction purement réelle, monotone en q, de β et de ‖ρ‖ seuls. Les deux relations (position des rayons via sin/π/T, et grandeur de l'énergie via q^β/‖ρ‖) sont mathématiquement INDÉPENDANTES dans la base compilée : aucun théorème ne relie où sont les rayons à la taille de l'énergie aux raccords premiers. C'est exactement la relation de grandeur, absente de la base et de Mathlib, déjà identifiée comme ce qui manque (CLAUDE.md §4, cascade des trois maîtres, commit 5bd051c6).

STATUS = ILLUSTRATION GRAPHIQUE ET NUMÉRIQUE -- aucun théorème nouveau, aucune contradiction, confirme et localise précisément le résidu déjà documenté ; ne le referme pas.
