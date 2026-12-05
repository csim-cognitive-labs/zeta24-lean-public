# Pré-enregistrement E505 : le choix de `d` par nos preuves, sans le Lean externe (2026-12-04)

Écrit avant compilation. Suite d'E504, dépôt privé, `main` `ac42603b`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Ordre de l'auteur

« Démontre tout par notre approche, sans utiliser son Lean, uniquement sa méthode. »

## Mesure faite avant d'écrire, sans compilation

Le paquet externe compte 796 fichiers et 112 854 lignes de Lean. Les quatre maillons encore externes de notre
chaîne (E503) :

| Maillon | Théorèmes externes | Contenu |
|---|---|---|
| Choix de `d` (`exists_entireL_quadTwist_ne_zero`) | 137 | densité de zéros de Jutila pour les torsions quadratiques : Pólya–Vinogradov, série thêta d'un caractère, Poisson, Mellin, trois droites, moyenne quadratique de sommes de Jacobi |
| Existence des données (`exists_data`) | 3 809 | courbe CM, Heisenberg, Chowla–Selberg, premiers auxiliaires |
| Lemmes de structure sur les places | dans les 3 809 | |
| (⋆) (`star_inequality`) | 30 104 | théorèmes A, B, C : formes courtes, assez de formes, formes entières longues ; variétés de Shimura, relèvements thêta, Siegel–Weil, Hodge p-adique, représentations galoisiennes |

« Tout » veut dire ces quatre maillons, puis les définitions elles-mêmes (`primeError`, `entireL`, `Data`…),
aujourd'hui importées. (⋆) seul représente la quasi-totalité des 112 854 lignes. E505 ne le traite pas.
E505 traite le premier maillon : le choix de `d`, qui est de l'analyse sur Mathlib.

## Règle propre à E505

Les énoncés gardent les définitions externes (`gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`,
`gaussianMellin`, `quadTwist`, `entireL`). Les preuves sont écrites depuis la méthode mathématique (sources
citées par le paquet externe : Davenport ; Montgomery–Vaughan ch. 9, 10 ; Jutila 1975). Les agents qui écrivent
le Lean ne lisent pas les corps de preuve des fichiers externes `Lib/Analytic/*` ; ils reçoivent les énoncés.
J'ai lu, pour mesurer, le fichier externe `ZeroFreeTwist.lean` en entier ; je n'écris pas le Lean.
Un énoncé dont la preuve reprendrait un script externe est consigné comme tel, comme AX1 dans E504.

## Énoncés visés

Tous dans l'espace de noms `RHClosure`, nom `own_` + nom externe, énoncé identique à la constante externe de
même nom à la révision ci-dessus (hypothèses à valeur par défaut rendues explicites). Un module contient un ou
plusieurs énoncés ; chaque module a au plus deux essais de compilation ; un énoncé qui bloque au second essai
est retiré et consigné non compilé avec ses erreurs.

| Tranche | Modules | Énoncés (`own_…`) | Appuis permis |
|---|---|---|---|
| 1 | `StepBA` | `norm_gaussSum_of_isPrimitive`, `polya_vinogradov` | Mathlib |
| 1 | `StepBB` | `norm_gaussianMonomial_le`, `summable_and_norm_gaussianTheta_le`, `mellin_differentiableOn_and_bounded`, `gaussianMellin_eq`, `gaussianMellin_differentiableOn_and_bdd`, `exists_pos_le_norm_gaussianMellin`, `mellin_gaussianTheta` | Mathlib |
| 2 | `StepBC` | `two_mul_gaussianTheta`, `poisson_summation_gaussianMonomial`, `gaussianTheta_poisson_summation`, `norm_gaussianTheta_functional_equation`, `norm_gaussianTheta_char_le`, `mellin_gaussianTheta_char`, `thetaTailIntegral_zero_le_two_mul` | Mathlib, BA, BB |
| 3 | `StepBD` | `three_lines_bound_of_LFunction_eq_zero` | Mathlib, BB, BC |
| 3 | `StepBE` | `norm_sum_jacobiSym_le`, `sum_sq_gaussianTheta_jacobiSym_le`, `sum_thetaTailIntegral_le`, et les petits appuis `quadTwist_apply`, `quadTwist_ne_one`, `prod_euler_factor_ne_zero`, `exists_isPrimitive_changeLevel_eq`, `norm_mul_moebius_le_one` | Mathlib, BA, BB |
| 4 | `StepBF` | `zero_density_quadTwist`, `exists_entireL_quadTwist_ne_zero` | Mathlib, BA à BE, `own_entireL_ne_zero_of_one_le_re` (E500) |
| 5 | `StepBG` | `own_twist_class_by_own_density` (énoncé d'`own_twist_class`, StepAM) ; `no_off_carrier_by_own_criterion_window_remainder_and_twist : ∀ _ : RHV6Fresh.OffCarrier, False` | BF, StepAY |

Contrôles sur chaque énoncé : `#print axioms` ; `assert_avoids` contre la constante externe de même nom et contre
toutes les constantes externes des tranches antérieures (liste des 34 théorèmes nommés relevés par E503 pour
`exists_entireL_quadTwist_ne_zero`), plus `New.grh riemannHypothesis eventually_primeError_le_rpow`.
Audit final : `audit_external` sur `own_exists_entireL_quadTwist_ne_zero` (attendu : 0 théorème externe, seules
les définitions externes restent) et sur les deux énoncés de BG.

## Règles de lecture, écrites d'avance

* Réussite d'E505 : `own_exists_entireL_quadTwist_ne_zero` compilé avec 0 théorème externe dans sa fermeture.
  Réussite partielle : toute tranche compilée ; les tranches non atteintes sont dites non atteintes.
* E505 réussi retire un maillon externe sur quatre. Les trois autres restent externes, dont (⋆).
  Fermeture indépendante : non obtenue par E505, quel que soit le résultat.
* Le lemme local au premier partagé (E501) n'est pas touché par E505.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
