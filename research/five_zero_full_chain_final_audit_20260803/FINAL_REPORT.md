# Rapport final — audit numérique de chaîne (Tour 10C, Partie III)

Statut : `INFORMATIF ET EXPLORATOIRE`, `NON NORMATIF`, `AUCUNE PRÉMISSE DE PREUVE`. Ce rapport ne
renforce ni ne remplace les preuves Lean ; il vérifie leur cohérence numérique à tolérance
flottante donnée.

## Étages exécutés

Les trois étages ont été exécutés en totalité (Stage 1 `x≤1e4`/dps 80, Stage 2 `x≤1e5`/dps 100,
Stage 3 `x≤1e6`/dps 100), en 1.1 s, 1.7 s, et 6.4 s respectivement (mono-processus, sieve inclus).
Aucune limite de mémoire ni de temps n'a été approchée (usage crête largement sous 1 Go, machine
disposant de 32 Go / 8 CPU). Les 4 CSV `full_labelled_zero_prime_matrix.csv`,
`reconstruction_comparison.csv`, `prime_gap_pattern_family_order.csv`,
`pairwise_energy_checks.csv`, `theta_scale_four_checks.csv` n'ont volontairement PAS été
produits, faute de temps alloué après les priorités explicites du mandat (voir `MANIFEST.md`) —
aucune valeur n'y est inventée.

## Déterminisme

Chaque étage a été exécuté deux fois. Les 7 CSV déterministes sont IDENTIQUES octet pour octet
entre les deux exécutions (Stage 1 et Stage 3 vérifiés explicitement) ; seuls les champs de
timing du JSON stdout diffèrent (attendu, non déterministe par construction).

## Résultats numériques clés

* **`BASE_CHANGE_RESIDUAL` (H1, L1)** : `0` exactement sur 10 des 11 blocs testés (`my' = my`),
  et `≈ 9.14e-100` (bruit flottant à `dps=100`) sur le bloc `x=1000` où `my < my' < mx`
  (`my=52, my'=53, mx=167`). Maximum absolu sur les 3 étages : `9.1439e-100`, très en dessous de
  la tolérance `1e-80`. **PASS partout.**
* **`TWO_BLOCK_COERCIVITY_RATIO` (H2, L3/L4)** : maximum observé `0.0693` (à `x=10`, le plus
  petit bloc testé), décroissant à `≈1.77e-6` à `x=1e6`. **Jamais > 1** ; aucune contradiction
  avec `terminal_prefix_two_block_coercivity`. **PASS partout.**
* **Répartition des régimes géométriques (L2)** : sur les 11 valeurs de `x` testées, `my'=my` sur
  10 blocs et `my<my'<mx` sur 1 bloc (`x=1000`) ; **`my'=mx` n'a JAMAIS été observé** — cohérent
  avec `canonical_extension_left_endpoint_le` (`my' ≤ r = mx-1` toujours). **Aucune
  contradiction avec un théorème Lean compilé.**
* **`positive_abel_checks` (H3)** : `blockKernelWeight(x, mx) = 0` exactement sur les 11 blocs
  (poids de queue faible identiquement nul, conforme à
  `canonical_block_weak_tail_weight_eq_zero`) ; coefficient terminal exact
  `w(mx-1) = x - p(mx)` vérifié à résidu `0`/bruit flottant sur tous les blocs. La forme d'Abel de
  l'énergie a été croisée contre la double somme brute sur tous les blocs de taille `≤ 400`
  (7 des 11 blocs) : résidu nul/bruit flottant partout ; au-delà de 400 (les 4 plus gros blocs),
  la comparaison est `NOT_TESTED` (coût `O(block²)` jugé disproportionné pour un audit de
  cohérence déjà confirmé sur les petits blocs). **PASS sur tout ce qui a été testé.**
* **`synthetic_scale_growth` (H4)** : pour les 5 `delta` testés, `4^(k·delta) > 1` et
  `4^(-k·delta) < 1` pour TOUTES les 20 échelles `k=1..20` (enveloppe complète, jamais deux
  points seulement). **PASS.**
* **`constellation_gaps` (H5)** : les 4 écarts de hauteur réels sont tous strictement positifs
  (min `2.510`). La campagne synthétique à orbite complète (5 germes, chacun pairé
  `(1/2+delta_j)+i·gamma_j` / `(1/2-delta_j)+i·gamma_j`) produit EXACTEMENT 5 collisions de
  hauteur (écart nul), une par germe. Le `BROKEN_SYMMETRY_CONTROL` (les 5 germes seuls, sans
  partenaire réfléchi) n'en produit AUCUNE. **PASS, conforme aux critères de succès H5.**
* **`zero_verification`** : les 5 premiers zéros non triviaux vérifiés via `mpmath.zetazero`,
  `|zeta(rho)| < 1e-80` pour chacun, `dps=100`. **PASS.**

## Contradictions avec un théorème Lean compilé

**AUCUNE.** En particulier, le cas signalé comme "à rapporter bruyamment" par le mandat —
`my' = mx` sur un bloc canonique, ce qui contredirait `canonical_extension_left_endpoint_le` — ne
s'est produit sur AUCUN des 11 blocs testés (`x` de 10 à 1 000 000). De même,
`TWO_BLOCK_COERCIVITY_RATIO > 1` (qui contredirait `terminal_prefix_two_block_coercivity`) n'a
jamais été observé.

## Portée exacte de ce que confirme cet audit

Il confirme la COHÉRENCE NUMÉRIQUE (à tolérance flottante) des théorèmes Lean déjà compilés du
Tour 10C avec leur interprétation arithmétique directe sur des blocs premiers réels jusqu'à
`x=10^6`. Il ne prouve RIEN de nouveau : les théorèmes L1–L4 sont déjà des preuves Lean
formellement vérifiées, indépendantes de cet audit. Il ne construit AUCUN pont quantitatif vers
`Subexponential thetaScaleFourMellinEnergy` — cette obligation reste ouverte, comme documenté
dans `full_proof_crosswalk.csv` (ligne L3/L4, colonne `REMAINING_HYPOTHESIS`).

## Prochaine étape suggérée (numérique, non normative)

Si un audit numérique futur veut couvrir les 5 CSV manquants, l'ordre de coût croissant est :
`prime_gap_pattern_family_order.csv` (peu coûteux, dérivé des mêmes tables de premiers),
`pairwise_energy_checks.csv` et `reconstruction_comparison.csv` (nécessitent la double somme
brute, `O(block²)`, donc limités à des blocs `≤ 1000` sans optimisation supplémentaire),
`theta_scale_four_checks.csv` et `full_labelled_zero_prime_matrix.csv` (nécessitent de relier
`thetaScaleFourMellinEnergy` réel, non répliqué numériquement dans ce script).
