# Préenregistrement — audit numérique final de chaîne (Tour 10C, Partie III)

Rédigé AVANT toute exécution du script. Statut de tout le dossier :

```text
INFORMATIF ET EXPLORATOIRE ;
NON NORMATIF ;
AUCUNE PRÉMISSE DE PREUVE ;
UTILISABLE POUR CLASSER LES TESTS.
```

## 1. Objets numériques exacts, tirés du code Lean (aucune redéfinition)

* `p(n)` = n-ième nombre premier, **0-indexé** (`p(0) = 2`), `Basic.lean:26`.
* `g(n) = p(n+1) - p(n)` (`Basic.lean:29`).
* `aT(n) = g(n) - ln(p(n))` (`Basic.lean:1026`).
* `phiOf(n) = grammarPotentialV2(p(n) mod 6)`, où `grammarPotentialV2(s) = 1` si `s = 5`,
  sinon `0` (`ScaleRigidity.lean:22`, `Round26B4InnovationEnergy.lean:78`).
* `innovationJ(n) = aT(n) - (phiOf(n+1) - phiOf(n))` (`Round26B4InnovationEnergy.lean:88`).
* `blockInnovationPrefix(my, k) = Σ_{i=my}^{k-1} innovationJ(i)`.
* `blockKernelWeight(X, k) = max(X - p(k+1), 0)`.
* `scaleBlockPairEnergy(X, my, mx) = Σ_{m=my}^{mx-1} Σ_{n=my}^{mx-1} innovationJ(m)·innovationJ(n)·blockKernelWeight(X, max(m,n))`.
* Bords canoniques `my(x), mx(x)` : caractérisés par
  `n < my(x) ⟺ p(n+1) ≤ x/4` et `n < mx(x) ⟺ p(n+1) ≤ x` (`canonical_scale_block_endpoints`).
  Numériquement, avec un tableau de premiers `P` 0-indexé, `my(x) = max(0, #{j≥1 : P[j] ≤ x/4})`,
  `mx(x) = max(0, #{j≥1 : P[j] ≤ x})`.

## 2. Entrées

* **Campagne R (réelle)** : les 5 premiers zéros non triviaux via `mpmath.zetazero(1..5)`.
* **Campagne S (synthétique, adversariale)** : mêmes 5 hauteurs `γ_j`, avec
  `δ = [1e-4, 1e-3, 1e-2, 5e-2, 2e-1]`, orbite complète `σ_j, conj σ_j, 1-σ_j, 1-conj σ_j`.
  `BROKEN_SYMMETRY_CONTROL` : les 5 germes `σ_j = 1/2+δ_j+iγ_j` SEULS, sans partenaires
  réfléchis.

## 3. Précision numérique et tolérance

* `mp.dps = 80` (Stage 1), `100` (Stage 2), `100` (Stage 3, si atteint).
* Tolérance d'identité exacte (`BASE_CHANGE_RESIDUAL`, expansion d'Abel) :
  `1e-(dps-20)` (ex. `1e-60` à `dps=80`) — marge conservatrice de 20 chiffres sous la précision
  de travail, jamais ajustée après observation.
* Tolérance pour les comparaisons d'inégalités (`TWO_BLOCK_COERCIVITY_RATIO ≤ 1`) : marge stricte
  nulle attendue (la borne est un théorème Lean compilé) ; tout dépassement, même de `1e-10`,
  est classé `FAIL` et signalé comme contradiction potentielle.

## 4. Plage de `x` et de blocs testés

* Stage 1 : `x ∈ {10, 30, 100, 300, 1000, 3000, 10000}` (`x ≤ 1e4`).
* Stage 2 : ajoute `x ∈ {30000, 100000}` (`x ≤ 1e5`).
* Stage 3 : ajoute `x ∈ {300000, 1000000}` (`x ≤ 1e6`), SEULEMENT si Stage 2 tient dans le temps
  et la mémoire disponibles (8 CPU, 32 Go, mono-processus).

## 5. Hypothèses testées

* H1 (`base_change_checks`) : `blockInnovationPrefix_base_change` — résidu nul à tolérance.
* H2 (`two_block_coercivity_checks`) : `terminal_prefix_two_block_coercivity` —
  `P(mx)² ≤ 2E + 2E'`, ratio `≤ 1`.
* H3 (`positive_abel_checks`) : coefficient terminal exact `= x - p(mx)`,
  `blockKernelWeight(x, mx) = 0` sur bloc canonique.
* H4 (`synthetic_scale_growth`) : `4^δ > 1` pour `δ>0`, enveloppe sur plusieurs échelles.
* H5 (`constellation_gaps`) : écarts de hauteur réels tous `>0` ; orbite synthétique complète
  produit ≥5 collisions de hauteur (écart nul) ; le contrôle `BROKEN_SYMMETRY` n'en produit aucune.
* H6 (L2 géométrique) : `my'(x') ≤ r` toujours, où `mx = r+1`, `x' = p(mx+1)`. Toute violation
  serait une CONTRADICTION avec un théorème Lean compilé et sera signalée comme telle.

## 6. Critères de succès / réfutation

* Succès H1–H3, H6 : résidu/violation sous tolérance sur 100 % des blocs testés.
* Succès H4 : `4^δ>1` sur 100% des germes testés, sur toute l'enveloppe d'échelles (jamais
  seulement aux deux extrémités).
* Succès H5 : comptage de collisions exact = 5 sur l'orbite complète synthétique, = 0 sur le
  contrôle cassé, tous les écarts réels `>0`.
* Réfutation de H2/H6 : tout contre-exemple numérique serait, par construction, en contradiction
  avec un théorème Lean COMPILÉ (`terminal_prefix_two_block_coercivity`,
  `canonical_extension_left_endpoint_le`) — dans ce cas le résultat sera classé
  `NUMERICAL_STATUS = FAIL` et signalé bruyamment comme possible bug d'implémentation Python
  (PAS comme réfutation du théorème Lean, sauf audit indépendant confirmant l'identité des
  définitions).

## 7. Sorties attendues

`results/zero_verification.csv`, `results/constellation_gaps.csv`,
`results/base_change_checks.csv`, `results/two_block_coercivity_checks.csv`,
`results/positive_abel_checks.csv`, `results/synthetic_scale_growth.csv`,
`results/full_proof_crosswalk.csv`, `results/summary.json`.

Les autres CSV listés dans le mandat (`full_labelled_zero_prime_matrix.csv`,
`reconstruction_comparison.csv`, `prime_gap_pattern_family_order.csv`,
`pairwise_energy_checks.csv`, `theta_scale_four_checks.csv`) sont produits SEULEMENT si le temps
et la mémoire du budget d'exécution le permettent après les priorités ci-dessus ; s'ils ne sont
pas produits, le `FINAL_REPORT.md` le déclare explicitement — aucune donnée n'y est inventée.

## 8. Classification épistémique

Tous les résultats numériques sont `INFORMATIF/EXPLORATOIRE`, jamais une prémisse de preuve.
Une identité numérique validée confirme (à la tolérance flottante près) qu'un théorème Lean déjà
compilé est cohérent avec son interprétation numérique ; elle ne remplace ni ne renforce la
preuve Lean elle-même.

## 9. Déterminisme

Le script est exécuté deux fois, sans aléatoire, sur un seul processus ; les CSV déterministes
doivent être identiques octet pour octet entre les deux exécutions. Résultat rapporté dans
`FINAL_REPORT.md`.
