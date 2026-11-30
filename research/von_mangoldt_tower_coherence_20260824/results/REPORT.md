# E23 — Cohérence orientée von Mangoldt × tour harmonique

## Provenance

```text
PREREGISTRATION_COMMIT = c641d22c16ac7b347b5b6e1b73ef08ea2c2a5299
SCRIPT = research/von_mangoldt_tower_coherence_20260824/run_experiment.py
RAW_TENSOR_ROWS = 108000
EXPERIMENT_IS_PROOF_PREMISE = false
```

## Paramètres

```text
1000 vrais nombres premiers
1000 entiers consécutifs
1000 entiers strictement croissants pseudo-aléatoires
m = 1,2,4
d = 0,0.01,0.02,0.05,0.1,0.2
blocs impairs = 3,5,7
```

## Résultats

### Symétrie et positivité de paire

```text
positivity_failures = 0
max_symmetry_residual = 0
VERDICT = CORROBORATED_BOUNDED_GENERIC
```

Le contrôle entier et le contrôle croissant aléatoire satisfont la même propriété. Elle n'est pas spécifiquement première.

### Courbure locale signée du pivot

```text
primes: positive=7200 negative=7770 zero=2994
integers: positive=4 negative=14966 zero=2994
random_increasing: positive=6826 negative=8144 zero=2994
VERDICT = REFUTED_EXACT_METRIC
```

Le signe fixe universel est réfuté pour cette courbure exacte. Cela ne ferme pas une relation orientée de type plus riche.

### Alternance sur blocs impairs

```text
each population: positive=44820 negative=0 zero=8964
VERDICT = CORROBORATED_GENERIC_NOT_PRIME_SPECIFIC
```

La non-négativité alternée survit intégralement aux contrôles non premiers. Elle ne fournit pas le producteur C-VMT-5.

## Verdict causal

```text
PRIME_SPECIFIC_NONCOMPENSATION_FOUND = false
C_VMT_5_PROVED = false
PAPER_CONTRADICTION_A_B_C_COMPLETE = false
NEW_TERMINAL_LEAN = false
RIEMANN_HYPOTHESIS_PROVED = false
```

E23 ferme uniquement :

- le signe universel de la courbure locale testée ;
- la spécificité première de la positivité de paire testée ;
- la spécificité première de l'alternance impaire testée.

Le workstream reste ouvert sur une relation von Mangoldt complète conservant provenance de vrai zéro, branche, phase, poids premier, étage et composition orientée.
