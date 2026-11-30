# TOUR 10AB — protocole numérique pré-enregistré

Pré-enregistré AVANT toute exécution. Aucun aléatoire, aucune inférence statistique.

## EXPERIMENT_ID = 10AB-C5-UPPER-BOUND

HYPOTHESIS
`RhGap.primeGapExactMellinTerm_upper_bound` (nouveau théorème compilé au Tour 10AB)
est correctement implémenté sur des données premières réelles.

EXACT_FORMULA

```text
T(m)  = (p(m+1) - p(m))
        - 2*theta(p(m))*log(p(m+1)/p(m))
        + theta(p(m))^2 * (1/p(m) - 1/p(m+1))

E(m)  = (p(m) + p(m+1))/2 - theta(p(m))
g(m)  = p(m+1) - p(m)

LOWER(m) = g(m)*E(m)^2 / p(m+1)^2
UPPER(m) = ( g(m)*E(m)^2 + g(m)^3/12 ) / p(m)^2
```

theta = chebyshevθ = somme des log q sur les premiers q ≤ x.

Indexation identique au dépôt Lean : `p 0 = 2`, `p 1 = 3`, … (`p k` = (k+1)-ième premier).

REAL_WORLD_DATA_SOURCE
Nombres premiers réels engendrés par crible déterministe (sympy non requis ; crible
d'Ératosthène explicite). Aucune donnée synthétique.

FIXED_RANGE
m = 1 .. 19999 (indices Lean), soit les mêmes 20000 premiers que le contrôle 10AA-RC.
Dernier premier utilisé : `p 20000`.

PRECISION
mpmath, dps = 50.

## Contrôles

### C5 — majoration (nouveau)
EXPECTED_IF_TRUE  : `T(m) <= UPPER(m)` pour tout m du domaine ; violations = 0.
EXPECTED_IF_FALSE : au moins une violation au-delà de la tolérance.
SUCCESS_CRITERION : violations = 0.
FAILURE_CRITERION : violations >= 1.
TOLERANCE         : 1e-40 en marge relative (marge = UPPER - T).

### C6 — encadrement (nouveau)
EXPECTED_IF_TRUE  : `LOWER(m) <= T(m) <= UPPER(m)` pour tout m ; violations = 0.
SUCCESS_CRITERION : violations = 0.

### C7 — serrage de l'encadrement (mesure, non-falsifiante)
Quantité mesurée : `max_m UPPER(m)/LOWER(m)` et `max_m UPPER(m)/T(m)`.
Aucune valeur attendue pré-fixée ; mesure descriptive de la perte du passage
`1/p(m+1)^2 -> 1/p(m)^2`. NE CERTIFIE RIEN d'universel.

### C8 — majorant collectif (mesure, non-falsifiante)
Quantité mesurée :
`S_upper(M) = sum_{k=1}^{M-1} UPPER(k)` et `S_exact(M) = primeGapExactMellinEnergy 1 M`
pour M = 20000, ainsi que le rapport `S_upper/S_exact`.
Vérifie `S_exact <= S_upper` (théorème `primeGapExactMellinEnergy_le_midpoint_majorant`).
SUCCESS_CRITERION : `S_exact <= S_upper`.

REPRODUCTION_COMMAND

```bash
./venv/bin/python research/tour10ab_triple_front_synthesis_20260808/control_10ab.py
```

RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false

## Portée

Ce contrôle certifie UNIQUEMENT l'implémentation des théorèmes sur un domaine FINI.
Il ne prouve aucune propriété universelle et n'est pas une prémisse.
Il ne peut ni fermer ni réfuter un front.
