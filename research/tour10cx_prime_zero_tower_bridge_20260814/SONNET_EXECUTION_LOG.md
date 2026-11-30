# Tour 10CX — Journal d'exécution Sonnet

Mode de travail : Opus conçoit, Sonnet exécute, Opus interprète et décide.
Sonnet n'a choisi aucune stratégie et n'a rendu aucun verdict RH.

## Round 1 — inventaire côté premiers (Explore/Sonnet)

Mandat : trouver les définitions et théorèmes Lean exacts de psi/theta,
`primeDirichletWeight`, `grammarSectorPrimeDirichlet`, `towerCharacter`,
`twistedTowerCharacter`, `idealNorm`, `sigma`/`chi3`/`sectorChi3Coord`,
`primeGrammarChannelContinuation`, objets Mellin premiers.

Livré : signatures verbatim avec file:line pour ~90 déclarations.
Découvertes exploitées par Opus :
- `primeGrammarChannelContinuation_eq_fourGrammarSectors` (Round26CU:43) — recomposition
  des quatre secteurs sur Re s > 1 ;
- `thetaMellin_eq_primeDirichlet` (Round26CS:26) — **compile**, alors que CLAUDE.md
  déclarait encore `THETA_MELLIN_EQ_PRIME_DIRICHLET = false` ;
- `sector_residue_pinned` / `_one_parameter` / `_cross_eq_two_mul_free` (Round26DI).

## Round 2 — inventaire côté zéros (Explore/Sonnet)

Mandat : formule explicite, `-ζ'/ζ`, `N'`, Hadamard/xi, équations fonctionnelles,
lift d'argument / Gram, objets de gap/hauteur, Perron.

Livré : signatures verbatim + **statut de conditionnalité de chaque théorème**.
Découverte décisive :
- `smoothed_riemann_explicit_formula` (ZetaSmoothedExplicitFormulaP4_6:217) est
  **INCONDITIONNEL**, hypothèse unique `1 < x` ;
- points de Gram analytiques : `NOT_FOUND` ; `discreteArgumentLift` est de l'algèbre ℤ pure.

## Round 3 — inventaire témoin hors ligne / Beurling (Explore/Sonnet)

Mandat : documenter E4a, le programme causal, E1/E2, et toute mention Beurling/DMV.

Livré :
- le témoin E4a est **uniquement** `offLineWitness ρ₀ = fun s => s - ρ₀` : aucune équation
  fonctionnelle, aucune réflexion conjuguée ;
- **toute** mention de Beurling/DMV dans le dépôt est PROSE_ONLY : aucun système de nombres
  généralisés n'est formalisé ;
- frontière alphabétique : `Round26DP` (donc le module neuf est `DQ`).

## Round 4 — expérience de déformation radiale (Sonnet, ./venv/bin/python, mpmath 1.3.0)

Mandat conçu par Opus : γ fixé, δ ∈ {0, ±0.02, ±0.05, ±0.15, ±0.25, ±0.45},
γ ∈ {14.134725…, 21.022039…, 25.010857…}, relations R1..R7, tolérance 1e-9 relative,
50 chiffres de précision.

Livré : `radial_compat_experiment.py`, `RADIAL_COMPATIBILITY_EXPERIMENT.md`.
Résultat : R1–R6 HOLDS pour tout δ ; R7 (`‖q‖=1`) BREAKS pour tout δ ≠ 0, résidu
monotone en |δ| et indépendant de γ.

## Round 5 — implémentation Lean `Round26DQ` (Sonnet)

Mandat : 2 définitions + 13 théorèmes, énoncés fixés par Opus, interdiction de les affaiblir.

Livré : `RhGapCriterion/Round26DQSymmetricRadialWitness.lean`, ajouté à `RhGapCriterion.lean`.
Les 13 théorèmes compilent **verbatim**. Deux écarts purement tactiques signalés par Sonnet
(`ring_nf` fermait déjà le but ; `Complex.I_sq` nécessaire), aucun énoncé modifié.

```text
lake build : Build completed successfully (8901 jobs)
0 sorry, 0 admit, aucun axiome nouveau
exists_symmetric_witness_at_every_radius     : [propext, Classical.choice, Quot.sound]
no_symmetry_package_law_forces_critical_line : [propext, Classical.choice, Quot.sound]
```

Vérification indépendante par Opus : `grep` de `sorry|admit|axiom` sur le module → aucun ;
journal de build relu ; liste d'axiomes relue.

## Contrôle de discipline

```text
SONNET_USED_AS_EXECUTOR   = true
SONNET_EXECUTION_ROUNDS   = 5
SONNET_MADE_STRATEGY_CHOICE = false
SONNET_ISSUED_RH_VERDICT    = false
OPUS_VERIFIED_LEAN_INDEPENDENTLY = true
```
