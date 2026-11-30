# Tour 10EJ — rapport historique INVALIDÉ pour provenance Git

```text
DATE = 2026-08-19
STATUS = INVALIDATED_PROVENANCE / SCIENTIFIC_ARTIFACTS_PRESERVED
ORIGINAL_REPORTED_HEAD_INITIAL = b5afb542547c0e484b588717884549a6fe9d5433
ORIGINAL_REPORTED_HEAD_FINAL = b5afb542547c0e484b588717884549a6fe9d5433
ORIGINAL_PROVENANCE_VALID = false
ACTUAL_INTEGRATION_PARENT = 83503294096827a902b78e4b8e4e6a55e1b813ad
ACTUAL_INTEGRATION_COMMIT = 6366d6703e21a62ab2c4bd90c3cdc00d43a1b4dd
BRANCH = main
REDO_REQUIRED = true
```

Ce fichier remplace le rapport 10EJ qui indiquait à tort le commit 10EI `b5afb542...` comme
`HEAD_INITIAL` et `HEAD_FINAL`. Cette provenance est incompatible avec le graphe Git et avec les
fichiers réellement introduits par le tour.

Git certifie que le commit qui contient effectivement les artefacts 10EJ est :

```text
6366d6703e21a62ab2c4bd90c3cdc00d43a1b4dd
```

avec parent direct :

```text
83503294096827a902b78e4b8e4e6a55e1b813ad
```

Le commit `6366d670...` contient notamment :

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26FLGenericPrimeCell.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FMXiLocalReflectionAudit.lean
research/tour10ej_peer_review_closure_20260819/run_diagnostics.py
research/tour10ej_peer_review_closure_20260819/results.json
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

Les résultats scientifiques restent archivés comme EVIDENCE HISTORIQUE à réauditer :

```text
GENERIC_CELL_GENERALIZED = true
CONNECTED_CORRELATION_CONTINUATION = false
XI_LOCAL_TRUE_ZERO_PRODUCER = NONE
NEW_PRODUCER = NONE
OPEN_LOCK_COUNT = 1
REAL_CARRIER_TOTAL = 32/33
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
REPORTED_FULL_BUILD = green / 8950 jobs
REPORTED_SORRY = 0
REPORTED_ADMIT = 0
REPORTED_NEW_AXIOMS = NONE
```

Ils ne sont PAS promus comme résultat du redo. Le nouveau tour doit repartir du HEAD de `main`
réellement observé après synchronisation, enregistrer ce SHA comme `HEAD_INITIAL`, effectuer
l'audit et les tests, committer/pousser directement sur `main`, puis enregistrer le commit qui
contient réellement tous les résultats comme `HEAD_FINAL`.

Le verrou scientifique à réauditer reste :

```lean
∀ rho : {z : ℂ // IsNontrivialZetaZero z},
  (canonicalCarrier rho).toBlockHolonomy 2 4 =
    (canonicalCarrier (reflectConjZero rho)).toBlockHolonomy 2 4
```

Cette proposition est une reformulation terminale dans l'architecture actuelle et ne doit jamais
être ajoutée comme hypothèse. Le redo doit chercher un producteur strictement nonterminal qui se
compose vers elle, ou produire un no-go exact sans régression TDD.
