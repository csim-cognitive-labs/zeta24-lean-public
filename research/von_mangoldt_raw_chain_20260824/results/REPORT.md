# E24 — chaîne brute von Mangoldt sans somme ni lissage

## Provenance

```text
PREREGISTRATION_COMMIT = 631d3ea60c1a7f8788bed0a70c59379ad0aeb70c
PROTOCOL = EXACT_VM_RAW_CHAIN_NO_SUM_NO_FLOAT
NEW_TERMINAL_LEAN = false
```

## Chaîne load-bearing auditée

```text
raw von Mangoldt atom
-> attach tower coordinate
-> attach prime block and grammar context
-> attach pivot incidence
-> exact reconstruction of the raw atom
```

Aucune somme, énergie totale, norme, moyenne, limite, série, approximation ou projection n'est utilisée dans cette chaîne.

## Résultats exacts

```text
RAW_ATOMS = 7200
ENRICHED_ROWS = 14400
REQUIRED_FIELD_FAILURES = 0
RECONSTRUCTION_FAILURES = 0
RAW_DUPLICATE_COUNT = 0
RAW_VM_LINK_PRESERVED = true
```

La tour, le contexte grammatical et les incidences du pivot peuvent donc être attachés sans perdre la branche, le premier, l'étage, le poids de von Mangoldt, la phase formelle, les exposants radiaux et la provenance du scénario.

## Contrôles destructifs hors chaîne

```text
UNORDERED_PAIR_BRANCH_COLLISIONS = 2700
GRAMMAR_ONLY_IDENTITY_COLLISIONS = 7100
PIVOT_ONLY_IDENTITY_COLLISIONS = 14200
```

Ces collisions rejettent uniquement les projections correspondantes comme objets load-bearing. Elles ne réfutent pas la tour brute, la grammaire enrichissante, le pivot enrichissant ni la liaison von Mangoldt brute.

## Portée scientifique

Les contrôles OFF sont symboliques et portent explicitement la provenance `SYNTHETIC_OFF_CONTROL`. Ils ne sont pas des vrais zéros et ne peuvent pas établir une contradiction zero-specific.

```text
EXPERIMENTAL_PIPELINE_CORRECTED = true
PRIOR_AGGREGATE_NEGATIVE_VERDICTS_APPLY_TO_RAW_CHAIN = false
PRIME_SPECIFIC_EXCLUSION_FOUND = false
PAPER_CONTRADICTION_COMPLETE = false
RH_PROVED = false
```

E24 établit que la méthodologie peut conserver intégralement les liaisons de von Mangoldt jusqu'à la tour, la grammaire et le pivot à condition de les ajouter comme contexte sans projeter l'atome brut. Le théorème premier d'exclusion B reste à découvrir sur cette représentation exacte.
