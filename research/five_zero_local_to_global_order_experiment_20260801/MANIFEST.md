# Manifest

Dossier historique conservé :

```text
research/five_zero_local_to_global_order_experiment_20260801/
```

Le dossier décrit un seuil expérimental de constellation, pas une constante égale à cinq.

**Rectifications du checkpoint 36 — portée exacte de ce dossier.**

```text
SINGLE_COMPLEX_ZERO_ALONE_TESTED          = false
SINGLE_CONJUGATE_PAIR_TESTED              = true
CONJUGATE_ROWS_MATERIALIZED_IN_MATRIX     = false
MATRIX_IS_POSITIVE_HALF_ONLY              = true
INPUT_CSV_ACTUALLY_READ                   = true
COLLECTIVE_PROJECTION_IS_CONJUGATE_SYMMETRIC_REAL = true
```

Aucune donnée de ce dossier n'est une prémisse de preuve. La matrice publiée ici n'est **pas** un prototype de la table Lean `heightConstellation` : celle-ci porte ρ et conj ρ comme lignes distinctes, cette demi-table non.

| Fichier | Rôle |
|---|---|
| `README.md` | protocole, résultats, preuves croisées, limites et priorités |
| `run_five_zero_order_experiment.py` | code reproductible, tracé optionnel, sorties LF |
| `results/input_zeros.csv` | représentants positifs — **réellement relu en entrée** par le script s'il existe, sinon écrit depuis la table par défaut |
| `results/count_comparison.csv` | comptages de la constellation disponible |
| `results/predicted_events.csv` | événements prédits et vrais premiers |
| `results/grammar_transitions.csv` | écarts, familles et transitions du préfixe |
| `results/family_statistics.csv` | audit des familles jusqu’à un million |
| `results/individual_zero_comparison.csv` | comparaison de chaque **paire conjuguée isolée** (jamais un zéro complexe seul) |
| `results/cumulative_constellation_comparison.csv` | comparaison cumulative des tailles 1 à 5 |
| `results/zero_prime_refinement_matrix_positive_half.csv` | **demi-table** étiquetée : représentants positifs seuls, entrées complexes ; les lignes conjuguées ne sont pas matérialisées |
| `results/constellation_refinement_totals.csv` | projection collective `2·Re` — conjugate-symétrique, réelle, sans phase |
| `results/refinement_telescoping_checks.csv` | contrôle numérique du télescopage |
| `results/proof_crosswalk.csv` | correspondance observations / théorèmes Lean / limites |
| `results/summary.json` | synthèse machine |
