# Manifest

Dossier :

```text
research/increment_separation_order_sensitivity_20260802/
```

Expérience exploratoire, non probante, sans prémisse de preuve. Priorité révisée en cours de route par Opus (voir `README.md` §0) : O9 (annulation dans la somme alternée de coefficients) devient la mesure principale ; O1–O4 (séparation des incréments, spécification initiale) passent en secondaire/diagnostique.

```text
EXPLORATOIRE                = true
NON_NORMATIF                = true
PREMISE_DE_PREUVE            = false
PROUVE_UNE_PARTIE_DE_RH      = false
DERIVATION_A_LA_MAIN_TESTEE  = "hand_form, O6, CONFIRMÉE au bruit d'arrondi (1.905e-39 << 1e-35)"
```

Aucune donnée de ce dossier n'est une prémisse de preuve. `results/input_zeros.csv` est une copie exacte de `research/five_zero_local_to_global_order_experiment_20260801/results/input_zeros.csv`, jamais une nouvelle source ; le dossier source **n'est jamais modifié**.

| Fichier | Rôle |
|---|---|
| `README.md` | question exacte, formules implémentées, règles de décision R1–R9 verbatim, résultats, ce que l'expérience ne démontre pas |
| `run_increment_separation_experiment.py` | code reproductible, `--plot` optionnel (matplotlib), sorties LF, déterministe (aucun aléa) |
| `results/input_zeros.csv` | copie autonome des 5 ordonnées positives, relues depuis le dossier source |
| `results/alternating_cancellation.csv` | **O9 (priorité 1 après O6)** — annulation alternée sur la grille principale (5 zéros × 6 départs × K=200) |
| `results/alternating_cancellation_scaling.csv` | **O9** — annulation alternée sur l'échelle K = {25,...,1600} × 3 départs fixes × 5 zéros |
| `results/alternating_cancellation_growth_exponent.csv` | **O9, RÉFUTÉ COMME CLASSIFICATEUR** — exposant de croissance à deux points par cellule (K_lo=25, K_hi=1600) ; invalide sur ces données (division par un minimum aberrant à `n=100000`), `classifier_status=REFUTED_AS_CLASSIFIER_FOR_THIS_DATA` sur chaque ligne, conservé pour mémoire, ne sert plus à classer R6/R7/R8 |
| `results/alternating_cancellation_envelope.csv` | **O9, CLASSIFICATEUR CORRIGÉ** — enveloppe max/médiane/min par K et par n, maximum par cellule et rapport deux-plus-petits/deux-plus-grands K, maximum/minimum global ; sert à classer R6/R7/R8 |
| `results/linear_form_check.csv` | **O6 (priorité 1)** — vérification numérique de la forme linéaire dérivée à la main contre `Row` direct ; verdict CONFIRMÉ au bruit d'arrondi |
| `results/weight_sequence_structure.csv` | **O7** — distribution de `w_k`, de `c_k`, longueur de bloc glissant, déséquilibre max, + support O9 (alternance de signe des `c_i` non nuls sur toute la plage) |
| `results/weight_runlengths.csv` | **O7** — distribution des longueurs de suites de `w=0` |
| `results/degeneracy_diagnostic.csv` | **O5** — diagnostic bord/intérieur par sommation par parties, vérifié contre le calcul direct |
| `results/increment_separation_pairs_summary.csv` | **O1 (secondaire)** — séparation `\|D(i,j)\|` stratifiée par égalité/différence de poids |
| `results/increment_separation_extremes.csv` | **O1 (secondaire)** — 50 paires de plus petite séparation par zéro |
| `results/separation_scaling.csv` | **O2 (secondaire)** — minimum de séparation et sonde d'échelle `×√p_n` |
| `results/near_collision_structure.csv` | **O3 (secondaire)** — structure de quasi-collision, nombres seuls, aucun mécanisme affirmé |
| `results/swap_signal_distribution.csv` | **O4 (secondaire)** — distribution du signal de swap compilé `\|(w_i-w_j)*D(i,j)\|` |
| `results/offline_sigma_control.csv` | **O8 (contrôle)** — sonde hors-ligne en `sigma`, PAS un énoncé sur les zéros de zêta |
| `results/summary.json` | synthèse machine, chiffres-clés par objectif dans l'ordre de priorité révisé, `decision_rules_matched`, `experiment_is_non_probative: true`, `proof_premise: false` |
