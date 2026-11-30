# Manifeste — audit final de chaîne (Tour 10C, Partie III)

| Fichier | Rôle | Statut |
|---|---|---|
| `PREREGISTRATION.md` | Préenregistrement (rédigé avant exécution) | complet |
| `run_full_chain_audit.py` | Script unique, mono-processus, déterministe | complet |
| `inputs/real_zeros_reference.txt` | 5 premiers zéros réels (`mpmath.zetazero`, dps=100) | complet |
| `inputs/synthetic_seeds.md` | Germes synthétiques adversariaux, documentation | complet |
| `results/zero_verification.csv` | Vérification `|zeta(rho)|~0`, Re/Im, ordre | produit (stages 1-3) |
| `results/constellation_gaps.csv` | Écarts réels, collisions synthétiques, contrôle cassé | produit (stages 1-3) |
| `results/base_change_checks.csv` | H1 : résidu de changement de base (L1) | produit (stages 1-3) |
| `results/two_block_coercivity_checks.csv` | H2 : ratio de coercivité à deux blocs (L3/L4) | produit (stages 1-3) |
| `results/positive_abel_checks.csv` | H3 : poids de queue nul, coefficient terminal exact | produit (stages 1-3) |
| `results/synthetic_scale_growth.csv` | H4 : enveloppe `4^(±k·delta)` | produit (stages 1-3) |
| `results/full_proof_crosswalk.csv` | Table de correspondance formel/numérique | produit (stages 1-3) |
| `results/summary.json` | Résumé numérique (max résidu, ratio max, comptages) | produit (stages 1-3) |
| `FINAL_REPORT.md` | Synthèse, contradictions (aucune), prochaines étapes | complet |

## CSV du mandat NON produits

`full_labelled_zero_prime_matrix.csv`, `reconstruction_comparison.csv`,
`prime_gap_pattern_family_order.csv`, `pairwise_energy_checks.csv`,
`theta_scale_four_checks.csv` — NON générés. Le budget d'exécution a été concentré, par ordre de
priorité explicite du mandat, sur `base_change_checks.csv` et `two_block_coercivity_checks.csv`
(les vérifications les plus importantes), plus `positive_abel_checks.csv`,
`synthetic_scale_growth.csv`, `constellation_gaps.csv` et `full_proof_crosswalk.csv`. Aucune
valeur n'est inventée pour les fichiers non produits ; leur absence est déclarée ici et dans
`FINAL_REPORT.md`, pas comblée par des données fabriquées.
