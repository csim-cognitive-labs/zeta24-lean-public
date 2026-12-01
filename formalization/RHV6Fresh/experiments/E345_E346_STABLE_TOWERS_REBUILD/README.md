# E345_E346_STABLE_TOWERS_REBUILD — reconstruction intégrale d'E345 et E346 (auteur, 2026-10-20)

Décision de l'auteur : E345 et E346 reclassées exploratoires non concluantes ; données et identités conservées ; conclusions négatives suspendues ; protocole corrigé = relations dans le système des Tours stables, puis transport démontré vers les contributions exactes.

| Fichier | Contenu |
|---|---|
| `MODEL_CONTRACT.md` | trois objets par zéro (mode H, Tour Q, contribution exacte S), conversions démontrées |
| `GRAPHICS_AUDIT.md` | erreurs de représentation d'E345/E346 et du graphique fourni (dilatation = coordonnée `x`) |
| `common.py` | arithmétique, trois objets, contrôles §7 |
| `stable_towers.py` (4 s) | figures 0–6 + CSV sources ; 11 PASS, 1 MESURE |
| `recompute_e345.py` (15 s) | E345 intégrale, étiquettes exact/mode/contacts/graphic, comparaison à l'archive (`e345_recomputed/`) |
| `recompute_e346.py` (83 s) | E346 A–G, Tours stables puis transport (`e346_recomputed/`) |
| `build_comparison.py` → `results_comparison.csv` | ancien, nouveau, différence, justification (41 lignes) |
| `CONCLUSIONS_REVISED.md` | conservées / corrigées / suspendues / invalidées, suite de la recherche |
| `LEAN_CONTRACT_AUDIT.md` | type de signal de chaque théorème ; nouveau module `Terminal/StableTowerSignals.lean` |
| `BUILD_REPORT.md` | résultat réel de `lake build RHV6Fresh` |
| `figures/` | fig0 (reproduction x contre u), fig1 modes, fig2 Tours normalisées, fig3 projection x, fig4 contributions exactes, fig5 reconstruction collective, fig6 contacts et écarts ; CSV sources |

Archives inchangées : `../E345_HarmonicCollaborationFiveZeros/`, `../E346_BilateralHarmonicRaccord/`.
Exécution : `python3 stable_towers.py && python3 recompute_e345.py && python3 recompute_e346.py && python3 build_comparison.py`.


## Assainissement (2026-10-20, étape 1 du plan fusionné)
Les contrôles à zéros fabriqués (remplacement §9 d'E345, paires miroirs §F d'E346) sont archivés dans `archives_controles_fabriques/` et ne font plus partie des résultats validés. Suite : `../E348_InequalityCandidates/`.
