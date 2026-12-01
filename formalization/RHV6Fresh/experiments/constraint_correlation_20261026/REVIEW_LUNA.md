# Revue causale du commit d88b47c6

Périmètre : les trois lemmes géométriques ajoutés par Luna, leur insertion dans `DemonstrationChain`, leurs conclusions documentées, et les raccords des huit compositions de `ConstraintCorrelation`. Cette revue n'est pas une nouvelle vérification sémantique de chacun des 51 156 théorèmes du catalogue initial.

## Conclusions de l'audit

1. **Preuves géométriques correctes, portée conditionnelle.** La borne stricte du pivot `C⁺<S exp(π/T)` traite correctement le contact à position entière. Le certificat `S exp(π/T)≤P` implique bien `C⁺<P`. Aucun de ces résultats ne construit le certificat depuis la grammaire ou une première rupture.
2. **Intégration terminale surévaluée.** `hGeometricCell := hGeometricImplication` est un alias inutilisé. Il ne consomme aucune contrainte vers `False`. Retiré ; la disponibilité de l'implication est maintenant documentée sans prétendre à une composition terminale. L'erreur antérieure est reproduite à `DemonstrationChain.lean:857:39`, avec `sorryAx` dans le terme terminal issu du but ouvert.
3. **Seuil annoncé inexactement.** `pivot_phase_residual_threshold` conclut seulement `log(P/S)≤π/T`. Son nom est conservé pour compatibilité, sa documentation corrigée. Les nouveaux résultats calculent et utilisent réellement le résidu.
4. **Frontière Gemini/pivot manquante.** La preuve de la borne stricte ne démontrait pas l'identification des sélections. `pivot_gemini_boundary` prouve maintenant les deux cas : même indice hors des entiers ; pivot inférieur d'une unité aux entiers, résidu nul.
5. **La combinatoire conjointe n'est pas encore une preuve de contradiction.** La composition séjour/caractère/G4 est réelle mais borne leur différence. La composition séparation/reconstruction est une conjonction au même rang, sans implication entre ses composantes. La version spectrale conserve ses propres poids et leur variation. Ces faits sont tous conservés ; leur seule présence ne décharge ni le certificat ni la lecture obligatoire.

## Chaîne effectivement formalisée dans cette revue

Pour un même membre `z`, ancrage positif `S`, événement positif `P`, poser
`x=towerPosition z S`, `d=(ceil(x)-x)·π/T` et `C⁺=(pivotPair z S).lastRayContact`.

| Cause consommée | Conséquence démontrée |
|---|---|
| Formule du contact, logarithme, définition de la sélection | `log(C⁺/S)=d` |
| Égalité précédente et stricte monotonie du logarithme | `P≤C⁺ ↔ log(P/S)≤d` |
| Critère précédent et certificat `d<log(P/S)` | `¬P≤C⁺`, donc `C⁺<P` |
| Exclusion précédente et `expectedMinimumPrime_eq_laterOccurrence` | L'événement exclu est exactement l'occurrence suivante du passage authentique |
| Exclusion précédente, `occurrence_eq_canonicalAnchor` et `primeGapLogRatio_eq_log_one_add` | La magnitude et la classe au rang authentique alimentent le même critère |

Le certificat demeure explicitement une hypothèse dans ces implications. Le compiler n'établit pas son existence. Les sept nouveaux théorèmes sont contrôlés par leurs axiomes ; les raccords entre théorèmes sont contrôlés dans leurs corps compilés, pas seulement dans leurs types. Les exports complémentaires `review_edges.jsonl` et `review_metadata.jsonl` gardent l'identité des modules et ne fusionnent aucune déclaration homonyme. Le filtre de l'exporteur d'arêtes conserve les dépendances RHV6Fresh/RHV3Lean ; les lemmes Mathlib sont contrôlés par compilation, pas dans ce graphe filtré.

## Prochaines obligations, dans leur ordre causal

1. **Fixer la lecture terminale exacte.** Sur le passage sortant de la première rupture, choisir une fois `z=canonicalMember n`, `S=occurrence z`, `P=expectedMinimumPrime z=occurrence(canonicalMember(n+1))`. Le passage entrant `n−1→n` sert à l'historique ON ; le sortant `n→n+1` est gelé. Le miroir n'est pas déclaré successeur. Établir depuis les propriétés authentiques pourquoi ce `P` devrait être atteint dans la cellule de ce `S`. `pivotPair_reaches` appliqué à `P` ne répond pas à cette obligation.
2. **Produire le certificat à partir du système conjoint.** La cible exacte est `d<log(P/S)`, ou une marge suffisante indépendante. Employer le registre magnitude/classe avec son terme radial, les canaux pondérés avec le caractère, et la reconstruction lissée avec les interactions et la queue. Pour chaque estimation, expliciter la quantité réellement bornée et le transport de poids nécessaire. Le plancher à deux pas ne devient pas un plancher sur un pas sans preuve.
3. **Fermer simultanément les branches miroir.** Réutiliser la disjonction d'indices existante, au même ancrage. Dans chaque branche, déduire des contraintes les événements premiers effectivement franchis ; l'ordre des contacts seul ne suffit pas. Si une branche nécessite une consécutivité, la prouver avant d'utiliser le théorème du passage.
4. **Appliquer les deux branches démontrées.** Une fois le certificat et la lecture obtenus, `pivot_reading_excluded_of_residual_gap ... hCertificate hReading` produit `False`. Les faits qui ne contribuent pas encore à ces preuves restent des contraintes disponibles, et non des étapes terminales prétendument consommées.

Cette revue ne démontre ni la compatibilité globale d'une rupture avec toutes les contraintes, ni leur incompatibilité. Le diagnostic exact est l'absence actuelle des deux dérivations indiquées. Aucun test OFF synthétique n'est utilisé comme substitut à un zéro authentique.

## Reproduction

Depuis `formalization/RHV6Fresh` :

```sh
lake build RHV6Fresh
lake env lean --run experiments/constraint_correlation_20261026/DumpConstraints.lean RHV6Fresh RHV3Lean experiments/constraint_correlation_20261026/review_metadata experiments/constraint_correlation_20261026/review_modules.txt
lake env lean --run experiments/constraint_correlation_20261026/DumpEdges.lean experiments/constraint_correlation_20261026/review_modules.txt experiments/constraint_correlation_20261026/review_edges.jsonl
python3 experiments/constraint_correlation_20261026/review_check.py
```

La chaîne conserve son but `False` ouvert. Aucun théorème de clôture conditionnel n'est substitué à `riemannHypothesis_terminal`.

Validation finale : `lake build RHV6Fresh` termine avec EXIT=1 et une seule erreur Lean, `DemonstrationChain.lean:857:39`, but `False`. Les dix-huit théorèmes de `ConstraintCorrelation` compilent avec les seuls axiomes standard. `riemannHypothesis_terminal` affiche encore `sorryAx` du fait du but ouvert. Journal complet : `review_build.log.gz`. Les résultats d'audit initiaux sont conservés séparément des exports de cette revue.
## 2026-10-26 — raccord causal premier → contact

Le sens causal demandé a été formalisé dans `Direct/PairTowers.lean` :

* `expectedMinimum_le_lastRay_of_mirror_occurrence` consomme
  `expectedMinimum_le_mirror_occurrence` et une lecture authentique du même
  contact pour déduire `p_min(z) ≤ C` ;
* `mirror_occurrence_reading_contradicts_expected_deficit` compose ce raccord
  avec `C < p_min(z)` et produit `False`.

Ces théorèmes ne supposent ni la lecture ni le déficit. Ils isolent donc la
jonction exacte qui doit être alimentée par la succession `EV → EV+1` et par le
recul miroir dans la chaîne terminale. Le build ciblé du module passe ; le build
global conserve le but ouvert `authentic_engaged_cascade_forbids_insertion`.
