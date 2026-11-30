# REUSE_MATRIX — décision par candidat existant

Date : 2026-08-19. Chaque décision a été prise en lisant le TYPE Lean, pas le nom.

| Candidat | SEMANTIC_OBJECT | EXACT_TYPE (résumé) | REUSE_STATUS | WHY |
|---|---|---|---|---|
| `ZeroPrimeCompleteGrammarBridge` / `CompleteGrammarBlock` | grammaire première complète §21 | `CompleteGrammarBlock (n k : ℕ)`, 13 champs | **KEEP** | couvre membre, écart, transition, pattern, forme, famille, entrée, sortie, successions, comptage. Réutilisé tel quel par `DecoupledZeroPrimeCapture.primeSide`. |
| `PrimeDeterminedZeroCompleteGrammar` / `ZeroConstellationGrammarBlock` | constellation §24 | 15 champs (membres, hauteurs, multiplicités, symétries, écarts, transitions, pattern, famille, entrée, sortie, ordres, comptage) | **KEEP** | conserve tout ce que le §24 exige. Réutilisé par `DecoupledZeroPrimeCapture.zeroSide`. |
| `ZeroPrimeGrammarCapture (n k)` | capture §42 | un seul `(n,k)` pour les deux côtés | **REPLACE** | viole le §38 (pas d'appariement de rang). Remplacé par `DecoupledZeroPrimeCapture` à 4 indices. Les théorèmes `capture_preserves_*` restent valides et sont réutilisés via `primeSide_eq_M`. |
| `encodeZeroGrammar` + `encodeZeroGrammar_congr_of_channel_eq` | reconstruction §39 | `ZeroSource → ℕ → ℕ → CompleteGrammarBlock` | **KEEP** | la factorisation par `sourceZeroChannel` est exactement ce que le §39 demande. |
| `canonicalCapture` | §42 | instance de l'ancien type | **RESOURCE_ONLY** | superseded par `canonicalDecoupledCapture`. Non supprimé. |
| `ZeroReconstructedMetaPattern` | méta-pattern §19 | objet de reconstruction | **RESOURCE_ONLY** | §19 n'est chargé par aucune étape §44–§64 ; ne pas l'insérer dans la colonne vertébrale. |
| `Round26B4ConstellationPrimePatternCrosswalk` (cellule) | sélection §42 | tableau rectangulaire de labels | **RESOURCE_ONLY** | ne sélectionne pas un bloc unique ; l'audit avertissait explicitement de ne pas surinterpréter. |
| `Round26BASemanticIntruderChain` / `SemanticStructuralRaccord` | §42 | labels indépendants de la ligne | **RESOURCE_ONLY** | même raison. |
| lossless spine `10AJ`/`10AL` | rigidité | — | **RESOURCE_ONLY** | row-blindness établie (mémoire 10AJ) ; aucune sélection de bloc. |
| `Round26B4OrbitInternalDefect` | trouble §34 | défaut d'ORBITE | **RESOURCE_ONLY** | ce n'est pas le défaut du COUPLE ; remplacé par `MirrorPairDefect`. |
| `Round26ANGrammarRigidityRestoration` / `GrammarRigid` | rigidité §22 | `GrammarRigid (completeGrammarBlockOf …)` | **KEEP** | champ 6 du nouveau TDD, instancié sur `P.block`. |
| `Round26ELPrimeHeightCrossPairFiber` | fibre de hauteur §25 | `PrimeHeightCrossPairFiber : ℝ → ℝ → ℂ × ℂ` | **KEEP** | deux positions radiales de la même hauteur : exactement le §25. |
| `Round26ELPrimeHeightCrossOperatorFiber` (opérateur) | transport §52 | `crossBlockRatio = p4/p2` figé | **GENERALIZE** | remplacé par `BlockCrossOperator B`. L'ancien redevient l'instance `terminalPrimeBlock` par `rfl`. |
| `Round26EXCanonicalTrueZeroCarrier` | branche §51 | 8 champs de DONNÉES, `toBlockHolonomy M N` générique | **KEEP** | son holonomie déjà générique en `M ≤ N` est LA ressource qui rend la généralisation du bloc possible sans réécrire la tour. |
| `Round26FHCentralPrimePivotCarrier`, `Round26FIPivotReflectionCovarianceAudit` | pivot §49 | carrier pivot, covariance | **RESOURCE_ONLY** | audités `GENERIC_CONTROL` en 10EF/10EL ; le pivot n'apporte pas d'orientation discriminante. |
| `Round26FLGenericPrimeCell` | cellule §48 | cellule générique | **RESOURCE_ONLY** | orientation-aveugle. |
| `Round26FRFiberedCanonicalPartnership` | porteur §44 | `T n k` générique, théorèmes en `2 4` | **GENERALIZE** | bonne intention, quatre défauts typés (A, C, D, E). Remplacé par `CanonicalLocalizedZeroPrimePartnership`, conservé comme contrôle. |
| `Round26ENGrammarTowerZeroFidelityObject` | TDD §58 | 33 champs universels ambiants | **REPLACE (sujet) / KEEP (rôles et compte)** | les 33 rôles sont corrects ; le SUJET était manquant. `FiberedPartnershipTDD P` conserve les 33 rôles et fixe le sujet. L'ancien module reste importé et compilé comme contrôle. |
| `Round26FSFiberedPartnershipTDDRepair` | §58 | `…OrientedCoherence ↔ RiemannHypothesis` | **KEEP comme contrôle négatif** | preuve compilée que la cible directe est terminale ; réutilisée comme borne supérieure de l'audit. |
| `Round26FN/FO/FP` (partie régulière, jet) | — | données analytiques | **RESOURCE_ONLY** | `LOW_LEVEL_RESOURCE` ; aucune étape sémantique ne les exige dans la nouvelle colonne vertébrale. |
| `Corr` / `IsConnectedAdjacentCorrelationContinuation` | — | continuation libre | **RESOURCE_ONLY** | `HISTORICAL_ROUTE` (sous-route H3/H5) ; `USES_FREE_CORR` interdit. |
| `Round26FGSixWayTerminalSocketMatrix` | — | six reformulations `↔ RH` | **RESOURCE_ONLY** | contrôle négatif historique. |
| `Round26EEGrammarFinitenessSubstitution` (`prod_one_sub_two_cross_of_return`) | retour §50 | `sigma A = sigma B → ∏ = 1` | **KEEP** | champ 9 du nouveau TDD, instancié sur les ancrages de `P` et l'entrée/sortie de SON `primeSide`. |
| `Round26DOSplitInertTowerStep` (`grammar_selects_tower_support`) | support §46 | support des étages | **KEEP** | champ 20, instancié sur `P.block.pStart` et `P.zero`. |
| `Round26EKPrimeHeightCrossFiber` | provenance §39 | décomposition du canal + alternative de pôle | **KEEP** | champs 24 et 25 ; c'est la SEULE surface analytique portant la zerohood. |

## Objets NEUFS créés (aucun équivalent adéquat)

| Objet neuf | Pourquoi aucun candidat ne convenait |
|---|---|
| `constellationHeightFiber` | le dépôt n'avait que des fenêtres de RANG ; aucune fibre de hauteur nommée, donc aucune appartenance prouvable pour un zéro arbitraire. |
| `LocalZeroContext` | aucun type ne portait un contexte local dont l'appartenance du couple soit un théorème. |
| `MirrorPairDefect` | aucun objet commun au couple ; deux chaînes de détection séparées. |
| `SelectedPrimeBlock` | les ancrages étaient des littéraux `2` et `4` dans les théorèmes. |
| `BlockCrossTransport` / `BlockCrossOperator` / `blockRadialCrossOperator` | l'opérateur existant figeait `crossBlockRatio`. |
| `GlobalZeroPrimePartnership` | le partenariat global n'existait que comme collection de théorèmes, jamais comme type sans indices. |
| `DecoupledZeroPrimeCapture` | l'ancienne capture couplait les rangs. |
| `CanonicalLocalizedZeroPrimePartnership` | le porteur de 10EM ne soudait ni le contexte local, ni le bloc, ni le défaut. |
| `FiberedPartnershipTDD` | l'ancien TDD n'avait pas de sujet. |
| `OffLineCellModel` | aucun modèle hors ligne n'existait pour mesurer la force des surfaces opératorielles. |

**Aucune mauvaise abstraction n'a été conservée au motif qu'elle compilait.**
Aucun module historique n'a été supprimé : les anciens restent compilés comme contrôles.
