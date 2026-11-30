# SONNET — COMPILE ONLY / SEMANTIC WELD + PROOF SPINE

```text
EXPECTED_HEAD_INITIAL = PROVIDED_BY_CALLER
MODE = COMPILE_ONLY
NO_NEW_SCIENCE = true
NO_NEW_HYPOTHESIS = true
NO_NEW_PRODUCER_SEARCH = true
NO_SEMANTIC_EDIT = true
```

## Mission unique

Compiler et certifier, dans cet ordre :

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticProofSpine.lean
```

Les deux fichiers ont été écrits avant ce tour. Tu ne dois pas en modifier le sens.

## Préflight

Le message d'exécution fournit `EXPECTED_HEAD_INITIAL`.

```bash
git switch main
git fetch --prune origin
git status --porcelain
git pull --ff-only origin main
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Exiger :

```text
HEAD = origin/main = remote main = EXPECTED_HEAD_INITIAL
WORKTREE = clean
```

Sinon STOP sans reset/rebase destructif.

## Autorité de sens

Lire avant compilation :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_SEMANTIQUE_ADDENDUM_20260820.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
CLAUDE.md
formalization/rh_gap_criterion/RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticProofSpine.lean
```

Le snapshot historique est conservé et ne doit pas être modifié :

```text
docs/archive/2026-08-20_pre_semantic_naming_repair/RH_STRATEGIE_SEMANTIQUE.md
```

## Compilation directe du weld pair-spécifique

Depuis :

```bash
cd formalization/rh_gap_criterion
```

Compile directement :

```text
RhGapCriterion.SemanticMirrorPairPrimeWeld
```

Si erreur : tu peux corriger UNIQUEMENT un détail de syntaxe, namespace, import, coercion, notation, ordre de réécriture ou API Lean nécessaire à la compilation.

Les énoncés suivants doivent conserver EXACTEMENT leur sens :

```text
RhGap.MirrorPairPrimeJunction
RhGap.MirrorPairPrimeJunction.selectedBlock
RhGap.MirrorPairPrimeJunction.rows_are_exact_mirror_pair
RhGap.MirrorPairPrimeJunction.sourceSensitiveEntries_differ
RhGap.MirrorPairPrimeJunction.samePrimeLabels_differentSourceEntries
RhGap.MirrorPairPrimeJunction.reconstructedGrammar_eq_activePrimeBlock
RhGap.MirrorPairPrimeJunction.canonicalZeroSource_encodes_activePrimeBlock
RhGap.MirrorPairPrimeJunction.collectivePrimeBridge
RhGap.mirrorPairPrimeJunction_exists

RhGap.LocalizedMirrorPairPrimeWeldCase
RhGap.localizedMirrorPairPrimeWeldCase_exists
RhGap.LocalizedMirrorPairPrimeWeldCase.partnershipBlock_starts_at_pairPrimeColumn
RhGap.LocalizedMirrorPairPrimeWeldCase.partnershipBlock_is_one_transition
RhGap.LocalizedMirrorPairPrimeWeldCase.capturePrimeWindow_starts_at_pairPrimeColumn
RhGap.LocalizedMirrorPairPrimeWeldCase.capturePrimeWindow_has_one_transition
RhGap.LocalizedMirrorPairPrimeWeldCase.capturePrimeSide_eq_pairPrimeGrammar
RhGap.LocalizedMirrorPairPrimeWeldCase.pairSourceDefect_on_partnershipBlock
RhGap.LocalizedMirrorPairPrimeWeldCase.pairRows_and_sourceDefect
RhGap.LocalizedMirrorPairPrimeWeldCase.samePrimeLabels_pairSourceEntriesDiffer
RhGap.LocalizedMirrorPairPrimeWeldCase.collectivePrimeBridge_on_partnershipBlock
RhGap.LocalizedMirrorPairPrimeWeldCase.orderedTrouble_and_pairPrimeDefect_coexist
```

Audit logique du weld :

```text
CHOSEN_ZERO_AND_MIRROR_ARE_EXACT_ORDERED_ROWS = true
PAIR_SOURCE_DEFECT_EXISTS = true
PARTNERSHIP_BLOCK_START_EQUALS_DEFECT_PRIME_COLUMN = true
PARTNERSHIP_BLOCK_LENGTH_IS_ONE_TRANSITION = true
CAPTURE_PRIME_SIDE_EQUALS_PAIR_ACTIVE_PRIME_GRAMMAR = true
COLLECTIVE_PRIME_BRIDGE_USES_SAME_PRIME_BLOCK = true
ORDERED_ZERO_TROUBLE_COEXISTS_IN_SAME_CASE = true
RADIAL_DEFECT_NONZERO_IN_OFFLINE_CASE = true
ZERO_GAP_INDEX_EQUALS_PRIME_INDEX = false / NOT CLAIMED
MIRROR_BRANCH_COINCIDENCE_ASSUMED = false
```

## Compilation directe de la proof spine

Ensuite compile directement :

```text
RhGapCriterion.SemanticProofSpine
```

Objets à préserver :

```text
RhGap.OffLineMirrorTroubleCase
RhGap.offLineMirrorTroubleCase_exists
RhGap.MemberMirrorGeometry
RhGap.PrimeGrammarCoverage
RhGap.FiberTowerCoverage
RhGap.TransportProvenanceCoverage
RhGap.DefectTransportCoverage
RhGap.ReflectionStarCoverage
RhGap.LocalizedPartnershipCoverage
RhGap.localizedPartnershipCoverage_holds
RhGap.OffLineMirrorTroubleCase.coverage
RhGap.MirrorBranchCoincidence
RhGap.mirrorBranchCoincidence_iff_critical
RhGap.mirrorBranchCoincidence_fails_in_offLine_case
RhGap.mirrorBranchCoincidence_independent_of_zero_window
RhGap.riemannHypothesis_of_universal_mirrorBranchCoincidence
RhGap.universal_mirrorBranchCoincidence_iff_rh
RhGap.terminalImplicationForceAccounting
```

Audit logique proof spine :

```text
LOCALIZED_PARTNERSHIP_COVERAGE_CONTAINS_TERMINAL_COINCIDENCE = false
OFFLINE_CASE_HAS_NONZERO_RADIAL_DEFECT = true
OFFLINE_CASE_HAS_ORDERED_TROUBLE = true
OFFLINE_CASE_HAS_NONTERMINAL_COVERAGE = true
MIRROR_BRANCH_COINCIDENCE_IFF_CRITICAL = true
MIRROR_BRANCH_COINCIDENCE_INDEPENDENT_OF_ZERO_WINDOW = true
TERMINAL_FORCE_ACCOUNTING_IS_EQUIVALENCE_NOT_EXHAUSTION = true
```

## Interdictions absolues

```text
- affaiblir un type ;
- supprimer un champ mathématique ;
- remplacer une preuve par True ;
- ajouter une hypothèse mathématique ;
- utiliser sorry/admit/axiom ;
- modifier le contenu sémantique d'un nom ;
- créer une nouvelle loi scientifique ;
- travailler sur la contrainte scientifique manquante ;
- identifier trouble.gapIndex avec junction.primeIndex ;
- introduire une égalité gap zéro / gap premier ;
- modifier les documents sémantiques ou mathématiques ;
- modifier CLAUDE.md ;
- réintroduire les anciens noms numériques comme vocabulaire actif.
```

Si une erreur Lean ne peut être corrigée sans changer le sens, STOP et rapporte l'erreur exacte.

## Root imports

SEULEMENT après les deux compilations directes vertes, ajoute à :

```text
formalization/rh_gap_criterion/RhGapCriterion.lean
```

les imports :

```lean
import RhGapCriterion.SemanticMirrorPairPrimeWeld
import RhGapCriterion.SemanticProofSpine
```

Évite les doublons si l'un est déjà importé transitivement.

Puis lance :

```bash
lake build
```

Ne pas utiliser `lake -j 8 build`.

## Axiomes

Obligatoire :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound
```

Audite les nouveaux théorèmes principaux avec `#print axioms` ou l'outil équivalent déjà utilisé dans le dépôt.

## Git

Si tout est vert :

```text
commit direct sur main
push origin main
vérifier HEAD = origin/main = remote main
worktree clean
```

Aucun fichier documentaire ne doit être modifié pendant cette mission. Seuls les deux modules peuvent recevoir des corrections purement locales d'API/syntaxe, et le root import peut être ajouté après les builds directs verts.

## Rapport final exact

```text
SEMANTIC_WELD_AND_SPINE_COMPILE_ONLY_DONE = true|false
BRANCH = main
HEAD_INITIAL = <caller supplied sha>
HEAD_FINAL = <sha>
ORIGIN_MAIN_FINAL = <sha>
WORKTREE_FINAL = clean|dirty

MIRROR_PAIR_PRIME_WELD_DIRECT_BUILD = green|red
SEMANTIC_PROOF_SPINE_DIRECT_BUILD = green|red
ROOT_IMPORTED = true|false
FULL_BUILD = green|red
FULL_BUILD_JOBS = <actual>
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none|<exact>
ALLOWED_AXIOMS_ONLY = true|false

PAIR_SPECIFIC_PRIME_WELD = certified|failed
PAIR_ROWS_EXACT = true|false
PAIR_SOURCE_DEFECT_ON_PARTNERSHIP_BLOCK = true|false
CAPTURE_PRIME_SIDE_WELD = true|false
COLLECTIVE_PRIME_BRIDGE_SAME_BLOCK = true|false
ZERO_GAP_PRIME_INDEX_MATCHING_INTRODUCED = false

LOCALIZED_PARTNERSHIP_COVERAGE = certified|failed
COVERAGE_IS_NONTERMINAL = true|false
MIRROR_BRANCH_COINCIDENCE_READOUT = certified|failed
MIRROR_BRANCH_COINCIDENCE_IFF_CRITICAL = true|false
ZERO_WINDOW_INDEPENDENCE = certified|failed
TERMINAL_FORCE_ACCOUNTING_ALIAS = certified|failed

SEMANTIC_DOCS_MODIFIED = false
MATHEMATICAL_DOC_MODIFIED = false
CLAUDE_MD_MODIFIED = false
NEW_SCIENCE_ATTEMPTED = false
SCIENTIFIC_LOCK_PRODUCED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Arrête-toi après ce rapport.
