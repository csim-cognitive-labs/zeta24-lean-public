# SONNET — COMPILE ONLY / SEMANTIC SCIENTIFIC BOUNDARY

```text
EXPECTED_HEAD_INITIAL = PROVIDED_BY_CALLER
MODE = COMPILE_ONLY
NO_NEW_SCIENCE = true
NO_NEW_HYPOTHESIS = true
NO_NEW_PRODUCER_SEARCH = true
NO_SEMANTIC_EDIT = true
```

## Mission unique

Compiler et certifier, dans cet ordre exact :

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticMirrorPairPrimeWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticProofSpine.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticScientificBoundary.lean
```

Ces fichiers ont été écrits avant ce tour. Tu ne fais AUCUNE recherche mathématique.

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

Sinon STOP. Aucun reset/rebase destructif.

## Autorité de sens

Lire seulement pour préserver le sens :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_SEMANTIQUE_ADDENDUM_20260820.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_SCIENTIFIC_BOUNDARY.md
docs/RH_Hypotheses.md
CLAUDE.md
```

Le snapshot historique du maître sémantique est intangible :

```text
docs/archive/2026-08-20_pre_semantic_naming_repair/RH_STRATEGIE_SEMANTIQUE.md
```

## Compilation directe 1 — weld pair-spécifique

Depuis :

```bash
cd formalization/rh_gap_criterion
```

Compile directement le module :

```text
RhGapCriterion.SemanticMirrorPairPrimeWeld
```

Préserver exactement le sens de :

```text
RhGap.MirrorPairPrimeJunction
RhGap.LocalizedMirrorPairPrimeWeldCase
RhGap.localizedMirrorPairPrimeWeldCase_exists
RhGap.LocalizedMirrorPairPrimeWeldCase.capturePrimeSide_eq_pairPrimeGrammar
RhGap.LocalizedMirrorPairPrimeWeldCase.pairSourceDefect_on_partnershipBlock
RhGap.LocalizedMirrorPairPrimeWeldCase.collectivePrimeBridge_on_partnershipBlock
RhGap.LocalizedMirrorPairPrimeWeldCase.orderedTrouble_and_pairPrimeDefect_coexist
```

Assertions de sens obligatoires :

```text
EXACT_ZERO_AND_MIRROR_ROWS = true
PAIR_SOURCE_DEFECT_ON_REAL_PRIME_COLUMN = true
PAIR_SOURCE_DEFECT_IS_ZERO_PRIME_COUPLING_QUANTITY = true
PAIR_SOURCE_DEFECT_IS_PRIME_HISTORY_ONLY_QUANTITY = false
PARTNERSHIP_BLOCK_IS_PAIR_DEFECT_COLUMN = true
CAPTURE_PRIME_SIDE_IS_PAIR_ACTIVE_GRAMMAR = true
COLLECTIVE_PRIME_BRIDGE_ON_SAME_BLOCK = true
ORDERED_ZERO_TROUBLE_SAME_CASE = true
ZERO_GAP_INDEX_EQUALS_PRIME_COLUMN = false / NOT CLAIMED
TERMINAL_MIRROR_COINCIDENCE_ASSUMED = false
```

## Compilation directe 2 — proof spine

Compile :

```text
RhGapCriterion.SemanticProofSpine
```

Préserver exactement :

```text
RhGap.LocalizedPartnershipCoverage
RhGap.localizedPartnershipCoverage_holds
RhGap.MirrorBranchCoincidence
RhGap.mirrorBranchCoincidence_iff_critical
RhGap.mirrorBranchCoincidence_independent_of_zero_window
RhGap.terminalImplicationForceAccounting
```

Assertions de sens :

```text
NONTERMINAL_COVERAGE_CONTAINS_TERMINAL_READOUT = false
MIRROR_BRANCH_COINCIDENCE_IS_TERMINAL_READOUT = true
MIRROR_BRANCH_COINCIDENCE_IFF_CRITICAL = true
FORCE_ACCOUNTING_IS_NOT_EXHAUSTION = true
```

## Compilation directe 3 — frontière scientifique

Compile :

```text
RhGapCriterion.SemanticScientificBoundary
```

Préserver exactement :

```text
RhGap.MirrorPairOrderedTroublePrimeCase
RhGap.mirrorPairOrderedTroublePrimeCase_exists
RhGap.MirrorPairOrderedTroublePrimeCase.exactMirrorRows_form_heightCollision
RhGap.MirrorPairOrderedTroublePrimeCase.pairSensitiveZeroPrimeCouplingDefect_is_localized
RhGap.MirrorPairOrderedTroublePrimeCase.nonterminalCoverage
RhGap.MirrorPairOrderedTroublePrimeCase.terminalMirrorBranchCoincidence_fails
RhGap.MirrorPairOrderedTroublePrimeCase.scientificBoundary
RhGap.MirrorPairOrderedTroublePrimeCase.collectivePrimeBridge_at_pairSensitiveColumn
```

Le théorème `scientificBoundary` doit continuer à signifier exactement que, pour le MÊME cas hors ligne, coexistent AVANT toute lecture terminale :

```text
ordered zero-side successive gap = 0
pair-specific zero-prime RowContributionDefect on partnership.block.pStart
capture.primeSide = pair-specific active reconstructed grammar
full nonterminal localized-partnership coverage
nonzero radial defect
```

Le `RowContributionDefect` ci-dessus est une quantité de COUPLAGE zéro–premier : il dépend du membre zéro choisi et d'une vraie colonne première. Il ne doit jamais être requalifié en donnée de l'histoire première seule.

`scientificBoundary` ne doit PAS contenir `MirrorBranchCoincidence` ni `¬ MirrorBranchCoincidence`.

Le théorème séparé `terminalMirrorBranchCoincidence_fails` reste un DIAGNOSTIC dérivé de l'hypothèse hors ligne :

```text
NOT MirrorBranchCoincidence
```

Il ne fait pas partie de la frontière scientifique nonterminale.

Le théorème `exactMirrorRows_form_heightCollision` doit continuer à certifier :

```text
left row = chosen zero
right row = functional mirror
rows distinct
exact same zeroHeight
```

Il ne doit PAS être renforcé artificiellement en :

```text
trouble.gapIndex = left row index
trouble.gapIndex = right row index
trouble.gapIndex = prime column
```

## Corrections autorisées

Si une compilation directe échoue, tu peux corriger UNIQUEMENT :

```text
syntax
namespace qualification
missing import
coercion
notation
implicit arguments
rewrite direction
API theorem name/signature mismatch
```

Une correction est autorisée seulement si le type mathématique final garde exactement le même sens.

Si la compilation exige d'affaiblir un théorème, supprimer une donnée, ajouter une hypothèse ou changer le sens : STOP et rapporte l'erreur exacte.

## Interdictions absolues

```text
NO sorry
NO admit
NO axiom
NO new mathematical assumption
NO new conjecture
NO new producer
NO work on the missing scientific constraint
NO proof of MirrorBranchCoincidence
NO rank matching zero↔prime
NO equality zero-gap / prime-gap
NO modification of semantic documents
NO modification of mathematical documents
NO modification of CLAUDE.md
```

## Root import

Seulement lorsque LES TROIS compilations directes sont vertes, ajoute au root :

```lean
import RhGapCriterion.SemanticScientificBoundary
```

`SemanticScientificBoundary` importe déjà les deux couches précédentes. N'ajoute pas de doublons inutiles.

Puis :

```bash
lake build
```

Ne pas utiliser `lake -j 8 build`.

## Audit axiomes

Obligatoire :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound
```

Audite au minimum :

```text
localizedMirrorPairPrimeWeldCase_exists
MirrorPairOrderedTroublePrimeCase.exactMirrorRows_form_heightCollision
MirrorPairOrderedTroublePrimeCase.pairSensitiveZeroPrimeCouplingDefect_is_localized
MirrorPairOrderedTroublePrimeCase.scientificBoundary
MirrorPairOrderedTroublePrimeCase.terminalMirrorBranchCoincidence_fails
MirrorPairOrderedTroublePrimeCase.collectivePrimeBridge_at_pairSensitiveColumn
mirrorBranchCoincidence_iff_critical
terminalImplicationForceAccounting
```

## Git

Si tout est vert : commit direct sur `main`, push, puis vérifier :

```text
HEAD = origin/main = remote main
WORKTREE = clean
```

## Rapport final exact

```text
SEMANTIC_SCIENTIFIC_BOUNDARY_COMPILE_ONLY_DONE = true|false
BRANCH = main
HEAD_INITIAL = <caller supplied sha>
HEAD_FINAL = <sha>
ORIGIN_MAIN_FINAL = <sha>
WORKTREE_FINAL = clean|dirty

MIRROR_PAIR_PRIME_WELD_DIRECT_BUILD = green|red
SEMANTIC_PROOF_SPINE_DIRECT_BUILD = green|red
SEMANTIC_SCIENTIFIC_BOUNDARY_DIRECT_BUILD = green|red
ROOT_IMPORTED = true|false
FULL_BUILD = green|red
FULL_BUILD_JOBS = <actual>
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none|<exact>
ALLOWED_AXIOMS_ONLY = true|false

EXACT_MIRROR_ROWS = certified|failed
EXACT_MIRROR_ROW_HEIGHT_COLLISION = certified|failed
PAIR_ZERO_PRIME_COUPLING_DEFECT_ON_PARTNERSHIP_BLOCK = certified|failed
CAPTURE_PRIME_SIDE_WELD = certified|failed
COLLECTIVE_PRIME_BRIDGE_SAME_BLOCK = certified|failed
NONTERMINAL_COVERAGE = certified|failed
SCIENTIFIC_BOUNDARY_IS_STRICTLY_NONTERMINAL = true|false
TERMINAL_READOUT_DIAGNOSTIC_SEPARATE = true|false

ZERO_GAP_INDEX_EQUALS_PRIME_COLUMN_INTRODUCED = false
MIRROR_BRANCH_COINCIDENCE_ASSUMED = false
NEW_SCIENCE_ATTEMPTED = false
SCIENTIFIC_LOCK_PRODUCED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Arrête-toi après ce rapport.
