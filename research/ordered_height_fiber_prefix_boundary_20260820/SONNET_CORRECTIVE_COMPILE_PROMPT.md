# Sonnet — correctif imposé : compiler I/J/K, instancier H3/H11, puis attaquer H10

Date: 2026-08-20
Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branche unique autorisée: `main`

## 0. Règle d'exécution

Tu ne conçois plus librement l'architecture de H7/H3/H11. Trois fichiers Lean candidats ont été écrits sur `main` et leurs ÉNONCÉS sont la spécification à compiler:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round27ITrueMirrorOrderedFiberBridge.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27JOrderedRowPrefixRectangle.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27KMixedRowColumnCurl.lean
```

Base qui contient les trois candidats:

```text
bbdde1636252d367f5a70a1ab84105fa4e63d575
```

Le prompt lui-même peut placer `main` après ce SHA. Tu dois donc `git pull --ff-only origin main` et travailler au HEAD courant de `main`.

INTERDICTIONS ABSOLUES:

```text
NO_BRANCH = true
NO_WORKTREE_BRANCH = true
NO_SORRY = true
NO_ADMIT = true
NO_NEW_AXIOM = true
NO_THEOREM_WEAKENING = true
NO_EXTRA_SCIENTIFIC_HYPOTHESIS = true
NO_ZERO_PRIME_RANK_MATCHING = true
NO_REPLACEMENT_OF_TRUE_PAIR_BY_GENERIC_FAKE_ROWS = true
NO_TERMINAL_SOCKET_AS_PRODUCER = true
NO_STOP_AFTER_ONE_FILE = true
NO_BUDGET_OR_NEXT_TOUR_EXCUSE = true
```

Tu peux corriger UNIQUEMENT:

```text
imports
namespace qualification
implicit/explicit arguments
coercions
List.get/getElem proof terms
rewrite direction
simp/rw/calc syntax
Finset/List API names
proof tactics
proof decomposition
```

Tu ne peux PAS, sans le signaler comme échec scientifique:

```text
changer le type mathématique d'un théorème candidat
retirer une conclusion
ajouter une hypothèse
remplacer le vrai couple miroir par deux variables libres
retirer la vraie vue orderedPositiveRepresentatives
retirer la vraie famille 2/4 du théorème H3 fort
retirer le vrai PairAssemblyWindow du fichier H11
supposer mixedRowColumnCurl = 0
```

Si un énoncé est réellement faux, ne le rends pas artificiellement compilable: donne le contre-type/contre-théorème exact. MAIS continue toutes les parties indépendantes du même tour. L'arrêt après P1 est interdit.

## 1. Re-certification initiale

Exécuter exactement:

```bash
git switch main
git fetch --prune origin
git status --porcelain
git pull --ff-only origin main
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Exiger:

```text
HEAD = origin/main = remote main
WORKTREE_CLEAN = true
```

Ne touche pas aux branches distantes historiques.

## 2. P1 — compiler Round27I, sans changer sa sémantique

Fichier:

```text
Round27ITrueMirrorOrderedFiberBridge.lean
```

Objectifs NON NÉGOCIABLES à préserver:

```text
positive_true_zero_mem_orderedPositiveRepresentatives
positive_true_mirror_mem_orderedPositiveRepresentatives
orderedPositiveMirrorPairWitness_exists
OrderedPositiveMirrorPairWitness.same_height
OrderedPositiveMirrorPairWitness.height_eq_zero_between
OrderedPositiveMirrorPairWitness.internal_constellation_gaps_zero_between
positiveMirrorPair_localContext_and_orderedView
```

Le contenu scientifique exigé est:

```text
TRUE ZERO rho + Im rho > 0 + |Im rho| < T
→ rho appartient à orderedPositiveRepresentatives T
→ reflectConjZero rho appartient à la MÊME liste
→ les deux ont de vraies positions de liste
→ tout indice entre ces positions a la même hauteur
→ tous les constellationGaps internes entre elles sont nuls
→ le même couple appartient aussi au vrai canonicalLocalZeroContext
```

Aucun matching avec un indice premier.

Compiler jusqu'au vert:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/Round27ITrueMirrorOrderedFiberBridge.lean
```

Ne passe pas à P2 avant que ce fichier soit vert OU que tu aies démontré qu'un énoncé exact est faux.

## 3. P2 — compiler Round27J et fermer réellement H3

Fichier:

```text
Round27JOrderedRowPrefixRectangle.lean
```

Objectifs à préserver:

```text
orderedRowEntry
orderedRowPrefix
orderedRowPrefix_succ_of_lt
orderedRowPrefix_step_eq_entry
constellationOrderedRowPrefix
constellationOrderedRowPrefixStep
OrderedPositiveMirrorPairWitness.prefixSteps_exact
OrderedPositiveMirrorPairWitness.prefixSteps_separate_of_defect
positiveMirrorPair_realPrefixDefect_exists
positive_offline_true_pair_changeFamily_realPrefixDefect
```

Le DERNIER théorème est le résultat important. Son type doit continuer à signifier exactement:

```text
TRUE nontrivial zero rho
+ Im rho > 0
+ |Im rho| < T
+ Re rho != 1/2
→ existe une VRAIE colonne première n >= 2
→ cette colonne est une famille 2 ou 4
→ grammarWeight n 0 != 0
→ existe le témoin des VRAIES positions ordonnées de rho et reflectConjZero rho
→ les différences successives des VRAIS préfixes à ces deux positions sont distinctes
```

Tu n'as PAS le droit de remplacer `orderedPositiveRepresentatives T` par une liste `[rho,mirror]` construite à la main.

Compiler:

```bash
lake env lean RhGapCriterion/Round27JOrderedRowPrefixRectangle.lean
```

Puis `#print` le type exact de:

```text
RhGap.positive_offline_true_pair_changeFamily_realPrefixDefect
```

et `#print axioms`.

## 4. P3 — compiler Round27K et réaliser H11 sur le vrai assembly

Fichier:

```text
Round27KMixedRowColumnCurl.lean
```

Objectifs à préserver:

```text
sourceRowDifference
mixedRowColumnCurl
mixedRowColumnCurl_eq_rowDifference_sub
mixedRowColumnCurl_swap
mixedRowColumnCurl_self
mixedRowColumnCurl_eq_zero_iff_rowDifference_eq
OrderedPositiveMirrorPairWitness.mixedCurl_eq_prefixStep_curl
LocalizedMirrorPairPrimeWeldCase.pairAssemblyMixedCurl
LocalizedMirrorPairPrimeWeldCase.pairAssembly_first_rowDifference_ne_zero
LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_eq_zero_iff_adjacent_rowDifference_eq
LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_zero_propagates_defect_to_second_edge
LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_ne_zero_of_second_edge_rows_equal
```

Lecture scientifique IMPOSÉE:

```text
mixed curl = rowDifference(k) - rowDifference(k+1)
```

et, sur le VRAI `LocalizedMirrorPairPrimeWeldCase`:

```text
première arête = défaut certifié
curl = 0
→ même rowDifference sur deuxième arête
→ donc le défaut se propage sur la deuxième arête
```

Ainsi tu ne dois surtout PAS annoncer que `curl=0` produit une contradiction. Le fichier doit au contraire certifier son sens réel avant l'audit H10.

Compiler:

```bash
lake env lean RhGapCriterion/Round27KMixedRowColumnCurl.lean
```

Puis `#print axioms` sur tous les théorèmes H11 non triviaux.

## 5. P4 — root-import seulement après I/J/K verts

Seulement après compilation isolée des trois fichiers:

ajouter dans:

```text
formalization/rh_gap_criterion/RhGapCriterion.lean
```

exactement:

```lean
import RhGapCriterion.Round27ITrueMirrorOrderedFiberBridge
import RhGapCriterion.Round27JOrderedRowPrefixRectangle
import RhGapCriterion.Round27KMixedRowColumnCurl
```

puis:

```bash
lake build
```

Exiger:

```text
FULL_BUILD = green
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
```

Ne revendique pas un nombre de jobs sans copier le nombre réellement affiché.

## 6. P5 — audit H10 OBLIGATOIRE dans le même tour

Tu n'as pas le droit de terminer après la compilation I/J/K.

Après H3 et H11 compilés, audite PAR TYPE, pas par nom de fichier:

```text
CompleteStateCirculation
SemanticGrammarHierarchy
SemanticPairAssemblyWindow
Round26AWMultiLevelDisturbanceLadder
Round26B4GrammarVoiceRow
Round26B4ConstellationRefinementTable
Round26B4ConstellationPrimePatternCrosswalk
Round26FALocalEdgeChannel
Round26FHCentralPrimePivotCarrier
Round26FIPivotReflectionCovarianceAudit
ChebyshevThetaAbelBridge
ZeroPrimeGrammarCapture
```

Tu cherches UNE relation Q qui satisfait simultanément:

```text
Q est dérivée avant instanciation uniquement de l'histoire première réelle
Q ne contient pas Re rho = 1/2 comme prémisse
Q n'est pas équivalente au two-scale ratio / MirrorBranchCoincidence
Q agit après instanciation sur:
  sourceRowDifference
  OR mixedRowColumnCurl
  OR constellationOrderedRowPrefixStep
Q porte sur le même primeIndex / assemblyBlock déjà certifié
Q préserve l'identité des lignes
```

Test prioritaire imposé par Round27K:

```text
peut-on dériver prime-only:
  second assembly edge rows equal
OU
  une valeur explicite de pairAssemblyMixedCurl
OU
  une loi entry/exit qui, combinée à curl=0 propagation, ferme le bloc
OU
  une circulation/boundary conservation qui fixe sourceRowDifference au bord
```

Pour CHAQUE candidat réellement trouvé, fournir:

```text
Q_NAME =
Q_EXACT_TYPE =
Q_FILE =
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes|no
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = yes|no
Q_TRUE_FOR_GENERIC_COMPLEX_ROWS = yes|no
Q_IMPLIES_CRITICALITY_ALONE = yes|no
CRITICALITY_IMPLIES_Q = yes|no
Q_TERMINAL = yes|no
Q_COMBINES_WITH_ROUND27K = exact theorem or NONE
```

Ne déclare pas `PRIME_BOUNDARY_LAW_FOUND=false` si tu n'as pas fait cet audit. Ici l'audit est obligatoire.

## 7. Si aucun producteur H10 n'existe encore

Tu dois alors produire le PREMIER TYPE LEAN EXACT manquant, pas seulement le nom documentaire du verrou.

Le type doit être formulé avec les objets déjà compilés I/J/K et le vrai assembly. Exemple de FORME attendue, à adapter aux types réels sans l'assumer:

```text
∀ {T} (W : LocalizedMirrorPairPrimeWeldCase T),
  <PREMISE PRIME-ONLY EXISTANTE>
  → <CONTRAINTE sur W.pairAssemblyMixedCurl ou sourceRowDifference>
```

Tu dois préciser quelle prémisse prime-only manque réellement. Tu n'as pas le droit de créer une structure ayant la conclusion recherchée comme champ et d'appeler cela un progrès.

Créer dans ce cas un rapport d'audit dans:

```text
research/ordered_height_fiber_prefix_boundary_20260820/H10_TYPE_AUDIT.md
```

avec la matrice des candidats et le type manquant exact.

## 8. P6 — probe numérique H11 dans le même tour

Créer/exécuter un script reproductible dans:

```text
research/ordered_height_fiber_prefix_boundary_20260820/
```

sur au moins 5000 vrais blocs de deux colonnes, avec:

```text
beta=.5,.49,.4,.25,.6,.75
family 0 séparée de family 2/4
```

Mesurer:

```text
|mixedCurl|
|rowDifference(k)|
|rowDifference(k+1)|
|mixedCurl| / max(|rowDifference(k)|, |rowDifference(k+1)|)
```

Le but est de FALSIFIER toute loi universelle `curl=0` si elle est numériquement fausse. Aucun résultat numérique ne devient prémisse Lean.

## 9. Documents à mettre à jour APRÈS certification

Après seulement I/J/K + build global:

mettre à jour:

```text
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
CLAUDE.md
```

Statut H7 minimal attendu si I compile:

```text
H7_ORDER_CONVEXITY = LEAN_CERTIFIED
H7_TRUE_MIRROR_ORDERED_BRIDGE = LEAN_CERTIFIED
H7_LOCAL_ZERO_CONTEXT_BRIDGE = LEAN_CERTIFIED
```

Statut H3 attendu si J compile:

```text
H3_REAL_ORDERED_PREFIX_STEP_RECOVERY = LEAN_CERTIFIED
H3_TRUE_PAIR_CHANGE_FAMILY_PREFIX_DEFECT = LEAN_CERTIFIED
```

Statut H11 attendu si K compile:

```text
H11_MIXED_CURL_ALGEBRA = LEAN_CERTIFIED
H11_REAL_ASSEMBLY_INSTANTIATION = LEAN_CERTIFIED
H11_CURL_ZERO_MEANING = DEFECT_PROPAGATION, NOT CONTRADICTION
```

Ne modifie PAS:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
```

sauf si P5 trouve et compile un VRAI producteur prime-only qui change la flèche normative.

## 10. Sortie finale obligatoire — aucune omission

```text
INPUT_MAIN_HEAD =
FINAL_MAIN_HEAD =
HEAD_EQUALS_ORIGIN_MAIN =
WORKTREE_CLEAN =

ROUND27I_COMPILED = yes|no
ROUND27I_CHANGED_STATEMENTS = none|LIST
ROUND27I_AXIOMS =

ROUND27J_COMPILED = yes|no
H3_STRONG_THEOREM = exact theorem name|NONE
H3_STRONG_EXACT_TYPE =
ROUND27J_CHANGED_STATEMENTS = none|LIST
ROUND27J_AXIOMS =

ROUND27K_COMPILED = yes|no
H11_REAL_ASSEMBLY_THEOREMS =
H11_CURL_ZERO_CLASSIFICATION =
ROUND27K_CHANGED_STATEMENTS = none|LIST
ROUND27K_AXIOMS =

ROOT_IMPORTED_IJK = yes|no
FULL_BUILD = green|red
FULL_BUILD_JOBS = exact observed number
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none

PRIME_BOUNDARY_AUDIT_PERFORMED = yes
PRIME_BOUNDARY_LAW_FOUND = yes|no
PRIME_BOUNDARY_LAW_THEOREM = theorem|NONE
PRIME_BOUNDARY_LAW_EXACT_TYPE =
FIRST_EXACT_MISSING_PRIME_ONLY_TYPE = exact Lean type|NONE

H11_NUMERIC_PROBE_RUN = yes
H11_NUMERIC_VERDICT =

NEW_PRODUCER = theorem|NONE
OPEN_SCIENTIFIC_LOCK_COUNT = 1 unless genuine closure certified
RIEMANN_HYPOTHESIS_PROVED = false unless complete proof chain genuinely certified
```

Tu dois PUSHER sur `main` à la fin, sans créer de branche, et donner le SHA exact.
