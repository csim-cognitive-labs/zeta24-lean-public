# Tour 10EL — Codex — fermeture du producteur nonterminal unique vers RH

```text
DATE = 2026-08-19
EXECUTOR = Codex
AUTHORITATIVE_BRANCH = main
WORK_BRANCHES_ALLOWED = false
WEB_ALLOWED = false
PREPARATION_PARENT_SHA = 9bbfc90c7947856688c57fa84850ca0bdf99b0c2
EXPECTED_RUNTIME_HEAD_INITIAL = FOURNI_PAR_L_OPERATEUR_AU_LANCEMENT
PRIMARY_OBJECTIVE = RIEMANN_HYPOTHESIS
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
TERMINAL_FIELD = orientedFidelitySurface
```

## 0. Mission

Ce tour a un objectif unique : **produire, depuis les objets réels déjà présents dans le dépôt, le producteur nonterminal de cohérence qui manque entre les 32 surfaces acquises et `orientedFidelitySurface`, puis composer immédiatement ce producteur jusqu'à la partie réelle `1/2` et `RiemannHypothesis`.**

Ne crée pas une nouvelle stratégie. La stratégie sémantique est l'autorité de sens et la stratégie mathématique est son implémentation. Il n'existe qu'un seul verrou logique. H1–H5 sont plusieurs hypothèses de recherche pour produire ce même verrou ; elles ne sont jamais des hypothèses de preuve.

Le tour ne doit PAS s'arrêter après avoir construit un nouveau contrôle générique, une nouvelle équivalence terminale ou un détecteur. Tant que RH n'est pas fermée, passe à l'hypothèse suivante dans le même tour après avoir classé proprement la précédente.

## 1. Synchronisation VPS / Git obligatoire

Avant toute lecture scientifique :

```bash
git switch main
git fetch --prune origin
git status --porcelain
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Si le worktree est sale : STOP sans reset destructif.
Si la branche n'est pas `main` : STOP.
Si local `main` est derrière et fast-forwardable :

```bash
git pull --ff-only origin main
```

Si local est ahead/divergé : STOP, aucun rebase automatique.

Après synchronisation :

```text
HEAD = origin/main = remote main = EXPECTED_RUNTIME_HEAD_INITIAL
```

Enregistrer le SHA 40 caractères dans `HEAD_INITIAL`.

Aucune branche, aucun worktree parallèle, aucun merge/cherry-pick d'une ancienne branche RH.

## 2. Lecture obligatoire, dans cet ordre

```text
CLAUDE.md
docs/RH_TOUR_EXECUTION_PROTOCOL.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
formalization/rh_gap_criterion/RhGapCriterion/Round26ENGrammarTowerZeroFidelityObject.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26EXCanonicalTrueZeroCarrier.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FALocalEdgeChannel.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FDOrientedResidueCarrierWeld.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FEAccumulatedCarrierResidueRealization.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FJSingleLockComposition.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FNPrimeChannelRegularPart.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FORegularPartReflection.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FPRegularPartFirstJet.lean
research/tour10ek_regular_part_producer_20260819/REPORT.md
```

Avant de coder, imprimer les types exacts des théorèmes que tu vas composer.

## 3. Baseline obligatoire

```bash
cd formalization/rh_gap_criterion
lake build
```

Utiliser `lake build`, pas `lake -j 8 build`.

Enregistrer le nombre réel de jobs affiché. Ne recopier aucun ancien nombre.

Baseline logique à confirmer :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

## 4. Rappel exact du verrou et anti-circularité

La cible terminale est :

```lean
∀ ρ : ℂ, IsNontrivialZetaZero ρ →
  TrueZeroReflectedCrossOperator ρ 0 1
    = TrueZeroReflectedCrossOperator ρ 1 0
```

Cette cible, l'égalité des holonomies réfléchies sur `[2,4)`, `Re ρ = 1/2`, normalité, auto-adjonction, unitarité, `source = reflectedSource`, les sockets terminaux H1..H6, `CommonFactorWeldAt`, une égalité/constance de `localEdgeDefect` qui force déjà la centralité, ou toute propriété prouvée équivalente à RH ne peuvent JAMAIS être utilisées comme prémisses productrices.

Le premier énoncé directement absent donné par 10EK,

```lean
∀ rho, 1/2 < (rho : ℂ).re →
  (canonicalCarrier rho).toBlockHolonomy 2 4 =
    (canonicalCarrier (reflectConjZero rho)).toBlockHolonomy 2 4
```

est une FORME TERMINALE du verrou, pas le producteur.

Tu dois construire une loi en amont qui explique la cohérence des deux branches à partir de données vraies-zéros réelles.

## 5. Matrice de force obligatoire pour CHAQUE candidat Q

Avant d'utiliser Q vers la fermeture, produire :

```text
Q_EXACT_TYPE =
Q_DIRECT_DEPENDENCIES =
Q_USES_TRUE_ZERO_ESSENTIALLY = true|false
Q_PRESERVES_MEMBER_IDENTITY = true|false
Q_PRESERVES_REFLECTED_PAIR = true|false
Q_SAME_HEIGHT_COMPATIBLE = true|false
Q_SAME_BLOCK_COMPATIBLE = true|false
Q_ORIENTATION_SENSITIVE = true|false
Q_TOWER_CONNECTED = true|false
Q_PRIME_PARTNERSHIP_CONNECTED = true|false
Q_RADIAL_SENSITIVE = true|false
Q_BASE_SENSITIVE = true|false
Q_TRUE_FOR_GENERIC_STRIP_POINT = true|false
Q_SURVIVES_RADIAL_DEFORMATION = true|false
Q_USES_FREE_NORMALIZATION = true|false
Q_USES_FREE_CORR = true|false
Q_USES_RH = true|false
Q_USES_ORIENTED_FIDELITY = true|false
RH_IMPLIES_Q = true|false
Q_IMPLIES_ORIENTED_FIDELITY = true|false
ORIENTED_FIDELITY_IMPLIES_Q = true|false
Q_STABLE_ON_GENERIC_RETURN_CELL = true|false
Q_COMPOSES_DIRECTLY_TOWARD_FIELD_33 = true|false
CLASSIFICATION = PRODUCER | PROMISING | GENERIC_CONTROL | TERMINAL_REFORMULATION | FALSE | EXTERNAL_STRENGTH
```

Un producteur admissible doit être vraie-zéro spécifique, non générique, radialement/orientationnellement pertinent, non choisi, non terminal et directement composable vers le champ 33.

## 6. H1 — PRIORITÉ ABSOLUE : germe régulier canonique -> canal accumulé / base du carrier

10EK a déjà construit la valeur régulière et son unicité. Ne reconstruis pas ce germe.

Cherche le raccord EXACT entre :

```text
zetaLogDerivRegularDatum
zetaLogDerivRegularDatum_spec
tendsto_primeGrammarChannel_regularized
primeGrammarChannelContinuation
```

et :

```text
canonicalCarrier
CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant
canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted
carrierOrientedResidue
carrierBaseLaurentDatum
carrierBaseLaurentDatum_ratio_eq_blockHolonomy
```

### 6.1 Travail requis

1. Retrouver et imprimer le type exact de `canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted` et toutes ses définitions amont.
2. Déplier mathématiquement le canal accumulé pour une base arbitraire `M` : source vraie-zéro, produit d'arêtes, poids premier, translation exacte, facteur de base.
3. Déterminer si ce canal accumulé possède une régularisation canonique au même vrai zéro ou à un point canoniquement lié, dérivée du vrai canal premier régularisé.
4. Si oui, prouver l'existence ET l'unicité du datum avant de définir une valeur canonique.
5. Prouver une formule exacte qui expose la dépendance en `M`; ne jamais la choisir.
6. Comparer deux bases `M,N` et voir si la partie inconnue commune s'élimine, laissant exactement le ratio `accumulationConstant M / accumulationConstant N` ou `carrierBaseLaurentDatum M / carrierBaseLaurentDatum N`.
7. Seulement ensuite transporter cette loi par `reflectConjZero` en utilisant les théorèmes de réflexion 10EK/FJ déjà réels.
8. Tester le Q obtenu avec la matrice §5.

### 6.2 Forme de succès H1

Un succès H1 n'est PAS l'égalité terminale elle-même. Il doit ressembler conceptuellement à :

```text
CANONICAL_TRUE_ZERO_DATUM_AT_BASE rho M
 = explicit_known_base_term rho M
   + or * accumulationConstant/carrierBaseLaurentDatum rho M
```

avec un datum canonique dérivé du vrai canal, puis une loi de changement de base nonterminalement justifiée.

Si H1 fournit un Q admissible, compose IMMÉDIATEMENT :

```text
Q
 -> reflected carrier normalization law
 -> orientedFidelitySurface
 -> GrammarTowerZeroFidelityObject 33/33
 -> Re rho = 1/2
 -> RiemannHypothesis
```

Ne t'arrête pas après Q.

## 7. H2 — si la valeur H1 laisse une liberté : utiliser le premier jet

Si le raccord au niveau valeur contient encore un terme commun ou une liberté de base, utiliser :

```text
zetaLogDerivFirstRegularJet
hasDerivAt_zetaLogDerivRegularized
zetaLogDerivFirstRegularJet_one_sub
```

et différencier LA MÊME identité accumulée/base-change, au lieu d'inventer un nouvel observable.

Chercher si le premier jet élimine la liberté qui restait au niveau valeur et détermine la variation de base ou la normalisation relative.

Contrôle impératif : si la loi dérivée reste vraie pour un point générique après la même correction, elle est `GENERIC_CONTROL` et H2 est fermée pour le verrou. Ne pas ouvrir automatiquement les jets d'ordre 2,3,...

Si Q devient admissible, composer immédiatement jusqu'à RH.

## 8. H3 — résoudre les orientations sans `Corr` libre

Si H1/H2 ne soudent pas au carrier, exploiter que le verrou porte sur `tau15/tau51` séparément.

Rechercher une construction canonique des parties régulières orientées ou de leur différence en combinant :

```text
primeGrammarChannelContinuation
PrimeHeightCrossFiber
coboundaryChannelLimit
grammarCrossPrimeDirichlet
orientedTau15Cont
orientedTau51Cont
carrierOrientedResidue
zetaLogDerivRegularDatum
```

D'abord tenter une élimination algébrique de `Corr` par somme/différence. Vérifier si les composantes diagonales ou cobord déjà continuées suffisent à reconstruire la quantité orientée nécessaire.

Si une continuation de la corrélation adjacente est réellement indispensable, imprimer le PREMIER type exact qui la demande. Ne jamais utiliser un `Corr : ℂ → ℂ` libre comme continuation du vrai canal.

Si une donnée orientée canonique vraie-zéro est obtenue, soude-la au carrier, audite Q, puis ferme RH immédiatement.

## 9. H4 — contrainte nonterminale sur une cellule de retour générique

Si H1–H3 sont no-go, exploiter la seule quantité déjà identifiée comme portant simultanément défaut radial, hauteur et donnée première locale : `localEdgeDefect`.

Utiliser :

```text
localEdgeDefect
canonicalCarrier_toSectorPartial_eq_defect_weighted
localTwistedCoboundary_abel
prime grammar return/composition
pivot / alternating return cell
```

Chercher une identité DÉRIVÉE sur une cellule de retour arbitraire qui couple `tau15` et `tau51` sans poser :

```text
localEdgeDefect n = localEdgeDefect m
localEdgeDefect constant
holonomy = reflected holonomy
|holonomy| = 1
```

si ces conditions sont déjà terminales.

Le théorème candidat doit être générique sur le TYPE de cellule et non réglé uniquement sur `[5,7,11]` ou `[2,4)`.

Utiliser des contre-modèles génériques et la matrice §5. Si un Q vraie-zéro spécifique et nonterminal apparaît, compose-le immédiatement jusqu'à RH.

## 10. H5 — fallback : corrélation adjacente connectée

N'ouvrir cette route qu'après H1–H4 ou si un nouveau théorème arithmétique interne la rend immédiatement accessible.

La route exige une continuation CONNECTÉE du vrai `consecutivePrimeCharacterCorrelationDirichlet`, dérivée d'une borne ou identité prouvée. Le diagnostic numérique existant n'est pas une preuve et n'établit aucune borne asymptotique.

Les conjectures Chowla/Elliott, Hardy-Littlewood, Montgomery ou autres peuvent seulement suggérer une identité/bound à tester ou l'ordre de priorité. Elles ne peuvent apparaître dans aucun type Lean ni dépendance finale.

```text
CONJECTURE_IN_LEAN_ASSUMPTIONS = forbidden
CONJECTURE_IN_RH_PROOF_DEPENDENCIES = forbidden
```

Si une conjecture inspire une piste, prouve ensuite le théorème indépendamment de la conjecture ou abandonne la piste.

## 11. Expériences obligatoires mais non probatoires

Pour tout Q sérieux issu de H1–H4 :

1. évaluer numériquement l'identité sur plusieurs vrais zéros ;
2. l'évaluer aux mêmes hauteurs sur plusieurs points génériques radialement déplacés ;
3. si Q dépend d'une cellule, tester plusieurs cellules de retour ;
4. si Q échoue à un vrai zéro numérique, le réfuter immédiatement ;
5. si Q est aussi exact sur generic-z, le classer `GENERIC_CONTROL` ;
6. ne jamais utiliser un succès numérique comme prémisse Lean.

Documenter dans `docs/RH_EXPERIMENTS.md`.

## 12. Discipline de progression : PAS DE NOUVELLE TOUR INFINIE

Ce tour doit parcourir les hypothèses actives H1→H5 autant que nécessaire. Il est interdit de conclure après :

```text
NEW_THEOREM = auxiliary generic identity
NEW_PRODUCER = NONE
```

sans avoir testé l'hypothèse suivante.

Un nouveau théorème n'est utile que s'il :

```text
(a) produit Q ;
(b) ferme une hypothèse par no-go exact ;
(c) fournit le premier type absent indispensable à l'hypothèse suivante.
```

Ne construis pas une chaîne illimitée d'objets sans composition vers le champ 33.

## 13. Dès qu'un producteur est trouvé : fermeture immédiate

Si `NEW_PRODUCER = Q` avec `CLASSIFICATION = PRODUCER`, dans LE MÊME TOUR :

1. prouver le théorème `Q -> orientedFidelitySurface` avec dépendances explicites ;
2. construire `GrammarTowerZeroFidelityObject` sans hypothèse externe ;
3. vérifier les 33 champs ;
4. appeler la fermeture existante vers `RiemannHypothesis` ;
5. `#print axioms` sur Q, sur la fidélité dérivée et sur le théorème RH ;
6. vérifier qu'aucune conjecture, RH, centralité ou socket terminal ne figure en amont ;
7. exécuter `lake build` global.

Le succès doit donner :

```text
TDD_FIELD_COUNT = 33
REAL_CARRIER_TOTAL = 33/33
OPEN_LOCK_COUNT = 0
ORIENTED_FIDELITY_DERIVED = true
RIEMANN_HYPOTHESIS_PROVED = true
```

## 14. Si toutes H1–H5 échouent

Seulement après audit réel des cinq hypothèses, fournir :

```text
H1_VERDICT = exact no-go / exact missing type
H2_VERDICT = exact no-go / exact missing type
H3_VERDICT = exact no-go / exact missing type
H4_VERDICT = exact no-go / exact missing type
H5_VERDICT = exact no-go / external-strength type
FIRST_ACTUAL_MISSING_ARROW = exact Lean type
```

Ne transforme jamais ce type de travail en un second verrou logique : `OPEN_LOCK_COUNT` reste 1 tant que la fidélité orientée n'est pas dérivée.

## 15. Mise à jour documentaire obligatoire

Mettre à jour les documents seulement avec les résultats réellement obtenus :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md        si le sens de la preuve change — normalement NON
docs/RH_STRATEGIE_MATHEMATIQUE.md      matrice et nouvel objet/théorème
docs/RH_Hypotheses.md                  verdict H1–H5
docs/RH_EXPERIMENTS.md                 expériences et contrôles
CLAUDE.md                               état du verrou / prochain front
```

Ne réintroduis aucun historique devenu non actif dans les registres actifs.

## 16. Certification finale

```bash
cd formalization/rh_gap_criterion
lake build
```

Exigences :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none beyond [propext, Classical.choice, Quot.sound]
```

Committer et pousser directement sur `main`, puis :

```bash
git status --porcelain
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Le worktree doit être clean et les trois SHA identiques.

## 17. Rapport final obligatoire

```text
TOUR_10EL_DONE = true|false
BRANCH = main
VPS_SYNCED_TO_START_SHA = true|false
HEAD_INITIAL = <40-char SHA>
HEAD_FINAL = <40-char SHA>
ORIGIN_MAIN_FINAL = <40-char SHA>
WORKTREE_FINAL = clean|dirty
FULL_BUILD = green|red
FULL_BUILD_JOBS = <actual count>
SORRY = 0
ADMIT = 0
NEW_AXIOMS = exact list
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33 or 33/33
OPEN_LOCK_COUNT = 1 or 0
H1_VERDICT =
H2_VERDICT =
H3_VERDICT =
H4_VERDICT =
H5_VERDICT =
EXPERIMENTS_RUN =
CONJECTURE_USED_AS_HEURISTIC = yes|no
CONJECTURE_IN_PROOF_DEPENDENCIES = false
NEW_PRODUCER = theorem | NONE
NEW_PRODUCER_CLASS = PRODUCER | NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type | NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
GLOBAL_MATRIX_UPDATED = true
MASTER_DOCS_SYNCHRONIZED = true
```

Ne déclarer RH prouvée que si le théorème Lean inconditionnel compile avec les dépendances permises.
