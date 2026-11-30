# Tour 10EJ-REDO — exécution propre, TDD non-régressive, producteur vrai-zéro radial

Ce tour REMPLACE l'exécution 10EJ dont la provenance Git a été invalidée. Il ne remplace pas les
théorèmes Lean déjà intégrés s'ils sont corrects : il les réaudite depuis un SHA propre puis
poursuit uniquement la meilleure piste scientifique encore admissible.

AUCUN WEB. AUCUNE BRANCHE. AUCUN WORKTREE PARALLÈLE. AUCUN REBASE DE FIN DE TOUR.
Travaille uniquement dans `csim-cognitive-labs/neuro-symbolic-consensus` sur `main`.

Le SHA attendu de départ est fourni EXTERNEMENT par l'opérateur avec ce prompt. Ne le devine
jamais à partir d'un ancien rapport, d'un ancien prompt, d'une variable mémorisée ou d'un blob.

---

# -3. PROTOCOLE GIT ABSOLU — AVANT TOUTE LECTURE SCIENTIFIQUE

Lis d'abord `AGENTS.md` et `docs/RH_TOUR_EXECUTION_PROTOCOL.md`, puis exécute exactement :

```bash
git switch main
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
git log -1 --oneline
```

Conditions de départ obligatoires :

```text
BRANCH = main
WORKTREE_START = clean
HEAD = origin/main = ls-remote(origin/main)
HEAD = EXPECTED_RUNTIME_HEAD_INITIAL fourni par l'opérateur
```

Si UNE condition échoue : STOP AVANT TOUTE MODIFICATION et imprime la divergence exacte.

Après synchronisation, définis depuis la commande réelle et non depuis le texte de ce fichier :

```bash
HEAD_INITIAL="$(git rev-parse HEAD)"
```

Puis imprime les 40 caractères complets.

## Suppression des anciennes branches de travail

Le programme RH est `main`-only. Trois anciennes refs historiques peuvent encore exister mais
ont été neutralisées sur le même commit que `main` :

```text
agent/tour-10eh-audit-evidence
assistant/round26-ez-carrier-33-integration
assistant/round26-fc-global-laurent-provenance
```

Vérifie d'abord qu'elles ne sont ni en avance ni divergentes de `main`. Si elles pointent
exactement sur le même commit que `main`, supprime leurs refs distantes et locales :

```bash
git push origin --delete agent/tour-10eh-audit-evidence || true
git push origin --delete assistant/round26-ez-carrier-33-integration || true
git push origin --delete assistant/round26-fc-global-laurent-provenance || true

git branch -D agent/tour-10eh-audit-evidence 2>/dev/null || true
git branch -D assistant/round26-ez-carrier-33-integration 2>/dev/null || true
git branch -D assistant/round26-fc-global-laurent-provenance 2>/dev/null || true

git fetch --prune origin
git branch -a
```

Ne supprime AUCUNE branche qui aurait un commit unique non présent dans `main`; dans ce cas,
STOP et rapporte le SHA unique. Ne crée jamais une nouvelle branche pour résoudre ce problème.

État exigé ensuite : aucune branche de travail RH ; `main` est l'unique ligne de travail.

---

# -2. INVARIANT TDD — INTERDICTION DE RÉGRESSION

Le dépôt possède déjà le TDD terminal suivant :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
ACTIVE_EXTRA_ASSUMPTION_COUNT = 0
```

Le socket terminal compile déjà :

```lean
orientedFidelitySurface
  -> GrammarTowerZeroFidelityObject
  -> RiemannHypothesis
```

La recherche du producteur amont n'autorise JAMAIS à casser cet aval.

Après toute modification Lean significative et obligatoirement avant livraison :

```text
GLOBAL_BUILD = green
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true
TDD_32_NONTERMINAL_SURFACES_COMPILE = true
SORRY = 0
ADMIT = 0
NEW_AXIOMS = NONE
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true
```

Une expérience qui casse le build doit être corrigée ou retirée AVANT le commit final.

La compilation est nécessaire mais non suffisante : toute nouvelle pièce doit correspondre
exactement à la matrice sémantique -> mathématique -> Lean de
`docs/RH_STRATEGIE_MATHEMATIQUE.md`.

---

# -1. PROVENANCE 10EJ — CE QUI EST INVALIDÉ ET CE QUI DOIT ÊTRE RÉAUDITÉ

Le fichier historique
`research/tour10ej_peer_review_closure_20260819/REPORT.md` est explicitement marqué
`INVALIDATED_PROVENANCE` parce que son ancien `HEAD_INITIAL/HEAD_FINAL` était faux.

NE REPRENDS AUCUN SHA de cet ancien rapport.

En revanche les artefacts suivants sont aujourd'hui intégrés dans `main` et doivent être
réaudités sur le SHA réel de ce redo :

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26FLGenericPrimeCell.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FMXiLocalReflectionAudit.lean
research/tour10ej_peer_review_closure_20260819/run_diagnostics.py
research/tour10ej_peer_review_closure_20260819/results.json
```

Le redo doit confirmer ou corriger leurs énoncés depuis le code réel. Aucune conclusion de
l'ancien rapport ne vaut par autorité documentaire.

---

# 0. LECTURE OBLIGATOIRE APRÈS SYNCHRONISATION

Lis intégralement :

```text
AGENTS.md
docs/RH_TOUR_EXECUTION_PROTOCOL.md
docs/RH_TDD_INVARIANTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
research/tour10ej_peer_review_closure_20260819/REPORT.md
```

Puis au minimum les modules :

```text
Round26DNTwistedTowerCocycle.lean
Round26EEGrammarFinitenessSubstitution.lean
Round26CPPrimeChannelPoleIsolation.lean
Round26CUPrimeChannelCompletion.lean
Round26EKPrimeHeightCrossFiber.lean
Round26ELPrimeHeightCrossOperatorFiber.lean
Round26ENGrammarTowerZeroFidelityObject.lean
Round26EXCanonicalTrueZeroCarrier.lean
Round26EZCanonicalCarrierCore.lean
Round26FBReflectedSourceAudit.lean
Round26FCGlobalLaurentProvenance.lean
Round26FDOrientedResidueCarrierWeld.lean
Round26FDPerronCarrierHolonomy.lean
Round26FEAccumulatedCarrierResidueRealization.lean
Round26FGSixWayTerminalSocketMatrix.lean
Round26FHCentralPrimePivotCarrier.lean
Round26FIPivotReflectionCovarianceAudit.lean
Round26FJSingleLockComposition.lean
Round26FKCanonicalCorrelationReflection.lean
Round26FLGenericPrimeCell.lean
Round26FMXiLocalReflectionAudit.lean
P4Port/Analysis/SpecialFunctions/CompletedXi.lean
P4Port/NumberTheory/LSeries/ZetaFunctionalEquation.lean
ZetaPerronResidueInterface.lean
```

Construis un graphe de TYPES et de dépendances. Pas un résumé narratif.

Lance immédiatement un build global de référence AVANT nouveau Lean :

```bash
cd formalization/rh_gap_criterion
lake build
```

Enregistre le nombre réel de jobs de CETTE exécution. Ne recopie pas `8950` sans le mesurer.

---

# 1. ÉTAT SCIENTIFIQUE À RÉAUDITER — PAS À SUPPOSER

Le redo doit vérifier les faits suivants dans le Lean courant.

## 1A — détecteur générique

`Round26FLGenericPrimeCell` doit réellement prouver, pour toute cellule `n` :

```text
primeCellRatio n = p(n+2)/p(n) > 1
PrimeCellReflectedCrossOperator construit depuis towerCharacter
forme radiale dérivée APRES la définition
entry01 * entry10 = 1 pour tout rho
entry01 = entry10 <-> rho.re = 1/2
spécialisation n=2 = TrueZeroReflectedCrossOperator historique
```

Classification attendue si les types le confirment : détecteur / contrôle générique, PAS
producteur.

## 1B — route Corr

Vérifie que le premier objet libre reste :

```text
Corr(1-conj(s)) - conj(Corr(s))
```

et que le dépôt ne possède pas de continuation connectée du VRAI
`consecutivePrimeCharacterCorrelationDirichlet` dans `Re>1/2`.

Vérifie le seuil exact Abel/Dirichlet. Si la méthode exige toujours une borne de type

```text
|adjacentChi3CoeffSum N| <= C * (p(N+2))^(1/2)
```

et que cette borne n'est pas démontrée, classe :

```text
CORR_ROUTE = OPEN_EXTERNAL_STRENGTH
```

et N'ESSAIE PAS de prolonger le `tsum` brut hors de son domaine.

## 1C — route Xi locale

Vérifie que les identités dérivées de `xi(1-s)=xi(s)` sont génériques et qu'aucune partie finie
locale canonique déjà soudée au carrier n'a été obtenue. Ne recrée pas les mêmes lemmes si le
résultat est inchangé.

## 1D — finitude grammaticale

Lis le no-go 10DK. Il est INTERDIT de retenter l'implication

```text
grammar finite/return -> transport return/bounded -> criticality
```

si `grammatical_return_does_not_decide_loop` et
`grammatical_return_is_not_transport_return` sont toujours présents et compilent.

Cette classe est fermée par preuve, pas seulement par expérience.

---

# 2. DISCIPLINE ANTI-CIRCULARITÉ POUR TOUT NOUVEAU Q

Pour chaque candidat `Q`, avant de l'utiliser, remplis :

```text
Q_STATEMENT = exact Lean type
Q_ORIGIN = exact existing objects/theorems
USES_TRUE_ZERO_ESSENTIALLY = true|false
RADIAL_SENSITIVE = true|false
TRUE_FOR_GENERIC_STRIP_POINT = true|false
USES_FREE_CORR = true|false
USES_CHOSEN_NORMALIZATION = true|false
RH_IMPLIES_Q = true|false|unknown
Q_IMPLIES_ORIENTED_FIDELITY = true|false|unknown
ORIENTED_FIDELITY_IMPLIES_Q = true|false|unknown
SURVIVES_RADIAL_DEFORMATION = true|false
CLASS = PRODUCER_CANDIDATE | GENERIC_CONTROL | TERMINAL_REFORMULATION | FALSE | VACUOUS | DEFINITIONAL | PACKAGING | OPEN_EXTERNAL_STRENGTH
```

Un `Q` qui est déjà `↔ Re rho=1/2`, `↔ |H|=1`, `↔ orientedFidelitySurface` ou `↔ RH` est
TERMINAL_REFORMULATION, jamais producteur.

Interdictions comme producteur :

```text
normality
self-adjointness
unitarity
source = reflectedSource
CommonFactorWeldAt
CentralPivotWeightTransport
CentralPivotResidualZeroBlind
edgeCurvature = 1
localEdgeDefect equality
GrammarSpectralTransportCompatibility
LoopPowerBoundedAt
H1Determinant ... H6FiberSecondMomentVanishes
orientedFidelitySurface
RiemannHypothesis
```

---

# 3. FRONT PRIORITAIRE DU REDO — CANAL PREMIER VRAI-ZÉRO, COEFFICIENT LOCAL AU-DELÀ DU RÉSIDU

C'est le SEUL front nouveau prioritaire avant toute autre exploration.

Le dépôt possède déjà une information analytique vraie-zéro et radialement localisée :

```text
primeGrammarChannelContinuation
meromorphicOrderAt_primeGrammarChannelContinuation_zero = -1   sur Re(rho)>1/2
residue_primeGrammarChannelContinuation_zero = -m(rho)
residue_primeGrammarChannelContinuation_eq_carrier_source_mul
```

Le résidu est déjà connu invariant sous réflexion via la multiplicité et NE ferme PAS le
verrou. Il faut donc tester le PREMIER datum local canonique au-delà du résidu.

## 3A — inventaire mathlib/repo avant toute définition

Cherche dans le dépôt et Mathlib importé, sans Web, les APIs existantes sur :

```text
meromorphicOrderAt
meromorphicTrailingCoeffAt
analyticOrderAt
residue
Laurent series
principal part
finite part / regular part
analyticAt après soustraction du pôle
deriv / logDeriv
zeta functional equation
completed zeta / riemannXi
```

Ne crée pas un nouvel objet si l'API existante porte déjà exactement le datum nécessaire.

Sortie obligatoire :

```text
EXISTING_CANONICAL_REGULAR_PART_API = theorem/name | NONE
FIRST_API_TYPE_GAP = exact Lean type | NONE
```

## 3B — régularisation canonique du canal premier à un vrai zéro droit

Pour

```text
rho : {z : ℂ // IsNontrivialZetaZero z}
hre : 1/2 < Re rho
m = zetaZeroMultiplicity rho
```

le pôle connu a résidu `-m`.

Tente de prouver, avec les outils existants, que la soustraction exacte du terme principal
produit une fonction analytique au point :

```text
primeGrammarChannelContinuation(s) + m/(s-rho)
```

ou l'énoncé Mathlib équivalent exact.

IMPORTANT :
- pas de `if s=rho then ...` choisi arbitrairement ;
- pas de `Classical.choose` d'une valeur non caractérisée ;
- pas de prolongement défini par une constante libre ;
- l'extension au point doit être UNIQUE/canonique et prouvée depuis la méromorphie + ordre -1.

Si cette régularisation ne se déduit pas de l'API existante dans ce tour, donne le PREMIER type
Lean absent et arrête cette sous-route sans invention.

## 3C — calcul du coefficient régulier

Si 3B ferme, calcule la valeur canonique au point (partie régulière / coefficient Laurent
suivant) en la décomposant exactement :

```text
regularPart(primeGrammarChannelContinuation,rho)
 = regularPart(-zeta'/zeta,rho)
   - rho * primePowerCorrectionMellin(rho)
```

avec les termes corrects issus du calcul Lean réel.

Le but n'est pas cette formule seule. Audite ensuite sa réflexion.

## 3D — réflexion fonctionnelle du coefficient régulier

Utilise uniquement l'équation fonctionnelle canonique déjà dans le dépôt pour comparer le datum
local au vrai zéro `rho` et au vrai zéro réfléchi `1-conj(rho)`.

Il faut distinguer :

```text
SINGULAR_TERM = déjà invariant / insuffisant
REGULAR_TERM = nouveau datum candidat
EXPLICIT_GAMMA_PI_TERMS = calculés, jamais ignorés
PRIME_POWER_CORRECTION = seulement là où son analyticité est prouvée
```

Ne prétends pas que `primeGrammarChannelContinuation` est continué à gauche si cela n'est pas
prouvé. Si nécessaire, compare le canal premier au point droit avec le canal global canonique au
point réfléchi, comme le fait déjà `Round26FC` pour le résidu.

Sortie :

```text
REFLECTED_REGULAR_PART_RELATION = exact theorem | NONE
USES_ZEROHOOD_ESSENTIALLY = true|false
GENERIC_IDENTITY = true|false
RADIAL_SENSITIVE = true|false
```

## 3E — test de raccord au carrier

Seulement si 3C/3D produit un datum vrai-zéro nouveau, cherche un raccord EXISTANT ou dérivable
sans choix vers :

```text
canonicalCarrier.accumulationConstant M
carrierBaseLaurentDatum rho M
centeredPerronResidueSignature rho P
canonicalCarrier.toBlockHolonomy M N
```

Question exacte : le nouveau coefficient local impose-t-il une relation entre DEUX bases `M,N`
qui n'est pas déjà équivalente à `|H|=1` ?

Cible idéale NONTERMINALE : une loi de changement de base canonique dérivée du canal premier,
qui, combinée aux welds FD/FDPerron, calcule la comparaison réfléchie des holonomies.

Si le premier raccord possible demande directement

```text
H(rho;M,N) = H(reflect rho;M,N)
```

ou `|H|=1`, classe immédiatement TERMINAL_REFORMULATION.

---

# 4. FRONT DE CONTRADICTION DROITE/GAUCHE — SEULEMENT SI LE DATUM LOCAL LE JUSTIFIE

Pour un hypothétique vrai zéro avec `Re rho > 1/2`, le canal premier continué porte un pôle
simple. Son réfléchi est un vrai zéro à gauche.

Teste s'il existe dans le dépôt une contrainte CANONIQUE issue de la même grammaire reconstruite
`M^Z=M`, du canal premier ou de Perron qui exigerait que le datum local obtenu au point droit se
transporte au point réfléchi dans un domaine où cette même construction serait régulière ou
incompatible.

La contradiction doit porter sur UN MÊME objet analytique connecté ou sur un weld déjà prouvé.
Interdit : comparer deux fonctions sans théorème d'identification sur un domaine connexe.

Sortie :

```text
RIGHT_LEFT_SAME_OBJECT = true|false
CONNECTED_DOMAIN = exact set | NONE
CONTRADICTION = exact Lean theorem/type | NONE
FIRST_MISSING_IDENTIFICATION = exact Lean type | NONE
```

---

# 5. FRONT HOLONOMIE — COMPOSITION TERMINALE UNIQUEMENT APRÈS UN PRODUCTEUR

La relation déjà prouvée est :

```text
H(reflect rho;M,N) = conj(H(rho;M,N))^-1
```

et le verrou terminal, sur `[2,4)`, est :

```text
H(rho;2,4) = H(reflect rho;2,4)
```

Tu n'as PAS le droit de présenter cette égalité comme le nouveau Q : elle est la reformulation
terminale déjà connue.

Seulement si un `Q` indépendant a été dérivé en §3/§4, construis la chaîne Lean exacte :

```text
Q
-> canonical local/base datum relation
-> carrierBaseLaurentDatum / centeredPerronResidueSignature relation
-> carrier.toBlockHolonomy comparison
-> TrueZeroReflectedCrossOperator offdiag equality
-> orientedFidelitySurface
-> GrammarTowerZeroFidelityObject
-> RiemannHypothesis
```

Chaque flèche doit avoir un nom de théorème Lean exact.

Si la chaîne s'arrête :

```text
FIRST_ACTUAL_MISSING_ARROW = exact Lean type
```

Le compteur reste `OPEN_LOCK_COUNT=1` sauf preuve d'indépendance logique d'un nouveau verrou.

---

# 6. EXPÉRIENCES — UNIQUEMENT POUR FALSIFIER UNE FORMULE DÉJÀ DÉRIVÉE

Ne relance pas automatiquement le diagnostic N=1e6.

Une expérience n'est autorisée que si §3 produit une formule locale ou de changement de base
explicite à tester numériquement. Dans ce cas :

1. écris d'abord la formule exacte ;
2. définis son critère de falsification ;
3. utilise des données réelles déterministes ;
4. conserve scripts/résultats sous `research/tour10ej_redo_20260819/` ;
5. ne transforme jamais le résultat numérique en prémisse Lean.

Sinon :

```text
NEW_NUMERICAL_EXPERIMENT = NOT_NEEDED
```

---

# 7. LEAN — RÈGLES DE MODIFICATION

Préfère réutiliser les modules existants. Si un nouveau module est réellement nécessaire,
nomme-le après `Round26FM`, par exemple :

```text
RhGapCriterion/Round26FNPrimeChannelRegularPart.lean
RhGapCriterion/Round26FO...   seulement si FN produit un vrai datum
```

Un module ne doit pas exister simplement pour emballer une reformulation terminale.

Pour chaque nouveau théorème structurant :

```text
#print axioms theoremName
```

Les seuls axiomes autorisés restent le socle historique déjà présent :

```text
propext
Classical.choice
Quot.sound
```

Aucun `sorry`, `admit`, nouvelle `axiom`, `native_decide` sur une propriété infinie ou donnée
flottante comme preuve.

---

# 8. MISE À JOUR DES DOCUMENTS MAÎTRES — OBLIGATOIRE

À la fin, mets à jour SI ET SEULEMENT SI le code/audit change le contenu :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
docs/RH_TDD_INVARIANTS.md
```

La matrice globale de `RH_STRATEGIE_MATHEMATIQUE.md` doit refléter tout nouveau théorème ou toute
correction de classification.

Le statut final ne peut jamais être écrit avant le build final.

Crée/complète :

```text
research/tour10ej_redo_20260819/REPORT.md
```

---

# 9. FIN DE TOUR GIT — OBLIGATOIRE, SANS EXCEPTION

Après le build final et la documentation :

```bash
git status --short
git diff --check
git add <uniquement les fichiers du tour>
git commit -m "formalization(rh): redo Tour 10EJ from clean main"
git push origin main

git fetch origin main
HEAD_FINAL="$(git rev-parse HEAD)"
ORIGIN_MAIN_FINAL="$(git rev-parse origin/main)"
MERGE_BASE="$(git merge-base "$HEAD_INITIAL" "$HEAD_FINAL")"
git status --short
```

Conditions de livraison :

```text
HEAD_FINAL != HEAD_INITIAL          si le tour a modifié des fichiers
HEAD_FINAL = ORIGIN_MAIN_FINAL
MERGE_BASE = HEAD_INITIAL
WORKTREE_END = clean
BRANCH = main
```

Puis vérifie que chaque fichier revendiqué existe AU `HEAD_FINAL` :

```bash
git ls-tree -r --name-only "$HEAD_FINAL" | grep ...
```

Ne donne jamais comme `HEAD_FINAL` le SHA d'un worktree non commité.

---

# 10. RAPPORT FINAL OBLIGATOIRE

`REPORT.md` doit contenir au minimum :

```text
TOUR = 10EJ-REDO
EXPECTED_RUNTIME_HEAD_INITIAL = SHA fourni par l'opérateur
HEAD_INITIAL = SHA réellement mesuré
HEAD_FINAL = SHA réellement poussé
ORIGIN_MAIN_AT_START = SHA
ORIGIN_MAIN_AT_END = SHA
MERGE_BASE = SHA
BRANCH = main
WORKTREE_START = clean|dirty
WORKTREE_END = clean|dirty
REMOTE_WORK_BRANCH_COUNT = integer
LOCAL_WORK_BRANCH_COUNT = integer

FULL_BUILD_INITIAL = green|red + jobs
FULL_BUILD_FINAL = green|red + jobs
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true|false
TDD_32_NONTERMINAL_SURFACES_COMPILE = true|false
SORRY = integer
ADMIT = integer
NEW_AXIOMS = exact list

FL_REAUDITED = true|false
FM_REAUDITED = true|false
CORR_ROUTE = CLOSED_NO_GO | OPEN_EXTERNAL_STRENGTH | NEW_RESULT
XI_LOCAL_ROUTE = CLOSED_NO_PRODUCER | NEW_RESULT
GRAMMAR_FINITE_ROUTE = CLOSED_BY_10DK_NO_GO | contradiction

EXISTING_CANONICAL_REGULAR_PART_API = name | NONE
PRIME_CHANNEL_REGULARIZATION_PROVED = true|false
PRIME_CHANNEL_REGULAR_PART = theorem name | NONE
REFLECTED_REGULAR_PART_RELATION = theorem name | NONE
RIGHT_LEFT_SAME_OBJECT = true|false
RADIAL_SENSITIVE_TRUE_ZERO_DATUM = theorem name | NONE

NEW_PRODUCER = theorem name | NONE
NEW_PRODUCER_CLASS = PRODUCER_CANDIDATE | NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type | NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
OPEN_LOCK_COUNT = integer
REAL_CARRIER_TOTAL = x/33
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true|false
MASTER_DOCS_SYNCED = true|false
```

---

# 11. CRITÈRES DE SUCCÈS

## SUCCESS_A — RH réellement fermée

Uniquement si un terme Lean fermé de type `RiemannHypothesis` est produit sans hypothèse
supplémentaire, avec build global vert et chaîne de dépendances explicite.

## SUCCESS_B — producteur nonterminal réel

Le nouveau `Q` doit satisfaire simultanément :

```text
DERIVED_FROM_REAL_EXISTING_OBJECTS = true
USES_TRUE_ZERO_ESSENTIALLY = true
RADIAL_SENSITIVE = true
TRUE_FOR_GENERIC_STRIP_POINT = false
USES_FREE_CORR = false
USES_CHOSEN_NORMALIZATION = false
NOT_EQUIVALENT_TO_RH = true
NOT_EQUIVALENT_TO_ORIENTED_FIDELITY = true
COMPOSES_STRICTLY_CLOSER_TO_SURFACE_33 = true
```

## SUCCESS_C — no-go/réduction stricte

Valable seulement si le tour élimine une classe nouvelle de producteurs ou réduit le premier
type absent, tout en conservant intégralement le TDD compilant.

---

# 12. SORTIE CONSOLE FINALE — EXACTE

```text
TOUR_10EJ_REDO_DONE = true
HEAD_INITIAL = <40-char sha>
HEAD_FINAL = <40-char sha>
ORIGIN_MAIN_FINAL = <40-char sha>
MERGE_BASE = <40-char sha>
BRANCH = main
WORKTREE_END = clean|dirty
WORK_BRANCHES_REMAINING = exact list | NONE
TDD_NON_REGRESSION = true|false
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true|false
FULL_BUILD = green|red
SORRY = integer
ADMIT = integer
NEW_AXIOMS = exact list
PRIME_CHANNEL_REGULARIZATION_PROVED = true|false
REFLECTED_REGULAR_PART_RELATION = theorem name | NONE
RADIAL_SENSITIVE_TRUE_ZERO_DATUM = theorem name | NONE
NEW_PRODUCER = theorem name | NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type | NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
OPEN_LOCK_COUNT = integer
REAL_CARRIER_TOTAL = x/33
```

Travaille jusqu'à la meilleure conclusion FORMELLE réellement justifiée. Ne remplis jamais un
gap en ajoutant exactement le type recherché comme hypothèse. Ne réutilise jamais un ancien SHA
comme `HEAD_INITIAL`. Le résultat du tour n'existe que dans le commit final réellement poussé sur
`main` et vérifié contre `origin/main`.
