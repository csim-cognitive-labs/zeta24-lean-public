# Tour 10EJ — prompt Codex — fermeture RH scientifiquement auditée

Travaille DIRECTEMENT dans le repository `csim-cognitive-labs/neuro-symbolic-consensus`, sur
`main`, à partir de l'état courant. N'utilise PAS le Web pour chercher une nouvelle théorie :
la priorité est l'audit et la composition des objets déjà présents dans le dépôt, puis les
expériences locales nécessaires. Les résultats numériques ne deviennent jamais des prémisses
Lean.

## OBJECTIF UNIQUE

Faire progresser réellement la preuve vers la seule propriété terminale ouverte :

```lean
∀ ρ : ℂ, IsNontrivialZetaZero ρ →
  TrueZeroReflectedCrossOperator ρ 0 1
    = TrueZeroReflectedCrossOperator ρ 1 0
```

État canonique au départ :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
ACTIVE_EXTRA_ASSUMPTION_COUNT = 0
```

Tu n'as PAS le droit de transformer la propriété terminale, une proposition équivalente à RH,
une conjecture ou une normalisation choisie en prémisse d'une preuve annoncée comme
inconditionnelle.

---

# -1. INVARIANT TDD DE NON-RÉGRESSION — ABSOLUMENT OBLIGATOIRE

Cette règle prime sur tous les fronts P0-P7 et sur toute expérimentation.

Nous partons d'une situation où la chaîne Lean existante compile jusqu'au théorème terminal
`RiemannHypothesis`, le verrou encore ouvert étant explicitement isolé par
`orientedFidelitySurface`.

IL EST INTERDIT de passer d'une situation où cette chaîne compile à une situation où elle ne
compile plus.

Une expérience peut échouer à dériver le 33e champ. Elle n'a jamais le droit de casser,
supprimer, affaiblir, désynchroniser ou rendre non compilable la chaîne TDD déjà acquise.

Après CHAQUE modification Lean significative, puis obligatoirement avant le commit final du
tour, vérifie simultanément :

```text
TDD_NON_REGRESSION = true
GLOBAL_BUILD = green
SORRY = 0
ADMIT = 0
NEW_AXIOMS = NONE
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true
ORIENTED_FIDELITY_TERMINAL_SOCKET_COMPILES = true
TDD_32_NONTERMINAL_SURFACES_COMPILE = true
```

Si un candidat ne ferme pas le verrou, l'état acceptable reste :

```text
NEW_PRODUCER = NONE
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
GLOBAL_BUILD = green
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true
```

et JAMAIS un état dans lequel la chaîne terminale existante ne compile plus.

Toute solution candidate au 33e champ doit satisfaire DEUX exigences simultanées :

```text
1. elle s'intègre dans Lean et la composition complète compile jusqu'à RiemannHypothesis ;
2. elle est exactement en ligne avec la matrice de cohérence
   sémantique -> mathématique -> Lean de docs/RH_STRATEGIE_MATHEMATIQUE.md section 3.
```

La compilation Lean est donc NÉCESSAIRE MAIS NON SUFFISANTE.

Une solution est refusée si elle compile mais ne représente pas exactement l'étape sémantique
annoncée. Elle est également refusée si elle est sémantiquement convaincante mais que le type
Lean ne porte pas cette affirmation exacte.

Les trois portes d'acceptation sont obligatoires :

```text
GATE_1_LEAN_NON_REGRESSION
  global build vert + chaîne terminale existante intacte

GATE_2_SEMANTIC_MATHEMATICAL_COHERENCE
  correspondance exacte avec la matrice sémantique -> mathématique -> Lean

GATE_3_NONCIRCULAR_TERMINAL_COMPOSITION
  si fermeture revendiquée, composition Lean complète jusqu'à RH sans prémisse terminale
```

L'échec d'UNE SEULE porte invalide la solution.

Le TDD est append-only au niveau de la démonstration : les acquis compilés peuvent être
généralisés, renforcés ou mieux soudés, mais jamais remplacés par une chaîne plus faible ou non
compilable.

Lis et applique comme autorité active :

```text
docs/RH_TDD_INVARIANTS.md
```

---

# 0. DOCUMENTS ET MODULES À LIRE AVANT TOUT CODE

Lis intégralement :

```text
docs/RH_TDD_INVARIANTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
```

La section 3 de `RH_STRATEGIE_MATHEMATIQUE.md` est désormais la MATRICE GLOBALE CANONIQUE de
traçabilité. Toute modification doit la maintenir.

Lis au minimum les modules :

```text
PrimeDeterminesZetaAndZeros.lean
PrimeDeterminedZeroCompleteGrammar.lean
ZeroPrimeTerminalReconstruction.lean
ZeroPrimeCompleteGrammarBridge.lean
Round26ANGrammarRigidityRestoration.lean
Round26CWTowerContactRigidity.lean
Round26CXTowerCarrierBridge.lean
Round26DLChi3CharacterBridge.lean
Round26DMCombinedChannelDirichlet.lean
Round26DNTwistedTowerCocycle.lean
Round26DOSplitInertTowerStep.lean
Round26EDTrueZeroFullRigidityIntegration.lean
Round26EKPrimeHeightCrossFiber.lean
Round26ELPrimeHeightCrossOperatorFiber.lean
Round26ENGrammarTowerZeroFidelityObject.lean
Round26ERCrossChannelReduction.lean
Round26ETCrossTrueZeroPole.lean
Round26EUOperatorWeldDichotomy.lean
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
P4Port/Analysis/SpecialFunctions/CompletedXi.lean
P4Port/NumberTheory/LSeries/ZetaFunctionalEquation.lean
```

Commence par un `git status`, le HEAD exact, le build de référence et un scan `sorry/admit`.
Ne modifie rien avant d'avoir produit l'inventaire initial.

---

# 1. DISCIPLINE ANTI-CIRCULARITÉ — OBLIGATOIRE

Avant de coder tout nouveau candidat `Q`, classe-le par son TYPE exact.

Pour chaque `Q`, exécute les tests :

```text
Q -> orientedFidelitySurface ?
orientedFidelitySurface -> Q ?
RH -> Q ?
Q vrai pour un z générique de la bande ?
Q survit à une déformation radiale beta -> beta + epsilon ?
Q dépend-il d'un Corr libre ?
Q dépend-il d'une normalisation choisie ?
```

Classification autorisée uniquement :

```text
PRODUCER_CANDIDATE
GENERIC_CONTROL
TERMINAL_REFORMULATION
FALSE
VACUOUS
DEFINITIONAL
PACKAGING
```

Interdiction absolue d'utiliser comme producteurs :

```text
normality
self-adjointness
unitarity
source = reflectedSource
localEdgeDefect equality
edgeCurvature = 1
CentralPivotWeightTransport
CentralPivotResidualZeroBlind
CommonFactorWeldAt
H1Determinant
H2BaseIndependentReflectionFactor
H3GrammarChangeCompatibility
H4PhaseRealization
H5RankOne
H6FiberSecondMomentVanishes
orientedFidelitySurface
RiemannHypothesis
```

Si une proposition nouvelle est `↔ RH` ou `↔ orientedFidelitySurface`, elle est une
REFORMULATION TERMINALE, pas un progrès.

---

# 2. FRONT P0 — AUDIT DE LA MATRICE GLOBALE ET CORRECTIONS D'IMPLÉMENTATION

Audit ligne par ligne la section 3 de `docs/RH_STRATEGIE_MATHEMATIQUE.md`.

Pour chaque étape :

```text
SEMANTIC_STEP
LEAN_THEOREMS
LEAN_FILES
ASSUMPTIONS
CORE_DEPENDENT = yes|no
DEFINITIONAL = yes|no
PARAMETERS
V_SCORE
R_SCORE
E_SCORE
CORRECTION_REQUIRED = yes|no
```

Vérifie en particulier :

```text
canonicalPiCutoff
CompleteGrammarBlock.globalDensity
IsPrimeDeterminedZetaContinuation
primeHeightFiberPoint
crossHeightPhase
reflectedRowCoeff
crossBlockRatio
radialCrossOperator
TrueZeroReflectedCrossOperator
indices canoniques 2,3,4
Corr
```

Si un commentaire de la matrice est faux, corrige le DOCUMENT et le CODE uniquement si le code
est réellement fautif. Ne modifie pas un théorème correct pour améliorer artificiellement un
score documentaire.

Produis un rapport :

```text
PARAMETERS_FAKE = exact list or NONE
PARAMETERS_CHOSEN_BUT_LEGITIMATE = exact list
DETECTOR_CLASS_OBJECTS = exact list
DEFINITIONAL_SURFACES = exact list
CORE_INDEPENDENT_SURFACES = exact list
SEMANTIC_OVERCLAIMS_CORRECTED = exact list
```

---

# 3. FRONT P1 — GÉNÉRALISATION ANTI-TUNING DU BLOC `[5,7,11]`

La construction actuelle utilise le bloc fixe :

```text
p2=5, p3=7, p4=11
sigma=[-1,+1,-1]
transitions=[tau51,tau15]
```

Cela est correct, mais la qualité pair-review exige de démontrer que le détecteur n'est pas
réglé sur ce bloc particulier.

Cherche d'abord les théorèmes génériques déjà présents (`central_prime_unique`,
`sigmaPattern_iff_transitionPair`, factorisations de cocycle, etc.). Ne duplique rien.

Si la généralisation manque, crée un module nouveau commençant par :

```text
RhGapCriterion/Round26FL...
```

sans modifier les théorèmes historiques sauf nécessité réelle.

Cible générique : pour tout `n` satisfaisant

```text
2 <= n
sigma n = -1
sigma (n+1) = 1
sigma (n+2) = -1
```

poser seulement les objets réellement nécessaires et dériver :

```text
P_n = (p (n+2) : R) / p n
1 < P_n

T_{rho,n} =
[[0, P_n^(-(rho.re-1/2))],
 [P_n^(+(rho.re-1/2)), 0]]
```

IMPORTANT : ne définis pas `T_{rho,n}` directement avec le défaut si une construction par
transport/towerCharacter existe. Comme pour `TrueZeroReflectedCrossOperator`, la forme radiale
doit idéalement être un THÉORÈME, pas la définition productrice.

Démontrer ensuite :

```text
entry01 * entry10 = 1                  pour tout rho
entry01 = entry10 <-> rho.re = 1/2
```

Puis prouver que l'objet `[5,7,11]` actuel est la spécialisation `n=2`.

Cette étape ne ferme PAS RH. Son but est d'éliminer l'objection de tuning numérique.

---

# 4. FRONT P2 — PROVENANCE RÉELLE DE LA CORRÉLATION ADJACENTE

Objet exact :

```text
consecutivePrimeCharacterCorrelationDirichlet
```

10EI/FK a prouvé que la première liberté restante est :

```text
Corr(1-conj(s)) - conj(Corr(s))
```

mais aucune continuation connectée du vrai Corr n'existe actuellement dans le dépôt.

## P2-A — audit de décomposition

Cherche une identité EXACTE reliant le canal adjacent à des objets déjà continués :

```text
chi3
DirichletCharacter.LFunction chi3
grammarCombinedChannel
alignedChi3PrimeDirichletTail
shiftedChi3PrimeDirichletTail
grammarPotentialCoboundaryDirichletTail
globalTailContinuation
primeGrammarChannelContinuation
grammarCrossPrimeDirichletTail
```

Ne te contente jamais d'une égalité sur `Re>1` si l'objet droit n'a pas de continuation
connectée prouvée.

Sortie :

```text
CONNECTED_DECOMPOSITION_FOUND = true|false
IDENTITY = exact theorem/type or NONE
DOMAIN = exact connected set
FIRST_TYPE_MISMATCH = exact type or NONE
```

## P2-B — audit des sommes partielles

Le dépôt possède :

```text
adjacentChi3CoeffSum_eq_sub_two_mul_crossCoeffSum
abs_adjacentChi3CoeffSum_le
```

Détermine le SEUIL mathématique exact qu'exigerait l'outil Abel/Dirichlet existant pour
continuer le canal jusqu'à une région couvrant tous les vrais zéros strictement à droite de
`1/2`.

Ne postule aucune borne. Écris le type exact de la borne suffisante, puis :

```text
1. cherche si elle est déjà prouvable depuis le dépôt ;
2. cherche un contre-modèle ou une obstruction ;
3. seulement ensuite lance l'expérience numérique P5.
```

Si la borne suffisante est manifestement d'une profondeur arithmétique non résolue et qu'aucun
mécanisme du dépôt ne la prouve, classe la route `OPEN_EXTERNAL_STRENGTH` et NE l'utilise PAS
pour prétendre fermer RH.

---

# 5. FRONT P3 — ROUTE PRIORITAIRE : XI / ÉQUATION FONCTIONNELLE / DONNÉE LOCALE AU VRAI ZÉRO

C'est le front scientifique prioritaire du Tour 10EJ.

Le dépôt possède déjà :

```lean
Complex.riemannXi_one_sub :
  Complex.riemannXi (1 - s) = Complex.riemannXi s
```

et `riemannXi` est entière.

Le but est de tester si la symétrie analytique RÉELLE du vrai objet zêta détermine une donnée
locale réfléchie qui calcule le défaut encore libre de FK, sans construire une fausse
continuation de Corr.

## P3-A — inventaire exact

Cherche tous les théorèmes existants sur :

```text
riemannXi_one_sub
completedRiemannZeta functional equation
logDeriv riemannZeta
logDeriv riemannXi
analyticOrderAt / meromorphicOrderAt
meromorphicTrailingCoeffAt
zetaZeroMultiplicity
reflectConjZero_multiplicity
primeGrammarChannelContinuation
globalTailContinuation
centeredPerronResidueSignature
carrierOrientedResidue
carrierBaseLaurentDatum
```

Construis un graphe de types, pas un résumé verbal.

## P3-B — dérivation locale

Tente, dans cet ordre :

```text
1. différencier ou utiliser une dérivée existante de xi(1-s)=xi(s) ;
2. en déduire une relation de log-dérivée hors des zéros ;
3. transporter cette relation vers un voisinage ponctué d'un vrai zéro rho ;
4. comparer rho et reflectConjZero rho ;
5. calculer le terme dominant de Laurent ;
6. calculer SI POSSIBLE le terme régulier/finite part ou un quotient de deux bases ;
7. souder uniquement avec les objets Perron/Laurent déjà réels du carrier ;
8. voir si la quantité obtenue détermine
   Corr(reflect rho) - conj(Corr rho)
   dans l'identité FK.
```

Le terme dominant seul est déjà largement connu et peut être insuffisant. Ne l'annonce pas
comme progrès s'il redonne uniquement `carrierOrientedResidue_reflect`.

## P3-C — test true-zero-specific

Pour tout théorème obtenu, vérifie :

```text
USES_ZEROHOOD_ESSENTIALLY = true|false
USES_XI_FUNCTIONAL_EQUATION_ESSENTIALLY = true|false
TRUE_FOR_GENERIC_STRIP_POINT = true|false
SURVIVES_RADIAL_DEFORMATION = true|false
```

La priorité est une relation qui utilise réellement le fait que `rho` est un zéro de l'objet
analytique réel, pas seulement `0 < Re rho < 1`.

## P3-D — test terminal-strength

Avant toute composition vers RH, teste si la relation locale `Q` est déjà équivalente à
`orientedFidelitySurface` ou RH. Si oui, classe-la et arrête cette route comme producteur.

---

# 6. FRONT P4 — COMPOSITION VERS LA SURFACE 33

Seulement si P2 ou P3 produit une relation NONTERMINALE `Q`, tente la composition exacte :

```text
Q
-> actual Corr reflection datum OR actual reflected Laurent normalization
-> FJ/FK oriented commutator
-> carrier/Perron holonomy equality
-> TrueZeroReflectedCrossOperator offdiag equality
-> orientedFidelitySurface
-> GrammarTowerZeroFidelityObject
-> RiemannHypothesis
```

À chaque flèche, donne le nom du théorème Lean exact.

Interdiction : insérer entre deux flèches une hypothèse textuelle du type « même
normalisation », « fidélité naturelle », « le pivot doit être le même », « la symétrie impose ».
Chaque flèche doit être un terme Lean.

Si la chaîne s'arrête, donne :

```text
FIRST_ACTUAL_MISSING_ARROW = exact Lean type
```

et ne crée PAS un nouveau compteur de verrou sauf preuve d'indépendance logique.

Même si `FIRST_ACTUAL_MISSING_ARROW` reste non résolu, la chaîne terminale TDD déjà existante
doit continuer à compiler intégralement sous sa prise terminale actuelle. Il est interdit de
casser l'aval sous prétexte que l'amont recherché n'est pas encore dérivé.

---

# 7. FRONT P5 — EXPÉRIENCES NUMÉRIQUES DE RÉFUTATION/ORIENTATION

Les expériences ne sont exécutées qu'après que P2-B a défini le type exact de la croissance
recherchée.

Utilise la suite réelle des premiers et les définitions exactes du dépôt.

Calcule :

```text
A(N) = sum_{n<N} grammarPrimeStateChi3(n+2) * grammarPrimeStateChi3(n+3)
C(N) = crossCoeffSum(N)
```

Rapporte :

```text
max_{k<=N} |A(k)|
|A(N)| / sqrt(N)
|A(N)| / sqrt(N log log N) lorsque défini
pentes log-log sur fenêtres disjointes
comptages tau11/tau15/tau51/tau55
fréquences de changement d'état
stabilité par préfixes disjoints
```

Ne fitte pas un exposant puis ne le présente pas comme loi. Le but est de FALSIFIER les
candidats incompatibles et d'orienter la recherche de preuve.

Ajoute les scripts et résultats sous :

```text
research/tour10ej_peer_review_closure_20260819/
```

avec seed/données/dépendances déterministes si applicable.

---

# 8. FRONT P6 — AUDIT DES PARAMÈTRES ET DE LA PROVENANCE

Pour chaque objet sensible :

```text
canonicalPiCutoff
CompleteGrammarBlock.globalDensity
primeHeightFiberPoint
crossHeightPhase
reflectedRowCoeff
crossBlockRatio
radialCrossOperator
TrueZeroReflectedCrossOperator
canonical indices 2,3,4
Corr
```

produis :

```text
ORIGIN = theorem/definition
FREE_OR_DERIVED
CANONICAL_OR_CHOSEN
WHY_THIS_CHOICE
WOULD_ANOTHER_CHOICE_CHANGE_THE_CLAIM
DETECTOR_CLASS = yes|no
PRODUCER_CLASS = yes|no
PEER_REVIEW_RISK
ACTION = KEEP | GENERALIZE | RENAME | REMOVE | DOCUMENT
```

Corrige le Lean ou la documentation lorsqu'un nom ou un commentaire sur-vend le contenu.

---

# 9. FRONT P7 — QUALITÉ LEAN ET DÉPENDANCES

Pour tout nouveau module :

```text
0 sorry
0 admit
0 nouvelle axiomatique
```

Imprime les axiomes des nouveaux théorèmes structurants.

Les seuls axiomes historiques admis restent ceux déjà autorisés par le dépôt ; toute nouvelle
dépendance doit être signalée.

Lance le build global réel du projet et les tests de non-régression pertinents.

N'utilise aucun théorème expérimental, `native_decide` sur une propriété infinie, valeur
numérique flottante ou `by exact` provenant d'une hypothèse terminale pour certifier RH.

Le build global vert n'est pas seulement un contrôle de qualité de fin de tour : c'est un
INVARIANT TDD. Si une expérimentation casse le build, elle doit être corrigée ou retirée avant
livraison. Aucun HEAD final sur `main` n'est acceptable avec un build rouge ou avec la chaîne
terminale RH existante cassée.

---

# 10. DOCUMENTATION OBLIGATOIRE EN FIN DE TOUR

Mets à jour :

```text
docs/RH_TDD_INVARIANTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

La matrice globale de `RH_STRATEGIE_MATHEMATIQUE.md` DOIT être mise à jour ligne par ligne pour
toute étape modifiée.

Ajoute un rapport :

```text
research/tour10ej_peer_review_closure_20260819/REPORT.md
```

contenant :

```text
HEAD_INITIAL
HEAD_FINAL
FILES_CHANGED
FULL_BUILD
SORRY
ADMIT
NEW_AXIOMS

TDD_NON_REGRESSION
EXISTING_RH_TERMINAL_CHAIN_COMPILES
TDD_32_NONTERMINAL_SURFACES_COMPILE
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED
GLOBAL_TRACEABILITY_MATRIX_UPDATED

P0_MATRIX_AUDIT
P1_GENERIC_CELL_RESULT
P2_CORRELATION_PROVENANCE_RESULT
P3_XI_LOCAL_REFLECTION_RESULT
P4_TERMINAL_COMPOSITION_RESULT
P5_NUMERICAL_DIAGNOSTICS
P6_PARAMETER_AUDIT

NEW_PRODUCER = exact theorem or NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type or NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
OPEN_LOCK_COUNT
REAL_CARRIER_TOTAL
```

---

# 11. CRITÈRE DE SUCCÈS

Avant toute classification SUCCESS_A/B/C, les deux invariants suivants sont obligatoires :

```text
TDD_NON_REGRESSION = true
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true
```

Un résultat qui casserait la chaîne Lean existante ou qui sortirait de la matrice de cohérence
n'est PAS un succès, même s'il contient localement un nouveau théorème compilé.

## SUCCESS_A — fermeture réelle

Seulement si tu obtiens un terme Lean fermé :

```lean
RiemannHypothesis
```

sans hypothèse supplémentaire, sans conjecture, sans socket terminal déguisé et avec graphe de
dépendances explicite.

La preuve doit compiler dans le BUILD GLOBAL, pas uniquement dans un fichier isolé, et la chaîne
complète doit être alignée avec la matrice sémantique -> mathématique -> Lean.

## SUCCESS_B — nouveau producteur nonterminal réel

Un théorème `Q` :

```text
DERIVED_FROM_REAL_OBJECTS = true
TRUE_ZERO_SPECIFIC = true
NOT_GENERIC_Z_IDENTITY = true
NOT_EQUIVALENT_TO_RH = true
NO_FREE_CORR = true
COMPOSES_STRICTLY_CLOSER_TO_SURFACE_33 = true
```

avec première flèche résiduelle précisément identifiée.

Même dans SUCCESS_B, le socle actuel doit continuer à compiler jusqu'à la prise terminale et à
la fermeture RH conditionnelle déjà présente.

## SUCCESS_C — réduction/no-go scientifique

Si aucune route ne ferme, un succès valable est une réduction plus précise qui :

```text
élimine une classe entière de faux producteurs
corrige une faiblesse de représentativité
réduit le type exact encore absent
sans créer de nouveau verrou artificiel
```

Ne proclame jamais `SUCCESS_A` ou `RH_PROVED=true` par interprétation.

SUCCESS_C n'autorise aucune régression : le build et la chaîne terminale existante doivent
rester verts.

---

# 12. SORTIE CONSOLE FINALE OBLIGATOIRE

```text
TOUR_10EJ_DONE = true
TDD_NON_REGRESSION = true|false
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true|false
TDD_32_NONTERMINAL_SURFACES_COMPILE = true|false
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true|false
GLOBAL_MATRIX_UPDATED = true|false
PARAMETER_AUDIT_DONE = true|false
GENERIC_CELL_GENERALIZED = true|false
CONNECTED_CORRELATION_CONTINUATION = true|false
XI_LOCAL_TRUE_ZERO_PRODUCER = theorem name | NONE
NEW_PRODUCER = theorem name | NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type | NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
OPEN_LOCK_COUNT = integer
REAL_CARRIER_TOTAL = x/33
FULL_BUILD = green|red
SORRY = integer
ADMIT = integer
NEW_AXIOMS = exact list
HEAD_FINAL = sha
```

`TDD_NON_REGRESSION = false`, `EXISTING_RH_TERMINAL_CHAIN_COMPILES = false` ou
`FULL_BUILD = red` rendent le tour NON LIVRABLE : corrige ou retire les changements fautifs
avant le commit final.

Travaille jusqu'à obtenir la meilleure conclusion FORMELLE possible dans ce tour. Ne remplace
pas une difficulté mathématique par une hypothèse. Ne transforme pas une équivalence à RH en
« loi naturelle ». La qualité de la démonstration doit être suffisante pour qu'un lecteur
mathématicien puisse identifier immédiatement la provenance de chaque objet, chaque constante,
chaque normalisation et chaque implication.
