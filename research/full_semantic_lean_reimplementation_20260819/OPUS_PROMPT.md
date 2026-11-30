# OPUS — RÉIMPLÉMENTATION COMPLÈTE SÉMANTIQUE → MATHÉMATIQUE → LEAN JUSQU'AU TDD 33/33

## Mission

Tu dois **réimplémenter la colonne vertébrale Lean du programme RH de A à Z à partir de la stratégie sémantique**, et non continuer à patcher incrémentalement le TDD actuel.

Le but est une correspondance sans faille :

```text
STRATÉGIE SÉMANTIQUE
  -> objets mathématiques exacts
  -> types Lean exacts
  -> théorèmes de correspondance explicites
  -> UN SEUL porteur canonique localisé
  -> exactement 33 propriétés du TDD sur ce même porteur
  -> dérivation non circulaire de la propriété 33
  -> Re(rho)=1/2 pour tout vrai zéro
  -> RiemannHypothesis
```

Tu es autorisé à réutiliser les objets et théorèmes existants **uniquement s'ils satisfont exactement le besoin sémantique après audit de type**. Un objet existant est un CANDIDAT, pas une autorité. S'il est mal typé, trop faible, trop fort, rank-matched par construction, générique alors qu'il doit être localisé, ou s'il ne conserve pas la provenance nécessaire, tu dois proposer puis implémenter un meilleur objet.

Ne fabrique jamais la fermeture. Si, après la réimplémentation complète et l'épuisement des routes admissibles, aucune loi nonterminale ne produit la propriété 33, tu dois le dire et fournir le premier type réellement absent. Mais tu ne dois PAS t'arrêter sur le premier no-go : la mission est d'abord de reconstruire toute l'architecture conformément à la sémantique, puis de tenter la clôture 33/33.

---

# 0. Préflight Git/VPS obligatoire

Travaille uniquement sur `main`.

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
BRANCH = main
WORKTREE_CLEAN_AT_START = true
HEAD = origin/main = remote main
```

Si divergence ou worktree sale : STOP, aucun reset/rebase destructif.

À la fin : commit direct sur `main`, push, vérifier `HEAD = origin/main = remote main`, worktree clean.

---

# 1. Ordre de lecture obligatoire

Lis intégralement, dans cet ordre :

1. `docs/RH_TOUR_EXECUTION_PROTOCOL.md`
2. `docs/RH_STRATEGIE_SEMANTIQUE.md`
3. `research/full_semantic_lean_reimplementation_20260819/ANALYSIS.md`
4. `docs/RH_STRATEGIE_MATHEMATIQUE.md`
5. `CLAUDE.md`
6. `docs/RH_Hypotheses.md`
7. `docs/RH_EXPERIMENTS.md`
8. `research/object_identity_fibered_partnership_20260819/ANALYSIS.md`
9. `research/tour10em_fibered_partnership_tdd_repair_20260819/REPORT.md`
10. les modules Lean cités dans les sections ci-dessous.

Hiérarchie scientifique :

```text
sens de RH_STRATEGIE_SEMANTIQUE.md
  > architecture corrigée de l'audit ANALYSIS.md
  > stratégie mathématique actuelle
  > hypothèses / expériences
  > noms et commentaires des modules existants
```

Un nom de théorème ou un commentaire historique ne prouve jamais une correspondance sémantique.

Si la sémantique elle-même demande une relation mathématiquement incohérente ou insuffisamment définie, tu dois proposer **le raffinement sémantique minimal explicite**, le documenter, puis seulement coder. Ne change jamais silencieusement le sens de la démonstration pour faire compiler le Lean.

---

# 2. Première livraison AVANT tout nouveau code : matrice complète à 5 colonnes

Crée :

`research/full_semantic_lean_reimplementation_20260819/CROSSWALK_BEFORE_REIMPLEMENTATION.md`

Pour **chaque étape et chaque objet de la stratégie sémantique**, au minimum §§5–64, construis le tableau :

| Étape / relation sémantique | Objet mathématique exact requis | Candidat Lean actuel | Statut réel | Action de réimplémentation |

Statuts autorisés :

```text
EXACT_REUSE
REUSE_WITH_EXPLICIT_WELD
PARTIAL
SEMANTIC_MISMATCH
TERMINAL_OR_CIRCULAR
GENERIC_CONTROL
MISSING
NOT_NEEDED_AFTER_JUSTIFIED_SEMANTIC_REFINEMENT
```

Actions :

```text
KEEP
WRAP
GENERALIZE
SPECIALIZE_WITH_PROOF
REPLACE
CREATE_NEW
REMOVE_FROM_ACTIVE_SPINE
```

Fais ensuite le tableau inverse : tout objet mathématique/Lean utilisé dans la nouvelle preuve doit pointer vers une étape sémantique. Si aucun correspondant n'existe, classer `LOW_LEVEL_RESOURCE`, `GENERIC_CONTROL` ou `HISTORICAL_ROUTE` ; ne pas l'insérer dans la colonne vertébrale.

**Ne code pas avant d'avoir ce crosswalk.**

---

# 3. Erreurs de l'architecture actuelle que tu dois tester, pas présumer corrigées

Le Tour 10EM compile, mais le nouvel audit a trouvé des assertions trop fortes. Vérifie chacune machine en main.

## 3.1 Exact pair membership dans la capture locale

Actuel :

`carrier_pair_localizes_captured_true_pair`

prouve l'appartenance de `rho` et `rho*` à `zeroHeightFinset P.capture.source T`.

Il ne semble PAS prouver :

```lean
(P.zero : ℂ) ∈ P.capture.zeroSide.members
```

ni l'appartenance du miroir à la fenêtre locale de `P.capture.zeroSide`.

Vérifie. Si absent : le verdict `SAME_CAPTURE_TRUE_PAIR` était trop fort.

## 3.2 Rank coupling caché dans `ZeroPrimeGrammarCapture n k`

Actuel :

```lean
zeroSide = zeroConstellationGrammarBlockOf source height n k
primeSide = encodeZeroGrammar source n k
```

Le même `n,k` indexe une fenêtre de zéros et un bloc premier. La sémantique interdit de définir le partenariat par correspondance de rang membre-zéro ↔ membre-premier.

Tu dois séparer conceptuellement et, si nécessaire, typiquement :

```text
zeroStart / zeroLength
primeStart / primeLength
```

Aucune égalité entre ces indices n'est permise par définition. Toute relation doit être un THÉORÈME dérivé d'un mécanisme réel de partenariat/localisation.

## 3.3 Global source reconstruction n'est pas local window reconstruction

`encodeZeroGrammar source ...` consomme la source globale via `sourceZeroChannel`, pas la seule fenêtre `zeroSide`.

Donc le record actuel ne prouve pas automatiquement :

> « ce primeSide est le bloc partenaire de cette fenêtre locale ».

Tu dois distinguer explicitement :

```text
GLOBAL_ZERO_PRIME_PARTNERSHIP
LOCAL_ZERO_CONTEXT
LOCALIZATION / BLOCK_SELECTION
```

et construire une vraie relation entre eux.

## 3.4 Block mismatch

`FiberedCanonicalZeroPrimePartnership T n k` est générique, mais les carriers utilisent `toBlockHolonomy 2 4`.

Tu dois choisir mathématiquement :

- soit prouver qu'un vrai mécanisme de localisation sélectionne toujours `[2,4)` pour le cas terminal ;
- soit généraliser les carriers/tours au bloc réellement sélectionné.

Il est interdit de laisser un type générique `n,k` dont les théorèmes utilisent silencieusement `2,4`.

## 3.5 `capture.primeSide` ↔ grammaire réellement utilisée dans le carrier

Prouver explicitement que les états, transitions, orientations, entrée/sortie, retour et support de tour utilisés par les carriers sont les projections du **primeSide de CE partenariat localisé**, pas seulement des objets qui coïncident séparément avec une grammaire canonique globale.

## 3.6 Trouble collectif ↔ défaut radial : même cause, pas égalité de valeurs

Ne jamais poser « gap vertical nul = défaut radial ».

Construire ou réutiliser un objet commun de défaut du couple miroir, conceptuellement :

```lean
MirrorPairDefect
```

qui porte le vrai couple et dont on dérive séparément :

- même hauteur ;
- distinction hors ligne ;
- collision/répétition/gap interne nul dans l'ordre zéro lorsque les conditions de voisinage sont établies ;
- défaut radial signé `d` et `-d` ;
- projection dans la fibre/carrier/tour.

Les deux manifestations doivent être des projections du même objet, jamais identifiées numériquement.

## 3.7 Persistance

La stratégie sémantique demande que la différence propre survive aux changements de représentation.

Construire une chaîne explicite :

```text
MirrorPairDefect
 -> ZeroConstellation manifestation
 -> LocalizedZeroPrimePartnership
 -> SelectedPrimeBlock + anchors
 -> HarmonicTower
 -> Direct/ReflectedCarrier
 -> OrientedTransport
 -> Radial manifestation
```

Chaque flèche doit être un théorème/projection, avec provenance conservée.

## 3.8 TDD réellement dépendant du même objet

Le champ 24 actuel est une conjonction avec `CanonicalFiberedPartnershipProvenance`, mais les champs 1..23 et 25..32 restent des universels ambiants.

Ne déclare pas `SAME_OBJECT_IDENTITY=true` simplement parce qu'on peut instancier après coup plusieurs universels au même `rho`.

Construis un TDD dont le sujet est réellement le partenariat localisé, par exemple conceptuellement :

```lean
structure FiberedPartnershipTDD (P : CanonicalLocalizedZeroPrimePartnership ...) : Prop where
  ... exactement 33 champs/propriétés de P ...
```

ou toute architecture dépendante équivalente.

L'identité du sujet n'est PAS une 34e propriété. Le décompte mécanique doit rester exactement 33.

---

# 4. Réimplémentation canonique A → Z

Ne supprime pas les modules historiques au début. Construis une **nouvelle spine canonique parallèle**, compile-la entièrement, puis seulement bascule les imports/docs/TDD vers elle. Les anciens modules restent des preuves candidates ou des contrôles.

Choisis des noms de modules clairs sous `RhGapCriterion/` ; évite une nouvelle suite de modules sans architecture. Un sous-répertoire dédié est autorisé si compatible avec Lake.

## A. Histoire première et grammaire complète

Le type canonique doit couvrir exactement ce que la sémantique utilise :

```text
member / position
gap
state
transition
orientation
pattern
occurrence
pattern family (si réellement requis)
succession
entry / exit
assembly
meta-pattern
global organization/counting
```

Candidats : `CompleteGrammarBlock`, `PatternBlock`, `PatternShape`, `transitionSuccession`, `patternSuccession`, `familySuccession`, `ZeroReconstructedMetaPattern`, `GrammarRigid`.

Audit obligatoire de la notion **famille de patterns** : ne confonds pas famille primitive de gap avec classe de plusieurs patterns ayant même rôle. Si la sémantique l'exige réellement, implémente-la. Si elle n'est pas nécessaire, justifie et raffine la sémantique, sans simple suppression silencieuse.

La « densité globale » doit être nommée selon sa vraie force : comptage/valeur locale/theta si c'est ce que Lean possède ; ne jamais l'appeler densité asymptotique.

## B. Histoire zéro et constellation complète

Construire/réutiliser un objet qui porte explicitement :

```text
members
heights
multiplicities
symmetries
order
neighborhoods / successive gaps
transitions/patterns/families réellement admissibles
entry/exit
successions
counting/global organization
```

Candidat : `ZeroConstellationGrammarBlock`.

Audit anti-circularité obligatoire : les objets `zeroMemberState` / transitions descendants sont connus comme détecteurs de la ligne critique. Ne les utilise jamais comme rigidité amont si leur propriété est terminal-equivalente.

## C. Partenariat global

Construire un type conceptuellement de la forme :

```lean
GlobalZeroPrimePartnership
```

Il porte la relation globale entre la source zéro complète et l'histoire première reconstruite, notamment :

```text
prime -> zero source determination
zero source -> reconstructed prime history
M^Z = M
multiplicity preservation
complete grammar preservation
```

Il ne porte AUCUN matching de rang local par définition.

Candidats : `primeDeterminedZeroSource_eq_canonical`, `prime_determined_zero_complete_grammar_eq_canonical`, `zero_completeGrammarBlock_eq_prime_completeGrammarBlock`, `encodeZeroGrammar_canonical_eq_prime_grammar`.

## D. Contexte zéro local contenant réellement le couple

Pour un vrai zéro `rho`, construire un contexte local où :

- `rho` est réellement membre ;
- `reflectConjZero rho` est réellement membre ;
- les deux appartiennent à la même constellation/tranche ;
- s'il faut une fenêtre finie, la fenêtre est choisie avec un théorème d'appartenance, pas un `n=2` arbitraire ;
- hauteur, multiplicité, symétrie, ordre et voisinages sont conservés.

Il est permis que le contexte local soit défini par un sous-finset/intervalle contenant le couple plutôt qu'une fenêtre de rang, si cela reflète mieux la sémantique.

## E. Défaut canonique du couple miroir

Construire/retrouver `MirrorPairDefect` ou équivalent, nonterminal et sans conclusion cachée.

Il doit exister pour tout vrai couple et permettre, sous hypothèse hors ligne, de dériver ses manifestations sans introduire RH.

## F. Localisation du partenariat global

Construire un type conceptuellement :

```lean
LocalizedZeroPrimePartnership
```

qui contient :

```text
GlobalZeroPrimePartnership
LocalZeroContext contenant le vrai couple
PartnerPrimeBlock sélectionné
proof que ce bloc est le bloc partenaire de ce contexte selon la vraie loi du partenariat
two anchors
same complete prime grammar actually used downstream
MirrorPairDefect
```

**Les indices de la fenêtre zéro et du bloc premier doivent rester séparés tant qu'un théorème ne les relie pas.**

Cherche d'abord dans l'historique les objets de sélection/localisation déjà construits :

- `ConstellationPrimePatternCrosswalkCell` ;
- `SemanticStructuralRaccord` ;
- lossless spine 10AJ/10AL ;
- objets Chebyshev/tour donnant les points de rencontre/ancrage ;
- `Round26FHCentralPrimePivotCarrier`, FI ;
- toute loi de block selection / anchors.

Ces objets sont candidats. S'ils n'expriment qu'un tableau rectangulaire ou des labels indépendants de la ligne, ils ne constituent pas encore une sélection unique : ne les surinterprète pas.

## G. Tour Harmonique du partenariat localisé

La tour doit être un transport du **bloc sélectionné de F**, pas une tour globale retrouvée après coup.

Conserver :

```text
same anchors
same block
same height
same grammar
orientation tau15
orientation tau51
levels/support
```

Candidats : `towerCharacter`, `PrimeHeightCrossPairFiber`, generic prime cells `Round26FLGenericPrimeCell`, carriers existants.

Si le bloc fixe `[2,4)` est retenu, fournir le théorème de sélection qui le justifie pour le partenariat considéré. Sinon généraliser le carrier au bloc `pStart/pEnd` réellement sélectionné.

## H. Carriers comme projections du même partenariat

Construire les carriers direct/réfléchi **depuis** le partenariat localisé ou prouver une équivalence de types/projections forte.

Exiger :

```text
directCarrier.basePoint = rho
reflectedCarrier.basePoint = rho*
carrier grammar = projection du PartnerPrimeBlock de P
carrier anchors = anchors de P
carrier tower = tower de P
fiber = fiber de P
```

Pas seulement « les deux utilisent une grammaire canonique globalement égale ».

## I. Persistance du défaut

Prouver que le même `MirrorPairDefect` a :

- une projection constellation ;
- une projection radiale/fibre ;
- une projection transport/holonomie.

Cette étape doit implémenter exactement les §§ « différence propre » et « persistance » de la sémantique.

## J. TDD 33 propriétés sur le même P

Redéfinis le TDD canonique sur le partenariat localisé réel.

Contraintes :

```text
TDD_FIELD_COUNT = 33 exact
fields 1..32 = nonterminal
field 33 = oriented fidelity
NO field 34
NO RH field
NO critical-line field
NO normality/unitarity/selfAdjoint field as primitive
```

Les 33 rôles historiques sont des candidats de mapping. Pour chaque champ, prouve qu'il est la projection de `P`. Si l'ancien type est mal spécifié mais le rôle sémantique correct, remplace le type en conservant le rôle et le décompte.

Construis aussi le TDD amputé :

```text
MinusFidelity(P)
```

et prouve les 32 propriétés pour le partenariat canonique sans RH.

La sonde doit garantir qu'aucune force terminale n'a été cachée dans les 32 champs.

---

# 5. La propriété 33 et la fermeture

La cible terminale reste la fidélité orientée du même partenariat. Son expression Lean finale peut être l'égalité des deux lectures orientées normalisées si et seulement si le crosswalk sémantique le confirme.

Tu dois rechercher une loi **strictement en amont** de cette égalité, dérivée du partenariat réimplémenté.

Ne commence cette recherche qu'après fermeture de toutes les soudures A→J.

## Classes prioritaires de lois à auditer

Sans en supposer aucune :

1. unicité de la **localisation** du partenariat sur le même contexte zéro et les mêmes ancrages ;
2. fidélité/injectivité du transport de la Tour Harmonique ;
3. naturalité/fonctorialité sous l'involution miroir ;
4. loi d'assemblage entrée–pivot–sortie du même bloc ;
5. compatibilité entre les deux orientations et le même pivot réel ;
6. propriété de gluing de deux incidences du même membre central ;
7. rigidité du méta-pattern / famille de patterns si elle est réellement utilisée ;
8. persistance/injectivité de `MirrorPairDefect` sous le partenariat ;
9. impossibilité de deux réalisations locales distinctes pour une même donnée globale **si cette unicité est prouvée indépendamment de RH** ;
10. anciens candidats H1–H5 uniquement si la nouvelle architecture montre qu'une donnée analytique low-level est réellement requise.

Pour toute loi Q, remplir et PRouver/auditer :

```text
Q_EXACT_TYPE
Q_SEMANTIC_ROLE
DIRECT_DEPENDENCIES
USES_TRUE_ZERO_ESSENTIALLY
USES_EXACT_LOCAL_ZERO_CONTEXT
USES_GLOBAL_PARTNERSHIP
USES_SELECTED_PRIME_BLOCK
USES_BOTH_ORIENTATIONS
USES_MIRROR_PAIR_DEFECT
RADIAL_SENSITIVE
HEIGHT_COMPATIBLE
BLOCK_COMPATIBLE
ORIENTATION_SENSITIVE
TRUE_FOR_GENERIC_COMPLEX_POINT
USES_FREE_NORMALIZATION
USES_FREE_CORR
USES_CONJECTURE
USES_RH
USES_ORIENTED_FIDELITY
RH_IMPLIES_Q
Q_IMPLIES_RH
Q_IMPLIES_FIELD33
FIELD33_IMPLIES_Q
CLASSIFICATION
```

Classifications :

```text
PRODUCER
PROMISING
GENERIC_CONTROL
TERMINAL_REFORMULATION
FALSE
EXTERNAL_STRENGTH
```

Une loi `Q ↔ RH` ou `Q ↔ field33` n'est PAS un producteur.

## Succès terminal

Dès qu'un producteur nonterminal valide existe :

```text
producer(P)
 -> field33(P)
 -> Re(P.zero)=1/2
```

puis universaliser sur tout vrai zéro et compiler :

```lean
RiemannHypothesis
```

Aucune étape documentaire ne remplace cette composition Lean.

---

# 6. Expériences et conjectures

Les conjectures peuvent uniquement organiser les priorités. Elles sont interdites dans les hypothèses Lean et dépendances de preuve.

```text
CONJECTURE -> intuition/priorité -> expérience -> type Lean -> preuve indépendante OU abandon
```

Les expériences servent à :

- falsifier un candidat ;
- détecter un contrôle générique ;
- vérifier l'orientation/radialité ;
- distinguer deux localisations candidates ;
- trouver un contre-modèle aux 32 propriétés.

Elles ne prouvent jamais RH.

Si une conjecture (Chowla/Elliott, Hardy–Littlewood, Montgomery, etc.) suggère une relation, consigne-la dans `RH_Hypotheses.md` uniquement comme heuristique et retire-la intégralement avant la chaîne finale.

---

# 7. Tests de non-circularité structuraux obligatoires

En plus des matrices Q :

## Test RANK-DECOUPLING

Le nouveau partenariat doit compiler avec des types séparés pour indices zéro et premier. Toute égalité éventuelle doit apparaître comme théorème, pas comme réutilisation du même paramètre.

## Test WINDOW-MEMBERSHIP

Pour le partenariat localisé de `rho`, prouver que `rho` et le miroir appartiennent au contexte local réellement utilisé. Une simple appartenance au finset global de hauteur n'est pas suffisante si le contexte est une fenêtre plus petite.

## Test BLOCK-IDENTITY

Prouver que le bloc utilisé par la capture/localisation est exactement celui utilisé par la tour et les carriers.

## Test GRAMMAR-IDENTITY

Prouver que les états/transitions/orientations du carrier proviennent du `primeSide` du même partenariat.

## Test DEFECT-PERSISTENCE

Prouver que la manifestation radiale et la manifestation constellation proviennent du même `MirrorPairDefect`.

## Test SAME-P-DEPENDENCY

Les 32 surfaces doivent être théorèmes du même `P`, pas seulement universels indépendants regroupés dans un `Prop`.

## Test OFFLINE-MODEL

Avant field33, construire autant que possible un modèle/instance avec un couple abstrait hors ligne ou au moins montrer que `MinusFidelity(P)` n'implique pas par construction `Re=1/2`. Si l'instance impossible résulte déjà d'un champ 1..32, identifier précisément ce champ : il a probablement caché une force terminale.

---

# 8. Candidats existants à auditer systématiquement

Au minimum :

```text
ZeroPrimeCompleteGrammarBridge
PrimeDeterminedZeroCompleteGrammar
ZeroPrimeGrammarCapture
ZeroReconstructedMetaPattern
Round26B4ConstellationPrimePatternCrosswalk
Round26BASemanticIntruderChain
Round26B4OrbitInternalDefect
Round26ANGrammarRigidityRestoration
Round26ELPrimeHeightCrossPairFiber / related
Round26EXCanonicalTrueZeroCarrier
Round26FHCentralPrimePivotCarrier
Round26FIPivotReflectionCovarianceAudit
Round26FLGenericPrimeCell
Round26FRFiberedCanonicalPartnership
Round26ENGrammarTowerZeroFidelityObject
Round26FSFiberedPartnershipTDDRepair
research/tour10aj_lossless_terminal_rigidity_20260809
research/tour10al_lossless_spine_terminal_20260809
```

Pour chacun :

```text
SEMANTIC_OBJECT =
EXACT_TYPE =
REUSE_STATUS = KEEP | WRAP | GENERALIZE | REPLACE | RESOURCE_ONLY
WHY =
```

---

# 9. Documentation à produire pendant le chantier

Créer dans :

`research/full_semantic_lean_reimplementation_20260819/`

au minimum :

```text
CROSSWALK_BEFORE_REIMPLEMENTATION.md
TYPE_ARCHITECTURE.md
REUSE_MATRIX.md
SEMANTIC_GAPS_FOUND.md
FIELD_33_PRODUCER_AUDIT.md
REPORT.md
```

Après compilation finale seulement, mettre à jour honnêtement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
CLAUDE.md
```

Le nouveau tableau maître de correspondance à 5 colonnes doit être intégré à `RH_STRATEGIE_MATHEMATIQUE.md` et ne contenir aucun `PROUVÉ` sans théorème/fichier exact.

`CLAUDE.md` doit être mis à jour pour `PRIMARY_EXECUTOR = Opus` si cette bascule devient l'état actif.

---

# 10. Discipline Lean

Obligatoire :

```text
sorry = 0
admit = 0
new axiom = 0
allowed axioms = propext, Classical.choice, Quot.sound
CONJECTURE_IN_LEAN_ASSUMPTIONS = false
CONJECTURE_IN_RH_PROOF_DEPENDENCIES = false
```

Chaque claim `PROVED` doit fournir :

```text
THEOREM
EXACT_TYPE
FILE
DIRECT_DEPENDENCIES
ASSUMPTIONS
AXIOMS
SEMANTIC_ROLE
```

Build supporté :

```bash
cd formalization/rh_gap_criterion
lake build
```

Ne pas utiliser `lake -j 8 build`.

Compile d'abord chaque nouveau module directement, puis root-import seulement après vert.

---

# 11. Interdictions absolues

Ne pas :

- préserver un type existant uniquement parce qu'il est déjà compilé ;
- utiliser le même indice zéro/premier par commodité ;
- appeler « same capture pair » une simple appartenance à la tranche globale ;
- appeler « same block » deux objets dont les indices ne sont pas soudés par théorème ;
- identifier gap nul et défaut radial comme valeurs égales ;
- utiliser `zeroMemberState` terminal comme rigidité indépendante ;
- supposer l'égalité des holonomies ;
- supposer normalité, unitarité, auto-adjonction, module unité ou centralité ;
- utiliser `Corr` libre ;
- introduire une normalisation choisie pour forcer l'égalité ;
- ajouter une 34e propriété TDD ;
- déclarer `32/32` simplement parce que 32 théorèmes ambiants existent ;
- mettre à jour les documents comme « complet » avant build et crosswalk final ;
- utiliser une conjecture dans la preuve.

---

# 12. Critères de réussite de la réimplémentation

La réimplémentation architecturale est réussie seulement si :

```text
SEMANTIC_TO_LEAN_CROSSWALK_COMPLETE = true
ZERO_AND_PRIME_LOCAL_INDICES_DECOUPLED = true
TRUE_PAIR_MEMBERSHIP_IN_LOCAL_CONTEXT = proved
GLOBAL_PARTNERSHIP = proved
LOCALIZATION_RELATION = proved
PARTNER_PRIME_BLOCK_SELECTED = proved
BLOCK_ANCHORS_SHARED = proved
CAPTURE_PRIMESIDE_TO_CARRIER_GRAMMAR = proved
MIRROR_PAIR_DEFECT_OBJECT = proved
CONSTELLATION_DEFECT_PROJECTION = proved
RADIAL_DEFECT_PROJECTION = proved
DEFECT_PERSISTENCE_THROUGH_TOWER = proved
TDD_FIELD_COUNT = 33
TDD_FIELDS_1_TO_32_ARE_PROPERTIES_OF_SAME_P = true
MINUS_FIDELITY_INHABITED = true
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
```

La mission RH est réussie seulement si EN PLUS :

```text
NONTERMINAL_ADMISSIBILITY_PRODUCER = proved
FIELD_33_DERIVED = true
REAL_CARRIER_TOTAL = 33/33
OPEN_LOCK_COUNT = 0
RIEMANN_HYPOTHESIS_PROVED = true
```

---

# 13. Si la fermeture ne compile toujours pas

Tu n'as pas le droit de déclarer une victoire. Mais tu n'as pas non plus le droit de revenir simplement à `NEW_PRODUCER=NONE` après un test local.

Tu dois alors fournir :

1. le crosswalk complet après réimplémentation ;
2. la preuve que toutes les soudures sémantiques A→J sont réellement closes ;
3. l'objet `P` exact ;
4. les 32 propriétés exactes de `P` ;
5. un contre-modèle, une indépendance, ou au minimum un type précis montrant pourquoi 1..32 ne donnent pas 33 ;
6. le **premier énoncé nonterminal réellement absent**, pas une reformulation de field33 ;
7. tous les candidats existants testés et leur no-go ;
8. les hypothèses expérimentales/conjecturales possibles classées uniquement pour priorité future.

---

# 14. Rapport final obligatoire

```text
FULL_REIMPLEMENTATION_DONE = true|false
BRANCH = main
VPS_SYNCED_TO_START_SHA = true|false
HEAD_INITIAL = <40-char SHA>
HEAD_FINAL = <40-char SHA>
ORIGIN_MAIN_FINAL = <40-char SHA>
WORKTREE_FINAL = clean|dirty
FULL_BUILD = green|red
FULL_BUILD_JOBS = <actual>
SORRY = 0
ADMIT = 0
NEW_AXIOMS = exact list
SEMANTIC_TO_LEAN_CROSSWALK_COMPLETE = true|false
SEMANTIC_RELATIONS_TOTAL = <n>
SEMANTIC_RELATIONS_EXACTLY_IMPLEMENTED = <n>
SEMANTIC_RELATIONS_PARTIAL = <n>
SEMANTIC_RELATIONS_MISSING = <n>
MATH_OBJECTS_WITHOUT_ACTIVE_SEMANTIC_ROLE = <n/list>
ZERO_PRIME_RANK_COUPLING_REMOVED = true|false
TRUE_PAIR_IN_EXACT_LOCAL_CONTEXT = true|false
GLOBAL_TO_LOCAL_PARTNERSHIP_WELD = true|false
PARTNER_PRIME_BLOCK_SELECTION_PROVED = true|false
SAME_BLOCK_ANCHORS_PROVED = true|false
CAPTURE_TO_CARRIER_GRAMMAR_WELD = true|false
MIRROR_PAIR_DEFECT_OBJECT = theorem/type | NONE
DEFECT_PERSISTENCE_PROVED = true|false
TDD_FIELD_COUNT = 33
TDD_DEPENDENT_ON_SAME_P = true|false
NONTERMINAL_SURFACES_PROVED = 32/32 or exact
MINUS_FIDELITY_INHABITED = true|false
FIELD_33_PRODUCER = theorem | NONE
FIELD_33_PRODUCER_CLASS =
ORIENTED_FIDELITY_DERIVED = true|false
REAL_CARRIER_TOTAL = 32/33 or 33/33
OPEN_LOCK_COUNT = 1 or 0
RIEMANN_HYPOTHESIS_PROVED = true|false
CONJECTURE_IN_PROOF_DEPENDENCIES = false
MASTER_DOCS_SYNCHRONIZED = true|false
CLAUDE_MD_SYNCHRONIZED = true|false
```

# Directive finale

**Ne poursuis pas l'architecture 10EM par petites extensions. Reconstruis la preuve depuis le sens sémantique, avec des types qui rendent impossibles les confusions de rang, de fenêtre, de bloc, de provenance et de défaut que l'audit vient de révéler. Les objets existants sont des composants candidats. La correspondance parfaite est la condition préalable à toute nouvelle prétention 32/33 ou 33/33. Puis attaque la propriété 33 sur cette architecture correcte et compose immédiatement jusqu'à RH si un producteur nonterminal réel est obtenu.**