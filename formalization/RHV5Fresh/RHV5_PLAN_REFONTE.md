# RHV5Fresh — PLAN DE REFONTE EXÉCUTABLE

## 0. Autorité et but

Ce plan est subordonné, dans cet ordre, à :

```
RHV5_STRATEGIE_SEMANTIQUE.md
→ RHV5_STRATEGIE_MATHEMATIQUE.md
→ RHV5_STRATEGIE_LEAN.md
→ ce plan
→ code
```

Le code compilé ne corrige jamais le maître sémantique. Il mesure uniquement ce qui est
déjà implémenté fidèlement.

Base diagnostiquée : `f38969c4`. Alignement documentaire Opus : `50dd6812`.
Corrections d'autorité et de portée postérieures : voir HEAD.

État acquis à conserver :

```
BUILD = PASS
SORRY = 0
ADMIT = 0
AXIOMS = [propext, Classical.choice, Quot.sound]

S1–S6 = implémentations disponibles
S8 = COMPILED : thm_S8_offMirror_notSamePrime
S9 = COMPILED seulement avec S7 en hypothèse locale
S7 = OPEN
RH_FOUND = FALSE
```

Le théorème `thm_S7_offMirrorSamePrime_iff_riemannHypothesis` est un **diagnostic de
portée**. Sa direction RH→S7 est vacue sous l'absence de OFF ; il ne constitue aucune
preuve de S7 et ne doit pas entrer dans sa dérivation.

## 1. Terminal normatif

La seule contradiction à produire est :

```
S7  OFF structuré → Occ_MZ(z*) = Occ_MZ(z)
S8                → Occ_MZ(z*) ≠ Occ_MZ(z)
                  → False
                  → RH
```

S7 est exactement la collision sur **le même premier**.

Interdits comme substituts :

```
heightGap = 0 vs primeGap > 0
sameHeight → sameOccurrence          (loi globale)
same-rung
q = 1
contact = prime
TowerAddress = primeRank
Invariant I abstrait
nouvelle P...Law
```

## 2. Réduction conceptuelle avant preuve

Cardinalités cibles du chemin terminal :

```
grammaires = 3 : Z, T, M
support algébrique = 1 : ℝ⁺
zero type = 1 : TUpperNonTrivialZetaZero
zero index = 1 : nZeroSourceIndex
mirror constructor/theorem family = 1
Tower per zero = 1 : trueTowerOf
Tower state representation = 1 : towerStateAt z k
Tower addresses <= 2 : stateAddress, countingAddress
contacts = 2 : contactMinusAt, contactPlusAt
axis counting <= 2 : countedPlace, nCellFoundCount
grammatical occurrences = 2 readings:
  Occ_MZ(z)
  fnPrimeAtRank (nZeroSourceIndex z)
Seam = theorem(s) M^Z=M connecting those readings
scientific Passage object = 0
terminal Prop-laws = 0
direct declarations on terminal path <= 80
```

`TZeroPassage` peut rester comme emballage legacy exigé par un ancien théorème, mais il
n'est pas un concept scientifique normatif et ne doit pas apparaître dans la signature du
terminal final.

## 3. PHASE A — audit de réduction, sans déplacement massif

Créer `audits/TERMINAL_REDUCTION.md`.

Pour chaque déclaration candidate :

```
NAME
FILE
SCIENTIFIC_CONCEPT
ROLE = REQUIRED | SUPPORT | LEGACY
CANONICAL_REPLACEMENT
DIRECTLY_USED_BY_S7 = TRUE/FALSE
DIRECTLY_USED_BY_S8 = TRUE/FALSE
CONDITIONAL = TRUE/FALSE
EXTRA_LAW = TRUE/FALSE
```

Auditer en priorité les familles de doublons mesurées :

```
zero 6→1 (+1 coercion canal)
mirror 5→1
zero index 6→1
state 9→1
address 9→2
contacts 11→2
counts 10→2
occurrence 14→2
passage 13→0 scientifique
laws 30→0 terminal
```

Ne faire **aucun git mv massif**. Ne pas déplacer Archive/Bridge/Diagnostics tant que la
nouvelle surface minimale ne compile pas. La réduction commence par les imports et les
usages, pas par l'arborescence historique.

Audit spécifique des adresses : documenter exactement la divergence
`selectedAddress` (floor) versus la convention `ceil - 1`; ne créer aucun bridge pour
les rendre égales.

Critère A : rapport complet, aucun nouveau théorème scientifique, build PASS.

## 4. PHASE B — surface minimale, sans nouveaux wrappers

Créer une entrée minimale, par exemple `RHV5Fresh/Minimal.lean`, qui n'expose que les
identifiants réellement nécessaires :

```
TUpperNonTrivialZetaZero
PZeroMembersConsecutive
nZeroSourceIndex

trueTowerOf
towerStateAt
stateAddress
countingAddress
contactMinusAt
contactPlusAt

rPsiZeroChannel
fnReconstructGrammar
memberMZOccurrence
théorèmes M9 nécessaires

Nat.Prime
Nat.primeCounting
fnPrimeAtRank
fnPrimeSuccessor
nPrimeGap

trueOffMirror
faits exacts nécessaires de fibre/Tour/contacts
```

Ne pas créer `Zero.lean/Tower.lean/Axis.lean/Prime.lean` uniquement pour renommer ou
réexporter les mêmes objets. Une nouvelle façade n'est justifiée que si elle **réduit
mesurablement** les imports et les représentations visibles.

Mesurer :

```
DIRECT_IMPORTS
TRANSITIVE_IMPORTS
DECLARATIONS_VISIBLE_TO_TERMINAL
RHV3_IDENTIFIERS_CONSUMED
```

Critère B : build PASS, cardinalités du §2 respectées dans la nouvelle route.

## 5. PHASE C — audit puis production de S7, et rien d'autre

S7 cible :

```
OFF z
→ mirror z = z*
→ construction OFF/fibre/Tour/contacts/M^Z
→ memberMZOccurrence z* = memberMZOccurrence z
```

### C1 — retrouver la chaîne existante

Chercher exhaustivement les familles :

```
Fibre
Mirror
Collision
CentralPrime
MemberOccurrence
MZOccurrence
CanonicalAnchor
Contact
Cell
T1/T2
OffMirrorCollision
OffMirrorChebyshevChannel
HeightEvent
M9Port
```

Pour chaque théorème candidat :

```
THEOREM
FILE
INPUTS
OUTPUT
USES_MIRROR
USES_FIBRE
USES_TOWER
USES_CONTACTS
USES_MZ
USES_BETA_OR_PHASE
USES_ANALYTIC_ZERO_TERM
CONDITIONAL
EXTRA_LAW
USES_RH
```

`USES_BETA_OR_PHASE` et `USES_ANALYTIC_ZERO_TERM` sont des **informations d'audit**,
pas des critères d'acceptation. Ne pas éliminer un lemme parce qu'il est
`BETA_SENSITIVE = FALSE`. Le seul critère est sa place réelle dans la dérivation
sémantique S6→S7 et l'absence de prémisse interdite.

### C2 — distinguer les collisions

Ne jamais confondre :

```
même hauteur
même nœud de hauteur
même countedPlace
même contact/cellule
même anchor
même memberMZOccurrence
```

Pour chaque ancienne `Collision` ou `Nullity`, écrire l'égalité exacte qu'elle affirme.

### C3 — composer S7

Préférer une composition directe de théorèmes existants. Si un retypage est nécessaire,
sa preuve doit être une composition/réécriture transparente et ne contenir aucune nouvelle
loi scientifique.

Signature conceptuelle cible :

```
theorem off_mirror_same_MZ_occurrence
    (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    memberMZOccurrence (mirror z hOff) = memberMZOccurrence z := by
  ...
```

Le constructeur exact de miroir doit être celui retenu après A.

Si C ne ferme pas, rapporter uniquement :

```
FILE
THEOREM
GOAL
AVAILABLE_FACTS
MISSING_INTERFACE
ARCHITECTURAL_LAYER
```

et continuer la réduction/composition dans cette couche. Ne créer aucune prémisse.

## 6. PHASE D — consommer S8 existante

Ne pas réimplémenter S8.

Réutiliser :

```
thm_S8_offMirror_notSamePrime
```

Vérifier seulement que le miroir et l'occurrence sont exactement ceux de S7. Si le
théorème existant utilise un existential mirror différent du constructeur canonique de C,
prouver l'identité à partir de la définition/symétrie existante ou reformuler S8
directement par `thm_M9_memberOccurrence_injective` sur **le même z***. Ne créer aucun
bridge scientifique.

## 7. PHASE E — terminal

Une fois S7 et S8 sur les mêmes objets :

```
have hSame : memberMZOccurrence zStar = memberMZOccurrence z := ...
have hNe   : memberMZOccurrence zStar ≠ memberMZOccurrence z := ...
exact hNe hSame
```

Puis universaliser vers `RiemannHypothesis` avec le théorème existant.

La signature finale ne contient aucune loi, aucun invariant abstrait, aucun passage
historique, aucun paramètre scientifique supplémentaire.

## 8. PHASE F — nettoyage après fermeture seulement

Seulement après compilation de C–E :

1. supprimer les imports legacy de la route terminale ;
2. éventuellement déplacer les modules réellement hors route vers Archive ;
3. supprimer les wrappers sans usage ;
4. réduire les exports ;
5. mettre à jour les trois maîtres avec les **statuts**, jamais avec un sens dérivé du code.

Ne jamais risquer le build par un déplacement massif avant la fermeture.

## 9. Contrôles à chaque phase

```
lake build
sorry = 0
admit = 0
#print axioms = [propext, Classical.choice, Quot.sound]
NEW_PREMISE = 0
NEW_PROP_LAW = 0
```

Rapport :

```
HEAD =
PHASE =
BUILD =
FILES_CHANGED =
LINES_ADDED =
LINES_REMOVED =

DIRECT_IMPORTS =
TRANSITIVE_IMPORTS =
DECLARATIONS_ON_TERMINAL_PATH =

ZERO_TYPES =
MIRROR_REPRESENTATIONS =
ZERO_INDICES =
TOWER_STATE_REPRESENTATIONS =
ADDRESS_FUNCTIONS =
CONTACT_FUNCTIONS =
COUNT_FUNCTIONS =
OCCURRENCE_REPRESENTATIONS =
PASSAGE_TYPES_ON_TERMINAL =
LAWS_ON_TERMINAL =

S7_OFF_SAME_PRIME =
S8_NOT_SAME_PRIME =
TERMINAL_FALSE =
RH_FOUND =
```

`RH_FOUND=TRUE` seulement si un terme inconditionnel de type `RiemannHypothesis`
compile avec les axiomes autorisés.

## 10. Interdictions

Aucune nouvelle prémisse ; aucun axiome ; aucun `sorry`/`admit` ; aucun nouveau
`P...Law` ; aucune hypothèse équivalente à RH ; aucun résultat désiré placé dans un champ
de structure ; aucun contact défini comme premier ; aucune adresse définie comme rang ;
aucune loi globale `sameHeight→sameOccurrence` ; aucun `same-rung` ; aucun `q=1` ;
aucune comparaison interdite phase/portée/`π/T` ; aucune conclusion « réfuté » tirée
d'un échec Lean.

La refonte sert à rendre visible et à compiler **S7 SAME PRIME**, pas à inventer une
quatrième route.
