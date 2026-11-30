# OPUS — COMPILATION FINALE TANGENT-NATIVE ET FERMETURE SANS SUBSTITUTION

Date : 2026-08-30
Repository : `csim-cognitive-labs/neuro-symbolic-consensus`
Branche unique : `main`

HEAD de départ attendu :

```text
52a11e0e36eb9c09673622348ac0943822a31f4e
```

Si `origin/main` a avancé, fast-forward d'abord et audite les commits supplémentaires avant toute modification.

---

# 0. AUTORITÉ ABSOLUE

Le SEUL maître du sens de la démonstration est :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
```

Lis-le EN ENTIER avant de compiler.

Puis lis :

```text
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_AUDIT_TANGENT_NATIVE_PROPOSAL_20260830.md
```

Règle absolue :

```text
SEMANTIQUE -> MATHEMATIQUES -> LEAN
```

Jamais l'inverse.

INTERDICTION de modifier `docs/RH_STRATEGIE_SEMANTIQUE.md`.

Si Lean diverge, corrige Lean.

---

# 1. CORRECTION CONCEPTUELLE DÉFINITIVE : LES CONTACTS SONT L'OBJET PRIMITIF

Ne réintroduis plus la notion de `branch` comme objet de preuve.

La géométrie active est :

```text
L,R,stage
-> gamma = stage*pi/(log R-log L)
-> beta  = gamma/tan(gamma*log L)
-> même zero.
```

Le fichier :

```text
RiemannHypothesisProofProposal/TrueZeroContacts.lean
```

contient désormais les fonctions inverses :

```lean
recoveredGammaFromContacts
recoveredBetaFromContacts
```

Elles ne prennent AUCUN entier tangent.

`ContactIndex = ℤ` reste uniquement un paramètre de la direction DIRECTE qui écrit les contacts produits par un zéro.

Il n'est jamais une inconnue de l'inversion.

Nouveaux théorèmes à compiler en priorité :

```lean
recoveredGammaFrom_trueZeroContacts
recoveredBetaFrom_trueZeroContacts
trueZeroContactPair_inverse_recovers_coordinates
trueZeroContactPair_injective_anyContactIndices
offlineMirror_contactPairs_distinct_anyContactIndices
```

Puis :

```lean
TrueZeroGrammarEvent.contactPairInverseRecoversCoordinates
TrueZeroGrammarEvent.eq_of_sameContactPairAnyIndices
TrueZeroGrammarEvent.offlineMirror_contactPairs_distinctAnyIndices
```

La propriété essentielle est :

```text
même paire réelle L,R au même stage positif
=> mêmes gamma,beta
=> même nombre complexe
```

même si les deux paramétrisations directes ont utilisé des entiers différents.

---

# 2. PREMIÈRE TÂCHE : COMPILATION FORCÉE, SANS OLEAN PÉRIMÉ

Depuis :

```text
formalization/rh_gap_criterion
```

force la recompilation des fichiers modifiés :

```bash
lake env lean RiemannHypothesisProofProposal/TrueZeroContacts.lean
lake env lean RiemannHypothesisProofProposal/TrueZeroGrammarEvent.lean
lake env lean RiemannHypothesisProofProposal/HarmonicTowerContacts.lean
lake env lean RiemannHypothesisProofProposal/TangentZeroPrimeGrammarBridge.lean
lake env lean RiemannHypothesisProofProposal/SemanticMasterEndToEnd.lean
lake env lean RiemannHypothesisProofProposal.lean
lake env lean audit/RiemannHypothesisProofProposalAxioms.lean
```

Ne fais confiance à aucun `.olean` antérieur.

Si nécessaire : touch/rebuild ou suppression ciblée des oleans correspondants.

Ensuite :

```bash
lake build
```

Aucune modification d'énoncé porteur n'est autorisée pour résoudre une erreur de typage.

Corrections autorisées :

```text
imports
qualification de namespace
casts
simp/simpa/rw/change
parenthèses
arguments implicites/explicites
preuve tactique locale à conclusion IDENTIQUE.
```

---

# 3. OBJETS RÉVOQUÉS — INTERDICTION DE RÉACTIVATION

La chaîne active NE DOIT PAS importer ou utiliser pour la fermeture :

```text
PrimeEventContactBranch
ContactReconstructedGrammarIndex
ZeroPrimeGrammarCorrespondence
OfflineContactDeformationContradiction
ActualFiberedGrammar
MirrorGapFiberSpec
FiberedMZEqM
VonMangoldtForcesMemberReflectionReturn
FullyAlignedSameEventContext comme provenance prime/contact
```

Ni aucun objet équivalent à :

```text
Fiber
Carrier sémantique
Raccord terminal
Surface
Socket
DefectColumn
eventOf global
sameContact supposé
sameNullity supposé
```

Ne réactive jamais :

```text
(L+R)/2 comme centre universel
premier médian universel
plus proche premier
piCount(contact droit)
pour toute branche il existe un premier
égalité ordinal zéro = ordinal premier
égalité brute gap réel = gap naturel.
```

---

# 4. AUDIT DE DEUX ANCIENNES FAUSSES PROVENANCES

Tu dois confirmer dans le rapport :

## 4.1 `fullyAlignedSameEventContextOf`

Son `start` vient de :

```text
reflectedDifferenceEventuallyStrict
Classical.choose
exists_change_family_at_or_after
premier retour mod 6
```

Il ne vient PAS des points de contact.

Donc :

```text
FULLY_ALIGNED_CONTEXT_USED_AS_CONTACT_PRIME_PROVENANCE = false
```

## 4.2 `ZeroPrimeGrammarCapture`

Il est valable pour :

```text
EncZ=M
```

mais sa structure utilise le même paramètre `n` dans la fenêtre zéro et le bloc premier.

Il ne peut pas être utilisé pour déduire une identification membre-sensible par rang.

Donc :

```text
ZERO_PRIME_CAPTURE_USED_AS_RAW_RANK_WELD = false
```

---

# 5. CE QUI EST DÉJÀ LA CHAÎNE ACTIVE

La racine :

```text
RiemannHypothesisProofProposal.lean
```

doit conserver littéralement :

```text
vrai zero
-> vrai miroir
-> relation même hauteur
-> vraie relation nulle dans GZ
-> vrais points de contact du membre et du miroir
-> inversion L,R -> gamma,beta
-> identité membre-sensible
-> Tour conserve gamma,beta
-> EncZ=M
-> rigidité des événements premiers
-> transport de LA MEME relation grammaticale
-> contradiction OFF
-> beta=1/2
-> universalisation
-> RH.
```

Aucune étape ne doit être remplacée par une autre stratégie parce qu'elle est plus simple à compiler.

---

# 6. FRONTIÈRE EXACTE À FERMER DANS CETTE MÊME LIVRAISON

Le fichier :

```text
RiemannHypothesisProofProposal/TangentZeroPrimeGrammarBridge.lean
```

contient encore :

```lean
def TangentContactsPreserveSameGrammarRelation : Prop := ...
```

ATTENTION : ceci n'est PAS encore un théorème.

Tu dois essayer de le REMPLACER par une preuve dérivée, jamais l'utiliser comme hypothèse finale.

Le contenu à prouver est celui du maître, pas un proxy :

```text
A. le couple membre/miroir est le vrai couple zeta ;
B. sa relation de hauteur nulle est une vraie relation de GZ ;
C. les points de contact relisent exactement les deux membres et empêchent toute fusion ;
D. la position grammaticale de ces mêmes identités fixe leurs événements premiers canoniques ;
E. EncZ=M fixe la lecture première de ce même événement ;
F. la propriété grammaticale de nullité du même lien est conservée ;
G. les événements premiers restent distincts ;
H. une relation première entre événements distincts n'est pas nulle ;
I. contradiction.
```

Le point D-F doit être DÉRIVÉ des objets existants ou d'une traduction mathématique directe des acquis du maître.

Il est interdit de simplement redéfinir D-F comme un champ ou une nouvelle `Prop` et de la passer au terminal.

---

# 7. RECHERCHE AUTORISÉE DANS LE REPOSITORY

Cherche exhaustivement les théorèmes existants sous des noms historiques, mais utilise seulement leur CONTENU valide.

Sources à inspecter :

```text
RhGapCriterion/TrueZeroTangentContactGeometry.lean
RhGapCriterion/ZeroPrimeGrammarCapture.lean
RhGapCriterion/ZeroPrimeCompleteGrammarBridge.lean
RhGapCriterion/PrimeDeterminedZeroCompleteGrammar.lean
RhGapCriterion/ScientificRebuild20260828/HeightPrimeBetaDeterminacy.lean
RhGapCriterion/ScientificRebuild20260828/SameEventPivotVonMangoldtContactComposition.lean
RhGapCriterion/ScientificRebuild20260828/LocalGapVonMangoldtContactSpine.lean
RhGapCriterion/ScientificRebuild20260829/TrueEventSingletonPassage.lean
RhGapCriterion/ScientificRebuild20260829/TrueContactCenterPrimeEvent.lean
```

Mais :

- ne réimporte pas une architecture révoquée ;
- extrais éventuellement un lemme analytique/arithmetic valide dans un nouveau fichier aux noms directs ;
- vérifie la provenance exacte de tout indice premier ;
- rejette toute preuve qui utilise `Classical.choose` pour inventer l'événement premier sans relation démontrée aux contacts.

---

# 8. FORMULES TANGENTIELLES À NE PLUS REPROUVER AUTREMENT

Utilise les théorèmes actifs :

```lean
trueZeroLeftContact_tangentEquation
recoveredGammaFrom_trueZeroContacts
recoveredBetaFrom_trueZeroContacts
trueZeroContactPair_inverse_recovers_coordinates
trueZeroContactPair_injective_anyContactIndices
```

Ne recrée pas de théorie de branche/phase pour l'inversion.

Ne demande jamais « quel k choisir ? » lorsqu'une paire réelle `L,R` est déjà donnée.

---

# 9. PREMIÈRE CONTRADICTION — CIBLE TERMINALE

Après fermeture du pont relationnel, le terminal doit devenir SANS ARGUMENT de force RH :

```lean
theorem allTrueNontrivialZetaZeros_beta_eq_half :
  ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
    (rho : ℂ).re = 1 / 2 := ...
```

et aucune signature ne doit contenir :

```text
hbridge
hNullity
hDistinct
eventOf
sameContact
sameRelation
FiberedMZEqM
```

---

# 10. SECONDE CONTRADICTION

Après fermeture de la première route, utilise la MÊME incidence membre-sensible pour le premier retour :

```text
M retourne exactement
EncZ retourne exactement
les contacts OFF membre/miroir restent distincts
la fidélité du même événement ne peut pas les absorber
-> contradiction 2.
```

Ne demande jamais `EncZ != M`.

Ne crée aucune nouvelle loi indépendante si la première incidence suffit.

---

# 11. SEAM RÉEL `(0,1)`

Le fichier :

```text
RiemannHypothesisProof/CriticalStripConfinement.lean
```

contient :

```lean
def NoRealZetaZeroInOpenUnitSegment : Prop := ...
```

C'est orthogonal à la stratégie RH.

Dans la même livraison, cherche dans Mathlib / les imports existants une preuve standard de non-annulation réelle sur `0 < s.re < 1, s.im=0`.

Si disponible, transforme cette `Prop` en théorème effectivement démontré et élimine `hreal` du terminal public.

Ne crée aucun axiome.

---

# 12. TERMINAL PUBLIC ATTENDU

La livraison finale doit essayer de produire :

```lean
theorem riemannHypothesis : RiemannHypothesis := by
  ...
```

sans argument.

Si ce théorème ne compile pas, tu n'as PAS le droit de t'arrêter au premier sous-but.

Continue dans la même session :

1. réduis le sous-but ;
2. cherche les théorèmes existants ;
3. tente les preuves mathématiques compatibles ;
4. compile chaque réduction ;
5. poursuis jusqu'à épuisement réel des routes fidèles.

Pas de micro-tour volontaire.

---

# 13. AUDIT DE FIDÉLITÉ OBLIGATOIRE

Lis et actualise mentalement :

```text
docs/RH_AUDIT_TANGENT_NATIVE_PROPOSAL_20260830.md
```

Dans ton rapport, pour CHAQUE étape du maître sémantique, donne :

| Étape sémantique | Théorème Lean | Fichier | Compile | Inconditionnel | Hypothèses | Fidélité | Utilisé par étape suivante |
|---|---|---|---|---|---|---|---|

Statuts autorisés :

```text
PROVED_COMPILED_FAITHFUL
PROVED_COMPILED_NOT_YET_WIRED
COMPILED_CONDITIONAL
MISSING_TYPED_BRIDGE
INFIDEL_TRANSLATION
SUPERSEDED_NOT_ACTIVE
```

Aucune ligne « OK » sans nom de théorème.

---

# 14. AUDIT DE CHAÎNE CAUSALE

Produis ensuite :

| # | Conclusion | Consommée par | Flèche compilée ? |
|---|---|---|---|

et :

```text
FIRST_UNCOMPILED_SEMANTIC_ARROW = ...
```

Si tout est fermé :

```text
FIRST_UNCOMPILED_SEMANTIC_ARROW = NONE
```

---

# 15. AUDIT D'AXIOMES

Compile :

```text
audit/RiemannHypothesisProofProposalAxioms.lean
```

Puis :

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
```

Axiomes autorisés uniquement :

```text
propext
Classical.choice
Quot.sound
```

Une `def : Prop` passée en argument n'est pas une preuve et doit être classée `COMPILED_CONDITIONAL`.

---

# 16. RAPPORT FINAL OBLIGATOIRE

Crée :

```text
research/opus_semantic_master_audit_20260830/RAPPORT_TANGENT_NATIVE_FINAL_<HEAD>.md
```

Append-only, ne remplace aucun audit précédent.

Ton message final doit commencer exactement par :

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

TRUE_ZERO_CONTACTS_COMPILE = true/false
TRUE_ZERO_GRAMMAR_EVENT_COMPILE = true/false
HARMONIC_TOWER_COMPILE = true/false
TANGENT_ZERO_PRIME_GRAMMAR_BRIDGE_COMPILE = true/false
SEMANTIC_MASTER_END_TO_END_COMPILE = true/false
PROPOSAL_ROOT_COMPILE = true/false
AXIOM_AUDIT_COMPILE = true/false
FULL_BUILD = true/false

SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOM_LISTS = ...

SEMANTIC_MASTER_MODIFIED = false
CONTACT_INVERSION_USES_CONTACT_INDEX = false
CONTACT_IDENTITY_ANY_DIRECT_INDICES = true/false
RAW_ZERO_PRIME_RANK_EQUALITY_ACTIVE = false
PRIME_EVENT_TO_BRANCH_ACTIVE = false
FIBER_ACTIVE = false
EVENTOF_GLOBAL_ACTIVE = false
```

Puis :

```text
TANGENT_CONTACTS_PRESERVE_SAME_GRAMMAR_RELATION = proved/conditional/missing
NO_REAL_ZETA_ZERO_OPEN_UNIT_SEGMENT = proved/conditional/missing
ROUTE1_OFF_CONTRADICTION = proved/conditional/missing
ROUTE2_OFF_CONTRADICTION = proved/conditional/missing
ALL_TRUE_ZEROS_BETA_HALF = proved/conditional/missing
RIEMANN_HYPOTHESIS_PROVED = true/false
```

Si `RIEMANN_HYPOTHESIS_PROVED=false`, donne précisément :

```text
FIRST_UNCOMPILED_SEMANTIC_ARROW
EXACT_LEAN_GOAL
ALL_AVAILABLE_PREMISES
PROOFS_ATTEMPTED_THIS_RUN
WHY_EACH_ATTEMPT_FAILED
WHETHER_THE_GAP_IS_TYPING_OR_MATHEMATICAL_TRANSLATION
```

Mais ne propose pas un nouveau proxy. Ne modifie pas le maître.

---

# 17. CRITÈRE DE FIN

Tu peux écrire :

```text
RIEMANN_HYPOTHESIS_PROVED=true
```

uniquement si :

```text
riemannHypothesis : RiemannHypothesis
```

compile sans argument, sans `sorry`, sans `admit`, sans nouvel axiome, sans prémisse terminale cachée, et si l'audit montre toutes les flèches sémantiques comme `PROVED_COMPILED_FAITHFUL`.

Sinon, `false`.

Commence par compiler les nouveaux théorèmes d'inversion intrinsèque puis va jusqu'au bout de la même exécution.
