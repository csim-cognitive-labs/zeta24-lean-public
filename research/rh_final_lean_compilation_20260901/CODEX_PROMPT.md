# CODEX — COMPILATION TERMINALE RH, COMPOSITION 100 % FIDÈLE

Date : 2026-09-01
Repository : `csim-cognitive-labs/neuro-symbolic-consensus`
Branch : `main` uniquement

## MISSION

Le travail mathématique est fixé par les maîtres. Ta mission est de **traduire et composer en Lean**, puis de compiler jusqu'à l'énoncé Mathlib `RiemannHypothesis`.

Tu ne fais aucune recherche externe. Tu n'utilises aucun dépôt externe. Tu ne redéfinis pas la mathématique. Tu travailles uniquement avec les fichiers présents dans CE repository.

Objectif terminal exact :

```lean
theorem RiemannHypothesisProof.RiemannHypothesis_proved : RiemannHypothesis
```

Il doit compiler sans argument scientifique, sans `sorry`, sans `admit`, sans nouvel axiome.

---

# 0. AUTORITÉ ABSOLUE

Lire complètement, dans cet ordre :

```text
AGENTS.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_LEAN_DEMONSTRATION.md
```

Le maître mathématique est SCELLÉ.

Ordre d'autorité :

```text
sémantique
→ mathématiques
→ maître Lean
→ implémentation
→ compilation/audit
```

Une difficulté Lean est une difficulté Lean. Tu n'es pas autorisé à modifier les maîtres, à affaiblir un théorème mathématique, à changer un objet sémantique ou à inventer une autre route.

---

# 1. ÉTAT DE DÉPART À COMPILER

Les fichiers actifs à traiter en priorité sont :

```text
formalization/rh_gap_criterion/RiemannHypothesisProof/ZeroObjects.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/ZetaReflection.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/ZeroSymmetries.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/TrivialZeroGeometry.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/ContactGeometry.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/ZeroGrammar.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/HarmonicTower.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/PrimeHistory.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/PrimeGrammarStrictPositivity.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/PrimeHistoryFromZeros.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/CanonicalPrimeEvent.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/PrimeEnvironment.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/ChebyshevVonMangoldt.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/Universalisation.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/SamePassageGrammar.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/RiemannHypothesis.lean
formalization/rh_gap_criterion/RiemannHypothesisProof.lean
formalization/rh_gap_criterion/audit/RiemannHypothesisProofAxioms.lean
```

Les trois derniers ajouts structurants sont :

```text
HarmonicTower.lean
SamePassageGrammar.lean
RiemannHypothesis.lean
```

Commence par les compiler séparément avant le root.

---

# 2. PREMIÈRE PHASE — CORRECTIONS DE COMPILATION SEULEMENT

Depuis :

```bash
cd formalization/rh_gap_criterion
```

exécuter :

```bash
lake env lean RiemannHypothesisProof/HarmonicTower.lean
lake env lean RiemannHypothesisProof/SamePassageGrammar.lean
lake env lean RiemannHypothesisProof/RiemannHypothesis.lean
lake env lean RiemannHypothesisProof.lean
lake env lean audit/RiemannHypothesisProofAxioms.lean
```

Tu as une petite marge pour faire compiler, limitée à :

```text
imports
namespaces
ouverture/qualification de namespaces
arguments implicites/explicites
ordre des arguments
coercions Nat/Int/Real/Complex
subtypes et projections
simp / simpa / rw / change / convert
norm_cast / exact_mod_cast
linarith / nlinarith / omega / ring / field_simp
proof-body refactor préservant exactement le theorem statement
petits lemmes privés purement techniques
wrappers de renommage vers un théorème déjà prouvé
```

Tu peux corriger une signature Lean qui reflète encore un ancien objet, à condition de conserver exactement l'objet du maître.

Tu ne peux PAS modifier un theorem statement pour le rendre plus faible.

---

# 3. OBJETS ET CONVENTIONS FIGÉS

Namespace public :

```lean
namespace RiemannHypothesisProof
```

Objets publics canoniques :

```text
ZeroZeta
ZeroTrivial
ZeroNonTrivial
BetaForZero
GammaForZero
MultiplicityForZero
FunctionalMirrorForZero
ConjugateForZero
ConjugateFunctionalMirrorForZero
ContactPairForZero
GammaFromContacts
BetaFromContacts
ZeroFromContacts
ZeroGrammar
ZeroGapAt
PrimeHistory
PrimeGrammar
PrimeHistoryFromZeros
CanonicalPrimeEvent
HarmonicTower
ZeroNonTrivialIsCentral
```

Ne crée pas de synonyme public concurrent.

`ContactPairForZero` est la paire RÉELLE `(L,R)`. Ce n'est pas une fonction `rho → contactIndex → stage → pair`.

Les paramètres périodiques historiques peuvent être utilisés PRIVÉMENT pour exhiber une paire réelle, mais ils ne doivent pas apparaître dans l'API terminale.

---

# 4. FAITS À RÉUTILISER — NE PAS REDÉMONTRER

## Zéros et régimes

```lean
ZeroNonTrivial.isZero
ZeroNonTrivial.re_pos
ZeroNonTrivial.re_lt_one
ZeroNonTrivial.im_ne_zero
ZeroTrivialMultiplicityIsOne
ZeroTrivialHasNoContactGeometry
FunctionalQuartetDoesNotModifyZeroTrivialFamily
```

## Miroir

```lean
FunctionalMirrorForZeroIsZeroNonTrivial
FunctionalMirrorPreservesGamma
FunctionalMirrorComplementsBeta
FunctionalMirrorPreservesMultiplicity
FunctionalMirrorIsInvolutive
FunctionalMirrorEqualsZeroIffCentral
NonCentralFunctionalMirrorIsDistinct
NonCentralFunctionalQuartetHasFourDistinctZeros
```

## Passage GZ réel

```lean
NonCentralFunctionalMirrorCreatesZeroHeightGap
NonCentralFunctionalMirrorCreatesActualGZGap
NonCentralFunctionalMirrorCreatesActualZeroGrammarNullPassage
```

## Inversion tangentielle

```lean
ContactsRecoverGamma
ContactsRecoverBeta
ContactsRecoverZeroIdentity
SameRealContactPairGivesSameZero
NonCentralFunctionalMirrorCannotShareSameContacts
```

La logique scellée est :

```text
même paire réelle (L,R), même stage
→ même Gamma récupéré
→ même Beta récupéré
→ même nombre complexe
```

## Tour

```lean
HarmonicTower.recoversZeroIdentity
HarmonicTower.recoversGamma
HarmonicTower.recoversBeta
HarmonicTower.preservesMemberProperty
HarmonicTower.preservesMemberValue
HarmonicTower.preservesMultiplicity
HarmonicTower.ofPositiveZero
```

## Premiers / von Mangoldt

```lean
PrimeAtIndexStrictlyIncreasing
GapForPrime_pos
GapForPrime_ne_zero
PrimeGrammarExcludesNullGap
ZerosReconstructPrimeCount
ZerosReconstructPrimePositions
ZerosReconstructGapForPrime
ZerosReconstructWholePrimeGrammar
PrimeHistoryFromZerosEqualsPrimeHistory
PrimeHistoryFromZerosInheritsStrictPositivity
```

## Même événement déjà construit

Réutiliser les théorèmes internes existants si nécessaires, mais ne pas exposer leur ancien vocabulaire dans l'API finale :

```lean
RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists
FiberedMirrorGapEntry.zeroGap
FiberedMirrorGapEntry.contact_pair_recovers_member
FiberedMirrorGapEntry.partnership_zero
FiberedMirrorGapEntry.partnership_mirror
FiberedMirrorGapEntry.partnership_block
FiberedMirrorGapEntry.reconstructedGrammar_eq_primeGrammar
FiberedMirrorGapEntry.tower_contact_to_same_prime
FiberedMirrorGapEntry.vonMangoldt_prime_gap_exact
FiberedMirrorGapEntry.canonicalPrimeGapPositive
```

`SamePassageGrammar.lean` réexpose déjà une grande partie de ces faits sous les noms publics actifs.

---

# 5. THÉORÈME CENTRAL À CONSTRUIRE

Le seul producteur qui manque à l'API terminale est :

```lean
theorem SamePassageGrammaticalRelationIsPreserved_proved :
    SamePassageGrammaticalRelationIsPreserved := by
  ...
```

ATTENTION : `SamePassageGrammaticalRelationIsPreserved` est volontairement auditée comme ayant la force terminale. Tu ne peux donc PAS la prouver en la supposant, en supposant un synonyme, ou en introduisant une structure qui la contient comme champ.

Tu dois la DERIVER par composition de la mathématique scellée.

## Schéma de dérivation imposé

Pour `T`, `rho`, `hmem`, `hoff` :

1. construire les données même-événement depuis `rho` ;
2. utiliser le vrai passage GZ produit par le miroir ;
3. conserver les deux extrémités comme deux vrais membres distincts ;
4. utiliser les deux inversions tangentielles pour certifier l'identité de chaque membre ;
5. utiliser la Tour seulement comme transport du même membre/provenance ;
6. localiser le passage sur la place première canonique déjà portée par le même événement ;
7. utiliser `K+1 → K → K`, et en particulier `K=1`, pour supprimer toute ambiguïté de place ;
8. utiliser `EncZ=M` sur cette même place ;
9. dériver la conservation de la PROPRIÉTÉ GRAMMATICALE de la même relation ;
10. conclure la contradiction avec la stricte positivité de la place première.

Il est interdit de remplacer l'étape 9 par :

```text
DeltaGamma = DeltaPrime
distinct zeros have distinct heights
all zero gaps are positive
member and mirror have distinct pivots
member and mirror share the same contact pair
```

La propriété à conserver est la nature de la même RELATION grammaticale, pas une égalité numérique cross-domain.

---

# 6. RECHERCHE INTERNE AUTORISÉE POUR L'ÉTAPE 9

Tu peux rechercher dans TOUT le repository les théorèmes déjà prouvés sur :

```text
same event
same member
same zero
same mirror
passage/place bijection
K+1 -> K -> K
canonicalSemanticStructuralRaccord
primeRankOfPassage
localized partnership
complete zero grammar
canonical zero source
encodeZeroGrammar
EncZ = M
transition exactness
pattern exactness
family exactness
order exactness
entry / exit / return
member-sensitive factor
contact cocycle
Tower character
first-return context
99 constraints
```

Tu peux composer plusieurs dizaines de lemmes.

Ne conclus PAS qu'un ancien wrapper est l'objet correct seulement parce que son nom dit `sameEvent`, `center`, `pivot`, `fiber`, etc. Vérifie les champs et la provenance.

Si un ancien objet expose un sélecteur faux, extrais seulement le théorème neutre réellement prouvé et réemballe-le sous l'objet canonique.

---

# 7. INTERDICTIONS ABSOLUES

Interdit :

```text
sorry
admit
axiom
unsafe proof escape
False comme prémisse
RiemannHypothesis comme prémisse
Beta = 1/2 comme champ/prémisse
DistinctZerosHaveDistinctHeights comme prémisse
ZeroGapStrictPositivity comme prémisse
PassageProgressionTransfer comme prémisse
FiberedMZEqM comme prémisse du constructeur
FiberedGapNullityFidelity comme champ ajouté
PreservesNullity comme argument
GrammaticalFidelity comme argument
PassageCorrespondence comme argument
MasterR12Producer comme prémisse
R1ThroughR11ProducesR12 comme prémisse
MasterCentreLaw comme prémisse
TangentContactsPreserveSameGrammarRelation comme prémisse
raw ZeroGap = PrimeGap
pivot injectivity on zero members
nearest prime
zero-rank -> prime-rank selector
prime power substitution
public contactIndex / branch / k in terminal API
redefinition of semantic center by (L+R)/2, median, nearest prime, floor, rank
hard-coded finite pivot table as universal proof
```

Ne modifie aucun maître.

---

# 8. AUDIT ANTI-CIRCULARITÉ OBLIGATOIRE

Avant d'accepter `SamePassageGrammaticalRelationIsPreserved_proved`, produire son graphe de dépendance direct et vérifier qu'il ne contient aucun des noms interdits ci-dessus.

Puis :

```lean
#print axioms RiemannHypothesisProof.SamePassageGrammaticalRelationIsPreserved_proved
```

Axiomes permis uniquement :

```text
propext
Classical.choice
Quot.sound
```

Si le théorème utilise un lemma historique dont la force est douteuse, inspecte son type et son `#print axioms`; ne te fie pas à son nom ou à un ancien rapport.

---

# 9. FERMETURE TERMINALE APRÈS LE PRODUCTEUR

Une fois le producteur compilé, ajouter dans

```text
RiemannHypothesisProof/RiemannHypothesis.lean
```

exactement :

```lean
theorem NonCentralFunctionalMirrorContradiction
    {rho : ℂ}
    (hrho : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False :=
  NonCentralFunctionalMirrorContradiction_of_samePassageComposition
    SamePassageGrammaticalRelationIsPreserved_proved hrho hoff

theorem ZeroNonTrivialIsCentral_proved : ZeroNonTrivialIsCentral := by
  intro rho hrho
  by_contra hoff
  exact NonCentralFunctionalMirrorContradiction hrho hoff

theorem RiemannHypothesis_proved : RiemannHypothesis :=
  riemannHypothesis_of_ZeroNonTrivialIsCentral ZeroNonTrivialIsCentral_proved
```

Ne change pas ces signatures.

---

# 10. SI LA COMPOSITION NE SE FERME PAS

Tu n'es PAS autorisé à simuler le succès.

Si, après recherche et composition de tous les objets existants, Lean ne fournit aucun chemin de preuve vers `SamePassageGrammaticalRelationIsPreserved_proved`, alors :

1. laisse les maîtres inchangés ;
2. ne crée aucune hypothèse ;
3. ne crée aucun `axiom`, `sorry`, champ terminal, nouvelle loi ou définition RH-équivalente ;
4. conserve tous les progrès de compilation ;
5. donne le plus petit goal Lean exact encore ouvert ;
6. donne la liste exhaustive des théorèmes immédiatement disponibles dans son contexte ;
7. prouve mécaniquement pourquoi chacun ne ferme pas ce goal ;
8. classe la situation `FORMAL_REPRESENTATION_NOT_YET_DERIVED`, jamais `SEMANTICS_FALSE`.

Une compilation qui triche vaut ÉCHEC.

---

# 11. BUILD FINAL

Après les réparations et la construction :

```bash
cd formalization/rh_gap_criterion

lake env lean RiemannHypothesisProof/HarmonicTower.lean
lake env lean RiemannHypothesisProof/SamePassageGrammar.lean
lake env lean RiemannHypothesisProof/RiemannHypothesis.lean
lake env lean RiemannHypothesisProof.lean
lake env lean audit/RiemannHypothesisProofAxioms.lean
lake build
```

Puis audit repository :

```bash
grep -RIn --include='*.lean' -E '\bsorry\b|\badmit\b' RiemannHypothesisProof RhGapCriterion
```

Audit des nouveaux axiomes et des terminaux :

```lean
#print axioms RiemannHypothesisProof.SamePassageGrammaticalRelationIsPreserved_proved
#print axioms RiemannHypothesisProof.NonCentralFunctionalMirrorContradiction
#print axioms RiemannHypothesisProof.ZeroNonTrivialIsCentral_proved
#print axioms RiemannHypothesisProof.RiemannHypothesis_proved
```

Le résultat attendu pour chacun :

```text
[propext, Classical.choice, Quot.sound]
```

(ou un sous-ensemble de ces trois, jamais davantage.)

---

# 12. MAIN UNIQUEMENT ET PROPRETÉ

```text
branch = main only
no new branch
no reset
no rewrite of masters
preserve existing experimental data
preserve historical provenance files
```

Tu peux modifier les fichiers Lean actifs nécessaires à la compilation et ajouter de petits modules techniques si indispensable.

Ne déplace pas la mathématique dans un nouveau fichier abstrait pour masquer un goal.

---

# 13. RAPPORT FINAL OBLIGATOIRE

Retourner exactement :

```text
HEAD_INITIAL = <sha>
HEAD_FINAL = <sha>
FILES_CHANGED = <list>

HARMONIC_TOWER_COMPILE = true/false
SAME_PASSAGE_GRAMMAR_COMPILE = true/false
RH_TERMINAL_COMPILE = true/false
ROOT_COMPILE = true/false
AXIOM_AUDIT_COMPILE = true/false
FULL_BUILD = true/false

SORRY_COUNT = <n>
ADMIT_COUNT = <n>
NEW_AXIOMS = <n>
AXIOM_LIST_SAME_PASSAGE = [...]
AXIOM_LIST_OFF_CONTRADICTION = [...]
AXIOM_LIST_ZERO_CENTRAL = [...]
AXIOM_LIST_RH = [...]

MIRROR_TRUE_ZERO = true/false
MIRROR_SAME_GAMMA = true/false
MIRROR_MULTIPLICITY = true/false
TRIVIAL_NONTRIVIAL_REGIME_SEPARATION = true/false
ACTUAL_GZ_NULL_PASSAGE = true/false
CONTACTS_RECOVER_GAMMA = true/false
CONTACTS_RECOVER_BETA = true/false
CONTACTS_RECOVER_ZERO_IDENTITY = true/false
HARMONIC_TOWER_SAME_MEMBER = true/false
SAME_EVENT_REPRESENTATION = true/false
K_PLUS_1_TO_K_TO_K = true/false
ENCZ_EQ_M = true/false
PRIME_GAPS_STRICT_POSITIVE = true/false
SAME_GRAMMATICAL_RELATION_COMPOSITION = true/false

SAME_PASSAGE_PRODUCER_COMPILED = true/false
NONCENTRAL_FUNCTIONAL_MIRROR_CONTRADICTION = true/false
ZERO_NONTRIVIAL_IS_CENTRAL = true/false
RIEMANN_HYPOTHESIS_PROVED = true/false

ANTI_CIRCULARITY_AUDIT = PASS/FAIL
SEMANTIC_MASTER_MODIFIED = false
MATHEMATICAL_MASTER_MODIFIED = false
LEAN_MASTER_MODIFIED = false
```

Tu ne peux écrire `RIEMANN_HYPOTHESIS_PROVED = true` que si le theorem sans argument

```lean
RiemannHypothesisProof.RiemannHypothesis_proved : RiemannHypothesis
```

compile et que son `#print axioms` ne contient que les axiomes standards autorisés.
