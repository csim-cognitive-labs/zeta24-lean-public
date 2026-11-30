# SONNET — REFINER LE SI EXISTANT AVEC L'OBJET DU 19 AOÛT, SANS OUVRIR AUCUNE ROUTE

## 0. Mission unique

Modifier EN PLACE le SI actif existant. Ne créer aucun nouveau palier, aucun nouvel objet, aucune nouvelle propriété scientifique et aucune nouvelle branche.

Autorité obligatoire :

```text
research/progressive_fibered_placeholder_refinement_20260828/FINAL_SINGLE_SI_AUTHORITY.md
```

Invariants :

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
ACTIVE_SI_OBJECT_COUNT = 1
TDD_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
PROPERTIES_TO_FIND = 0
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_OBJECT_TO_SEARCH = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_CONSTRAINT_TO_SEARCH = 0
```

Le SI de référence reste l'objet actuellement implémenté par :

```lean
FiberedFirstReturnClosureP3At X
FirstReturnMemberSensitiveFidelityP3
```

Le nom historique `P3` ne signifie PAS qu'un P4 doit exister. Il s'agit seulement du nom actuel du SI compilé.

---

## 1. Baseline

Travailler sur `main` uniquement.

Lire :

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3TDD.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27EFiberedPartnershipTDD.lean
```

Baseline de preuve à préserver :

```text
P3_IMPLEMENTATION_SHA = b89319270d5922f05a41f9e622a10a81dceb78fd
P3_DOCUMENTATION_SHA = 32c1fab764c9070443079e77f277007f045a13d1
LEAN_VERSION = 4.31.0
MATHLIB_VERSION = v4.31.0
```

Avant tout changement, compiler les modules actuels P0/P1/P2/P3 et le TDD P3. Si le replay échoue, STOP sans contourner.

---

## 2. Remplacement exact dans le SI

Dans :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3.lean
```

conserver le même type `FiberedFirstReturnClosureP3At X` et le même premier champ :

```lean
p2 : FiberedFirstReturnClosureP2At X
```

SUPPRIMER les champs ad hoc non terminaux actuellement ajoutés après `p2` :

```text
directCarrierSameZero
reflectedCarrierSameMirror
directFiberSameMember
reflectedFiberSameMirror
sameHeight
radialDefectSameZero
mirrorRadialOpposite
operatorRadialSameBlock
radialRecovery
harmonicTowerSameZero
```

Les remplacer par UN SEUL champ :

```lean
refinedProperties : RhGap.FiberedPartnershipTDDMinusFidelity X.partnership
```

Ce champ EST le paquet raffiné des 32 caractéristiques non terminales du même partenariat défini le 19 août.

Il est interdit d'ajouter un autre champ scientifique.

---

## 3. Construction du SI raffiné

`P3_of_P2` doit rester sans prémisse scientifique supplémentaire et devenir conceptuellement :

```lean
theorem P3_of_P2
    (H : FirstReturnMemberSensitiveFidelityP2) :
    FirstReturnMemberSensitiveFidelityP3 := by
  intro T X
  exact {
    p2 := H T X
    refinedProperties := RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership
  }
```

Adapter seulement les namespaces exacts nécessaires.

Aucune construction parallèle.
Aucun wrapper de type nouveau.
Aucun champ 33.

---

## 4. Le seul terminal reste inchangé

Le SI ne possède toujours AUCUN champ `returnEq` propre.

L'unique hypothèse terminale reste littéralement :

```lean
h.p2.p1.returnEq
```

La contradiction locale doit rester exactement :

```lean
theorem FullyAlignedSameEventContext.contradiction_of_P3
    (h : FiberedFirstReturnClosureP3At X) : False :=
  X.liftedMemberDoesNotReturn h.p2.p1.returnEq
```

Pas de `convert`.
Pas de propriété équivalente substituée.
Pas de `orientedFidelitySurface`.

---

## 5. TDD unique : modifier l'existant, ne pas en créer un autre

Modifier EN PLACE :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3TDD.lean
```

Ne créer aucun nouveau fichier TDD.

Le TDD doit exercer directement `h.refinedProperties` et confirmer que ses 32 champs sont les propriétés du 19 août, sur LITTÉRALEMENT `X.partnership`.

Il n'est pas nécessaire de recopier 32 structures. Tester suffisamment pour certifier :

1. le type exact :

```lean
h.refinedProperties : RhGap.FiberedPartnershipTDDMinusFidelity X.partnership
```

2. les groupes de propriétés du paquet via projections, notamment :

```text
zeroCarrierSurface
individualMemberSurface
reflectedZeroSurface
sameHeightSurface
reflectedRadialSurface
grammarRigidSurface
grammarProjectionSurface
grammarCompositionSurface
grammarReturnSurface
chi3GrammarSurface
tau15Surface
tau51Surface
inverseTransitionSurface
crossNonCoboundarySurface
fiberPairSurface
tau15FiberSurface
tau51FiberSurface
harmonicTowerSurface
towerMultiplierSurface
grammarTowerSupportSurface
trueZeroTransportSurface
commonTransportSurface
commonHeightPhaseSurface
primeChannelSurface
meromorphicSurface
radialDefectSurface
radialOperatorSurface
reflectionReciprocitySurface
involutionSurface
adjointSurface
ttStarSurface
tStarTSurface
```

3. la construction indépendante :

```lean
RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership
```

4. la conservation du même terminal :

```lean
h.p2.p1.returnEq
```

5. la contradiction littérale avec `X.liftedMemberDoesNotReturn`.

`TDD_COUNT = 1` signifie : un seul objet TDD actif pour les propriétés du SI, celui du 19 août amputé uniquement de sa propriété terminale historique. Le fichier P3TDD n'est qu'un test d'intégration de ce même TDD dans le SI, pas un second objet TDD scientifique.

---

## 6. Propriété historique 33 : classification obligatoire

Ne PAS ajouter :

```lean
orientedFidelitySurface : X.partnership.operator 0 1 = X.partnership.operator 1 0
```

au SI.

Le type existe déjà dans `FiberedPartnershipTDD`. Il n'est donc pas inconnu.
Mais il n'est pas l'unique hypothèse active du SI.

Le rapport doit dire :

```text
AUG19_FIELD33_TYPE_ALREADY_DEFINED = true
AUG19_FIELD33_ADDED_TO_SI = false
PROPERTIES_TO_FIND = 0
```

---

## 7. Interdictions absolues

```text
P4 = do_not_create
P5 = do_not_create
P6 = do_not_create
new saturated core = do_not_create
new object = do_not_create
new TDD = do_not_create
new SI = do_not_create
new theorem target = do_not_create
new scientific premise = do_not_create
new branch = do_not_create
new route = do_not_create
new property = do_not_create
```

Ne pas ajouter contacts/E44/von Mangoldt/comptage comme nouveaux champs du SI. Ils restent des théorèmes de cohérence/provenance autour du même objet. Le remplacement demandé ici utilise UNIQUEMENT les propriétés déjà contenues dans `FiberedPartnershipTDDMinusFidelity` du 19 août.

---

## 8. Équivalences à préserver

Les théorèmes existants doivent continuer à compiler avec la même force :

```text
P2_of_P3
P3_of_P2
P3_iff_P2
P1_of_P3
P0_of_P3
P3_iff_P1
P3_iff_P0
riemannHypothesis_of_P3
P3_of_riemannHypothesis
P3_iff_riemannHypothesis
FullyAlignedSameEventContext.contradiction_of_P3
```

Ces noms historiques restent pour compatibilité. Leur présence ne crée aucune route supplémentaire.

---

## 9. Root et audit

Mettre à jour le root uniquement si les imports existants l'exigent. Ne créer aucun module de palier.

Compiler :

```bash
lake env lean RhGapCriterion/Round27EFiberedPartnershipTDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3TDD.lean
lake env lean RhGapCriterion.lean
lake build
```

Exiger :

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
```

---

## 10. Rapport obligatoire

Retourner exactement les statuts suivants, plus les SHA :

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
ACTIVE_SI_OBJECT_COUNT = 1
TDD_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
PROPERTIES_TO_FIND = 0
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_OBJECT_TO_SEARCH = 0

SI_TYPE_NAME = FiberedFirstReturnClosureP3At
SI_STORES_SAME_P2 = true
SI_REFINED_PROPERTIES_TYPE = FiberedPartnershipTDDMinusFidelity X.partnership
SI_REFINED_PROPERTIES_FROM_AUG19 = true
SI_AUG19_32_NONTERMINAL_PROPERTIES = true
SI_AUG19_FIELD33_ADDED = false
SI_HAS_OWN_RETURN_EQ_FIELD = false
SI_UNIQUE_RETURN_EQ = p2.p1.returnEq
SI_CONTRADICTION_LITERAL = true

P4_CREATED = false
P5_CREATED = false
P6_CREATED = false
NEW_SATURATED_CORE_CREATED = false
NEW_TDD_CREATED = false
NEW_SCIENTIFIC_PREMISES = 0

ROOT_COMPILES = true
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
```

Puis STOP. Ne proposer aucune étape suivante et aucune nouvelle route.
