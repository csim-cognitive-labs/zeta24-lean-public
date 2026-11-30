# CODEX — compilation collaborative à changements marginaux — objet final same-object

Repo : `csim-cognitive-labs/neuro-symbolic-consensus`
Branche unique : `main`

## Mission unique

Compiler et certifier le remplacement déjà effectué du faux socket terminal par l’objet same-object existant.

**Aucune recherche mathématique. Aucune nouvelle contrainte. Aucune nouvelle hypothèse. Aucune nouvelle question.**

État à préserver :

```text
OBJECT_TO_FIND = 0
NEW_CONSTRAINT_TO_FIND = 0
NEW_SCIENTIFIC_QUESTION = 0
TERMINAL_HYPOTHESIS_COUNT = 0
FINAL_OBJECT = CanonicalLocalizedZeroPrimePartnership
FINAL_OBJECT_INSTANCE = X.partnership
HISTORICAL_OBJECT = FiberedCanonicalZeroPrimePartnership
```

## Sémantique impérative

Le 19 août, `FiberedCanonicalZeroPrimePartnership` a réuni dans un seul objet : vrai zéro, vrai miroir, capture canonique, `M^Z=M`, même fibre de hauteur, carriers et transport.

`CanonicalLocalizedZeroPrimePartnership` a ensuite renforcé le même objet en soudant la capture et les carriers au bloc premier réellement sélectionné.

`FullyAlignedSameEventContext` contient déjà cette forme renforcée :

```lean
X.partnership
```

avec :

```text
X.partnership.zero = X.zero
X.partnership.block = X.block
X.partnership.capture.primeSide = M
X.partnership.capture.primeSide = M^Z
X.zero et X.mirror présents dans la capture complète
même fibre de hauteur
carriers direct et miroir du même partenariat
retour grammatical exact sur le même bloc
non-retour OFF du même membre sur le même bloc
```

Ne créer aucun objet concurrent.

## Fichiers principaux à compiler

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/Round26FRFiberedCanonicalPartnership.lean
lake env lean RhGapCriterion/Round27DLocalizedPartnership.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean
```

Puis :

```bash
lake build RhGapCriterion
```

## Collaboration

Au démarrage :

```bash
git status --short
git rev-parse HEAD
git fetch origin main
git rev-parse origin/main
```

Règles :

```text
main uniquement
aucun reset --hard
aucun force push
aucun revert du travail d’un autre agent
préserver les changements concurrents
si HEAD a avancé, travailler sur le HEAD courant
```

## Changements autorisés

Seulement corrections marginales nécessaires à la compilation :

```text
imports
namespaces
qualifications
coercions/casts
simp/rw
ordre d’arguments
notations
parenthésage
adaptation à l’API Mathlib épinglée
```

Interdiction de modifier le sens mathématique.

## Interdictions absolues

```text
0 sorry
0 admit
0 nouvel axiom
0 nouveau socket
0 nouvelle hypothèse terminale
0 nouvelle contrainte scientifique
0 nouvelle question scientifique
0 nouveau zéro
0 nouveau miroir
0 nouveau bloc
0 nouveau cutoff
0 nouveau carrier
0 R12 comme prémisse
0 contact commun injecté
0 compteur droit nul injecté
0 borne RH-hard injectée
```

Ne pas restaurer `FirstReturnMemberSensitiveFidelity`.

Ne pas restaurer :

```text
FirstReturnMemberSensitiveFidelity ↔ RiemannHypothesis
```

Cette proposition a été retirée de l’architecture active parce qu’elle était un socket RH-strength, pas l’objet recherché.

## Gates obligatoires

Vérifier dans `FinalConditionalFirstReturnClosureTDD.lean` :

```text
SAME_ZERO = X.partnership.zero = X.zero
SAME_BLOCK = X.partnership.block = X.block
M_SAME_CAPTURE = true
MZ_SAME_CAPTURE = true
ZERO_IN_FULL_CAPTURE = true
MIRROR_IN_FULL_CAPTURE = true
DIRECT_FIBER_SAME_PARTNERSHIP = true
REFLECTED_FIBER_SAME_PARTNERSHIP = true
GRAMMATICAL_RETURN_SAME_BLOCK = true
OFF_NONRETURN_SAME_ZERO_START_FINISH = true
```

## Audit axiomes

Exécuter :

```bash
grep -RInE '\bsorry\b|\badmit\b|^[[:space:]]*axiom\b' \
  RhGapCriterion/Round26FRFiberedCanonicalPartnership.lean \
  RhGapCriterion/Round27DLocalizedPartnership.lean \
  RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean \
  RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean \
  RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean
```

Axiomes autorisés uniquement :

```text
propext
Classical.choice
Quot.sound
```

## Rapport final obligatoire

```text
LEAN_VERSION =
MATHLIB_VERSION =
STARTING_MAIN_SHA =
STARTING_ORIGIN_MAIN_SHA =
FINAL_MAIN_SHA =
FINAL_ORIGIN_MAIN_SHA =
LOCAL_REMOTE_MATCH =
STARTING_GIT_STATUS_SHORT =
FINAL_GIT_STATUS_SHORT =

ROUND26FR_COMPILES = true/false
ROUND27D_COMPILES = true/false
FULLY_ALIGNED_COMPILES = true/false
FINAL_OBJECT_REPLACEMENT_COMPILES = true/false
FINAL_TDD_COMPILES = true/false
ROOT_COMPILES = true/false
FULL_BUILD = success/failure_preexisting/failure_new

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET = true/false

FINAL_OBJECT = CanonicalLocalizedZeroPrimePartnership
FINAL_OBJECT_INSTANCE = X.partnership
HISTORICAL_OBJECT = FiberedCanonicalZeroPrimePartnership
SAME_ZERO = true/false
SAME_BLOCK = true/false
M_SAME_CAPTURE = true/false
MZ_SAME_CAPTURE = true/false
ZERO_IN_FULL_CAPTURE = true/false
MIRROR_IN_FULL_CAPTURE = true/false
SAME_FIBER = true/false
GRAMMATICAL_RETURN_SAME_BLOCK = true/false
OFF_NONRETURN_SAME_OBJECT = true/false

TERMINAL_HYPOTHESIS_COUNT = 0
OBJECT_TO_FIND = 0
NEW_CONSTRAINT_TO_FIND = 0
NEW_SCIENTIFIC_QUESTION = 0
COLLABORATOR_CHANGES_PRESERVED = true/false
```

## Critère de succès

La mission réussit si les cinq compilations ciblées et le build passent, ou si tout échec global est démontré préexistant, et si aucun socket/hypothèse/contrainte nouvelle n’est introduit.
