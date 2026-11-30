# Codex collaboration — progressive placeholder refinement P0 → P1

## Mission unique de ce tour

Continuer la fermeture RH **sans jamais quitter l’état de compilation et de clôture conditionnelle déjà atteint**.

Ce tour ne cherche aucun nouvel objet, aucune nouvelle contrainte et aucune nouvelle route. Il effectue exactement un raffinement conservatif :

```text
P0  →  P1
```

où :

- `P0` est le placeholder terminal qui compilait au commit `de0f994bdab7b118ae07b220f180dbf44c1dfd20` et fermait RH sous cette condition ;
- `P1` est le **même placeholder**, avec la **même égalité terminale**, enrichi seulement par l’identité explicite du partenariat canonique du 19 août déjà présent comme `X.partnership`.

Le but de ce tour n’est PAS de retirer l’hypothèse terminale. Le but est de rapprocher le placeholder compilant de l’objet du 19 août **sans perdre aucune propriété de clôture**.

## Autorités à lire avant tout code

Lire intégralement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
```

Les deux premiers maîtres sont maintenant alignés étape par étape sur `S1..S15`.

## Baseline de sécurité obligatoire

Le tour compilé de référence est :

```text
BASELINE_SHA = de0f994bdab7b118ae07b220f180dbf44c1dfd20
LEAN_VERSION = 4.31.0
MATHLIB_VERSION = v4.31.0
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
RH_CLOSED_UNDER_P0 = true
P0_IFF_RH = true
```

IMPORTANT : des commits postérieurs ont remplacé le socket terminal actif par les certificats `finalObject_*` du partenariat existant. **Ne pas revenir en arrière et ne pas supprimer ces certificats.**

Le travail consiste à ajouter une couche de compatibilité/réinsertion de la clôture P0 sur le main courant, puis P1, tout en conservant les enrichissements déjà présents.

## Collaboration Git

Au démarrage :

```bash
git status --short
git rev-parse HEAD
git fetch origin main
git rev-parse origin/main
```

Règles :

- `main` uniquement ;
- travailler sur le HEAD courant, même s’il a avancé ;
- aucun `reset --hard` ;
- aucun revert destructif des commits intervenus après `de0f994b` ;
- aucun force push ;
- ne pas stasher/supprimer les changements d’un collaborateur pour nettoyer ;
- préserver les commits `finalObject_*` et les maîtres sémantique/mathématique actuels ;
- ne pousser que lorsque toutes les compiles demandées sont vertes.

## Fichiers de référence obligatoires

Inspecter le contenu ACTUEL de :

```text
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean
RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean
RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean
RhGapCriterion/Round27DLocalizedPartnership.lean
```

Inspecter aussi la version `de0f994b` de `FinalConditionalFirstReturnClosure.lean` pour reprendre **exactement** la fermeture P0 compilée, sans checkout ni reset :

```bash
git show de0f994bdab7b118ae07b220f180dbf44c1dfd20:formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean
```

## Principe de non-régression

À la fin du tour, il doit exister simultanément :

1. les certificats actuels `finalObject_*` sur `X.partnership` ;
2. une baseline P0 compilante équivalente au socket de `de0f994b` ;
3. un placeholder P1 plus proche du partenariat du 19 août ;
4. `P1 ↔ P0` ;
5. `P1 → RiemannHypothesis` ;
6. `P1 ↔ RiemannHypothesis` ;
7. le full build vert.

Aucun de ces éléments ne peut être remplacé par un simple commentaire.

---

# Phase A — restaurer P0 comme couche de compatibilité, sans toucher au porteur actuel

Créer un nouveau module de production, nom recommandé :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
```

Ne pas réécrire brutalement le module actuel. Importer au minimum :

```lean
import RhGapCriterion.SemanticTransportClosure20260821.FinalConditionalFirstReturnClosure
import RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure
```

Adapter seulement les imports réellement nécessaires.

## A1 — définir P0

Réintroduire sous un nom explicitement versionné le contenu exact du socket compilé :

```lean
def FirstReturnMemberSensitiveFidelityP0 : Prop :=
  ∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
    ‖RhGap.trueZeroCarrier X.zero X.finish‖
      = ‖RhGap.trueZeroCarrier X.zero X.start‖
```

Les deux termes doivent rester littéralement identiques à ceux de `X.liftedMemberDoesNotReturn`.

## A2 — restaurer la contradiction locale P0

Ajouter un théorème local direct, sans conversion :

```lean
FullyAlignedSameEventContext.contradiction_of_P0
```

avec entrée exactement :

```lean
‖RhGap.trueZeroCarrier X.zero X.finish‖
  = ‖RhGap.trueZeroCarrier X.zero X.start‖
```

et preuve par `X.liftedMemberDoesNotReturn`.

## A3 — restaurer la fermeture RH de P0

Reprendre la preuve compilée de `de0f994b` et l’adapter uniquement aux noms versionnés :

```text
riemannHypothesis_of_P0
P0_of_riemannHypothesis
P0_iff_riemannHypothesis
```

Ne rien renforcer et ne rien affaiblir.

## A4 — compiler immédiatement P0

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
```

Ne pas passer à P1 tant que cette compilation n’est pas verte.

Toute correction nécessaire doit être uniquement : imports, qualification de noms, coercions, `simpa/rw`, ordre d’arguments ou tactique propositionnellement équivalente. Aucun changement mathématique.

---

# Phase B — raffinement P1, une seule marche vers l’objet du 19 août

P1 doit garder **exactement le champ terminal P0**, et ajouter seulement les identités les plus proches déjà prouvées du porteur actuel.

## B1 — objet local P1

Créer une structure `Prop` paramétrée par le même `X`, nom recommandé :

```lean
structure FiberedFirstReturnClosureP1At
    {T : ℝ} (X : FullyAlignedSameEventContext T) : Prop where
```

Elle doit contenir exactement cinq champs conceptuels :

```text
1. partnershipZero   : X.partnership.zero = X.zero
2. partnershipBlock  : X.partnership.block = X.block
3. partnershipStart  : X.partnership.block.pStart = X.start
4. partnershipFinish : X.partnership.block.pEnd = X.finish
5. returnEq          : ‖trueZeroCarrier X.zero X.finish‖ = ‖trueZeroCarrier X.zero X.start‖
```

Le cinquième champ est littéralement l’égalité P0. Il est interdit de le modifier dans ce tour.

Les quatre premiers champs doivent être obtenus uniquement depuis les théorèmes déjà présents :

```text
X.partnership_zero
X.partnership_block
X.block_start
X.block_end
```

ou leurs wrappers `finalObject_*` actuels.

## B2 — placeholder universel P1

Définir :

```lean
def FirstReturnMemberSensitiveFidelityP1 : Prop :=
  ∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
    FiberedFirstReturnClosureP1At X
```

## B3 — équivalence P0 ↔ P1

Prouver explicitement :

```text
P1_of_P0
P0_of_P1
P1_iff_P0
```

Sens `P0 → P1` : enrichir `H T X` avec les quatre identités déjà théorémiques de `X.partnership`.

Sens `P1 → P0` : projeter uniquement `.returnEq`.

Aucune autre prémisse.

## B4 — clôture RH conservée sous P1

Prouver :

```text
riemannHypothesis_of_P1
P1_of_riemannHypothesis
P1_iff_riemannHypothesis
```

La route privilégiée est la composition :

```text
P1 → P0 → RH
RH → P0 → P1
```

Ne recopier une preuve universelle que si l’élaboration l’exige réellement.

## B5 — même contradiction littérale

Ajouter un théorème TDD montrant que pour `h : FiberedFirstReturnClosureP1At X`, la contradiction est :

```lean
X.liftedMemberDoesNotReturn h.returnEq
```

Aucun passage par une autre égalité ou un autre carrier.

## B6 — compiler immédiatement P1

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
```

La compilation finale de cette phase doit être verte avant toute intégration root.

---

# Phase C — TDD de non-régression P0/P1

Créer :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
```

Le TDD doit exercer au minimum :

### T1 — P0 ferme encore RH

Instancier le théorème `riemannHypothesis_of_P0`.

### T2 — P0 reste exactement RH-strength

Instancier `P0_iff_riemannHypothesis`.

### T3 — P1 contient le porteur du même cas

Pour un `h : FiberedFirstReturnClosureP1At X`, vérifier les quatre identités de partenariat et endpoints.

### T4 — P1 projette sans conversion vers P0

Exercer `P0_of_P1`.

### T5 — P0 enrichit automatiquement P1

Exercer `P1_of_P0`.

### T6 — P1 ↔ P0

Exercer `P1_iff_P0`.

### T7 — P1 ferme RH

Exercer `riemannHypothesis_of_P1`.

### T8 — P1 ↔ RH

Exercer `P1_iff_riemannHypothesis`.

### T9 — mêmes termes terminaux

Le test local de contradiction doit contenir littéralement :

```text
X.zero
X.start
X.finish
‖RhGap.trueZeroCarrier X.zero X.finish‖
‖RhGap.trueZeroCarrier X.zero X.start‖
```

### T10 — RED off-line conservé

Confirmer que `X.liftedMemberDoesNotReturn` est toujours la négation exacte du champ `returnEq`.

Compiler :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
```

---

# Phase D — intégration root uniquement après les compiles ciblées vertes

Après A, B et C verts :

1. ajouter uniquement les imports de production nécessaires au root `RhGapCriterion.lean` ;
2. ne pas retirer les imports actuels `FinalConditionalFirstReturnClosure` / certificats same-object ;
3. recompiler le root ;
4. compiler à nouveau le TDD direct ;
5. lancer le full build.

Commandes :

```bash
lake env lean RhGapCriterion.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
lake build RhGapCriterion
```

---

# Phase E — audit obligatoire

Sur les deux nouveaux modules et les modules terminaux concernés :

```bash
grep -R "sorry" ...
grep -R "admit" ...
grep -R "^axiom\|^axioms" ...
```

Les seuls axiomes autorisés restent :

```text
propext
Classical.choice
Quot.sound
```

Utiliser `#print axioms` pour :

```text
riemannHypothesis_of_P0
P0_iff_riemannHypothesis
P1_iff_P0
riemannHypothesis_of_P1
P1_iff_riemannHypothesis
```

---

# Interdictions absolues de ce tour

Ne pas implémenter P2.

Ne pas retirer le champ `returnEq` de P1.

Ne pas essayer de dériver `returnEq` des quatre nouveaux champs de P1.

Ne pas supprimer les certificats `finalObject_*` actuels.

Ne pas modifier la sémantique ou le maître mathématique autrement que pour inscrire après replay le statut technique du tour.

Ne pas introduire :

```text
orientedFidelitySurface
ActualGrammarReversalNaturality / R12
Re rho = 1/2 comme prémisse
RiemannHypothesis comme champ
common contact
right-half count = 0
unitarity
normality
self-adjointness
nouveau zéro
nouveau bloc
nouvelle source
nouveau carrier
nouvel axiome
sorry
admit
```

---

# Politique de compilation : aucune régression livrée

Le résultat final du tour doit être vert. Toute erreur d’élaboration rencontrée pendant le travail doit être corrigée localement avant commit. Il est interdit de pousser un état où P0 ou P1 ne compile pas, où la fermeture RH sous P0/P1 a disparu, ou où le full build échoue à cause du tour.

Si le HEAD courant contient un changement concurrent incompatible, préserver le changement collaborateur et adapter la nouvelle couche ; ne jamais résoudre le conflit en supprimant la fermeture compilée ou le porteur same-object.

---

# Rapport final obligatoire

Retourner exactement :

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

P0_COMPATIBILITY_MODULE_COMPILES = true/false
P0_RH_CLOSURE_COMPILES = true/false
P0_IFF_RH_COMPILES = true/false
P1_STRUCTURE_COMPILES = true/false
P0_TO_P1_COMPILES = true/false
P1_TO_P0_COMPILES = true/false
P1_IFF_P0_COMPILES = true/false
P1_RH_CLOSURE_COMPILES = true/false
P1_IFF_RH_COMPILES = true/false
P1_TDD_COMPILES = true/false
ROOT_IMPORTS_UPDATED = true/false/not_needed
ROOT_COMPILES = true/false
FULL_BUILD = success/failure_preexisting/failure_new

SAME_ZERO_TERMINAL = true/false
SAME_START_TERMINAL = true/false
SAME_FINISH_TERMINAL = true/false
SAME_CARRIER_TERMS_POS_NEG = true/false
CONVERSION_STEP_IN_FINAL_CONTRADICTION = false/true

P1_PARTNERSHIP_ZERO_EXPLICIT = true/false
P1_PARTNERSHIP_BLOCK_EXPLICIT = true/false
P1_PARTNERSHIP_START_EXPLICIT = true/false
P1_PARTNERSHIP_FINISH_EXPLICIT = true/false
P1_RETURN_EQ_UNCHANGED_FROM_P0 = true/false

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET = true/false

CURRENT_REFINEMENT_STAGE = P1
NEXT_REFINEMENT_STAGE = P2
P2_IMPLEMENTED_THIS_RUN = false
RH_CLOSED_UNDER_P0 = true/false
RH_CLOSED_UNDER_P1 = true/false
UNCONDITIONAL_RH_PROVED = false
COLLABORATOR_CHANGES_PRESERVED = true/false
```

Le succès de ce tour est :

```text
P0 toujours compilant et fermant RH sous sa condition
+
P1 plus proche du porteur du 19 août
+
P1 ↔ P0
+
P1 ferme RH sous sa condition
+
aucune régression de build
```

Puis STOP. Ne pas passer à P2 dans ce même tour.
