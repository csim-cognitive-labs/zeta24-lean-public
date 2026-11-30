# Codex collaboration — audit non-régressif du P2 EXISTANT sous la Porte 0

## Mission unique

Le P2 existe déjà sur `main` au commit historique :

```text
2415a0576248cce58c7c53deb197f9c921d00b10
```

Il ne faut PAS le réimplémenter, le remplacer, le simplifier ni commencer P3.

La mission est exclusivement de **recertifier le P2 existant** contre le registre sémantique exhaustif C1–C99 et la nouvelle Porte 0 d’admissibilité des objets, tout en conservant toutes les fermetures P0/P1/P2 déjà présentes dans le source.

Le HEAD courant de `main` contient aussi des mises à jour documentaires postérieures. Les préserver intégralement.

## Autorités obligatoires

Lire avant toute action :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
RhGapCriterion/Round27ALocalZeroContext.lean
RhGapCriterion/Round27BSelectedPrimeBlock.lean
RhGapCriterion/Round27CDecoupledPartnership.lean
RhGapCriterion/Round27DLocalizedPartnership.lean
```

## Règle absolue de non-régression

Le P2 actuel doit rester intact mathématiquement.

Avant toute modification :

```bash
git status --short
git rev-parse HEAD
git fetch origin main
git rev-parse origin/main
```

Interdictions :

- aucune branche ;
- aucun reset ;
- aucun revert ;
- aucune suppression de P0/P1/P2 ;
- aucune modification de `returnEq` ;
- aucune nouvelle hypothèse scientifique ;
- aucun P3 ;
- aucun changement de zéro, bloc, start, finish ou carrier terminal ;
- aucun `sorry`, `admit`, axiome nouveau.

Si un test d’admissibilité ne peut pas être prouvé immédiatement avec les théorèmes déjà présents, **ne pas modifier le P2 pour le rendre vrai**. Laisser le code P2 inchangé et reporter le type exact non dérivable. Ce serait un échec de certification, pas une invitation à ouvrir une nouvelle route.

## Baseline de fermeture à préserver

Le source P2 contient déjà :

```text
P2 -> P1
P1 -> P2
P2 <-> P1
P2 <-> P0
P2 -> RiemannHypothesis
P2 <-> RiemannHypothesis
```

et la contradiction locale :

```text
X.liftedMemberDoesNotReturn h.p1.returnEq
```

Ces statements ne doivent pas être remplacés.

## Nouvelle Porte 0 à exercer

Créer de préférence un NOUVEAU module d’audit, sans modifier les modules P2 existants :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit.lean
```

Le module importe le P2 actuel et prouve uniquement des wrappers/exemples à partir des théorèmes existants.

### A0.1 — vrai membre et domaine zéro

Sur un même `X : FullyAlignedSameEventContext T`, exercer :

```text
X.zero.property
RhGap.nontrivial_zeta_zero_im_ne_zero X.zero.property
RhGap.isNontrivialZetaZero_re_mem_Ioo X.zero.property
```

Vérifier : vrai zéro non trivial, hauteur non nulle, position réelle dans la bande ouverte.

### A0.2 — contexte positif / cutoff

Exercer les preuves déjà présentes dans `X.base` / discovery / partnership pour vérifier que le même `X.zero` appartient sous le cutoff `T` et, dans la construction positive, a hauteur strictement positive.

Ne pas créer de nouvelle hypothèse de positivité : elle doit venir du contexte existant.

### A0.3 — fibre locale vraie

Exercer sur `X.partnership.context` :

```text
members_eq
zero_mem_members
mirror_mem_members
mem_members_height
mem_members_isZero
members_subset
```

Construire des `example` montrant :

- `X.partnership.zero` est dans la fibre ;
- `X.partnership.mirror` est dans la même fibre ;
- tout membre de cette fibre est un vrai zéro ;
- tout membre de cette fibre a exactement la hauteur du zéro du partenariat.

Raccorder à `X.partnership_zero` pour certifier que c’est le même `X.zero`.

### A0.4 — découplage zéro/premier

Exercer, sans ajouter aucune égalité d’indices :

```text
RhGap.decoupled_capture_indices_are_free
RhGap.decoupled_primeSide_independent_of_zero_window
RhGap.decoupled_zeroSide_independent_of_prime_window
```

Le module d’audit ne doit contenir aucune hypothèse ou lemma du type `zeroStart = primeStart` ou `zeroLength = primeLength`.

### A0.5 — bloc admissible

Sur `X.partnership.block`, exercer :

```text
start_ge_two
len_pos
start_lt_end
ratio_pos
one_lt_ratio
log_ratio_pos
```

Il faut certifier que le bloc du même partenariat :

- commence dans le domaine grammatical ;
- contient au moins une arête ;
- a des ancrages distincts ;
- possède un rapport d’échelle strictement supérieur à un.

### A0.6 — identité bloc/capture

Exercer :

```text
X.partnership.block_identity
X.partnership.block_start
X.partnership.block_pEnd
X.partnership.capture.primeSide_entry X.partnership.source_canonical
X.partnership.capture.primeSide_exit X.partnership.source_canonical
```

Vérifier que les ancrages du bloc sont exactement ceux de la fenêtre première de la même capture.

### A0.7 — P2 source/capture/M/MZ déjà présents

Rejouer les anciens tests P2 :

```text
sourceCanonical
zeroCaptureComplete
sameZeroInCapture
sameMirrorInCapture
primeSideEqM
primeSideEqMZ
```

Les deux derniers doivent conserver littéralement le même membre gauche.

### A0.8 — fermeture terminale inchangée

Rejouer :

```text
P2_iff_P1
P2_iff_P0
riemannHypothesis_of_P2
P2_iff_riemannHypothesis
```

et :

```text
example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) : False :=
  X.liftedMemberDoesNotReturn h.p1.returnEq
```

Aucune conversion de terme n’est autorisée.

## RED tests structurels

Ajouter des contrôles qui rendent visibles les interdictions suivantes :

```text
P2_TERMINAL_FIELD_IS_P1_RETURN_EQ = true
ZERO_PRIME_INDEX_EQUALITY_USED = false
NEW_TERMINAL_STATEMENT_USED = false
R12_USED = false
ORIENTED_FIDELITY_USED = false
RH_USED_AS_PREMISE = false
```

Ne pas chercher à prouver une négation syntaxique impossible ; le rapport doit s’appuyer sur recherche de dépendance/source et sur les types exercés.

## Compilation obligatoire

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit.lean
lake build RhGapCriterion
```

N’ajouter l’import racine de l’audit qu’après les compiles ciblées vertes.

## Audit technique

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
```

Axiomes autorisés : `propext`, `Classical.choice`, `Quot.sound`.

## Rapport obligatoire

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

P0_MODULE_COMPILES =
P1_MODULE_COMPILES =
P1_TDD_COMPILES =
P2_MODULE_COMPILES =
P2_TDD_COMPILES =
P2_ADMISSIBILITY_AUDIT_COMPILES =
ROOT_COMPILES =
FULL_BUILD =

P2_TRUE_ZERO =
P2_ZERO_RE_IN_OPEN_STRIP =
P2_ZERO_HEIGHT_NONZERO =
P2_POSITIVE_CONTEXT_HEIGHT =
P2_CUTOFF_MEMBERSHIP =
P2_LOCAL_FIBER_TRUE_ZERO_ONLY =
P2_LOCAL_FIBER_SAME_HEIGHT_ONLY =
P2_LOCALIZES_SAME_ZERO =
P2_LOCALIZES_SAME_MIRROR =
P2_ZERO_PRIME_RANK_DECOUPLED =
P2_PRIMESIDE_INDEPENDENT_OF_ZERO_WINDOW =
P2_ZEROSIDE_INDEPENDENT_OF_PRIME_WINDOW =
P2_BLOCK_START_GE_TWO =
P2_BLOCK_LEN_POSITIVE =
P2_BLOCK_START_LT_END =
P2_BLOCK_RATIO_POSITIVE =
P2_BLOCK_RATIO_GT_ONE =
P2_BLOCK_LOG_RATIO_POSITIVE =
P2_BLOCK_CAPTURE_ANCHORS_IDENTICAL =

P2_SOURCE_CANONICAL =
P2_ZERO_CAPTURE_COMPLETE =
P2_SAME_ZERO_IN_CAPTURE =
P2_SAME_MIRROR_IN_CAPTURE =
P2_PRIMESIDE_EQ_M =
P2_PRIMESIDE_EQ_MZ =
P2_SAME_PRIMESIDE_BOTH_SIDES =

P2_TO_P1_COMPILES =
P1_TO_P2_COMPILES =
P2_IFF_P1_COMPILES =
P2_IFF_P0_COMPILES =
P2_RH_CLOSURE_COMPILES =
P2_IFF_RH_COMPILES =
P2_RETURN_EQ_UNCHANGED_FROM_P1 =
SAME_ZERO_TERMINAL =
SAME_START_TERMINAL =
SAME_FINISH_TERMINAL =
SAME_CARRIER_TERMS_POS_NEG =
CONVERSION_STEP_IN_FINAL_CONTRADICTION =

ZERO_PRIME_INDEX_EQUALITY_USED = false
NEW_TERMINAL_STATEMENT_USED = false
R12_USED_AS_PREMISE = false
ORIENTED_FIDELITY_USED_AS_PREMISE = false
RH_USED_AS_PREMISE = false

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET =

CURRENT_SOURCE_STAGE = P2
P2_GATE0_CERTIFIED =
NEXT_REFINEMENT_STAGE = P3_ONLY_AFTER_GATE0_PASS
P3_IMPLEMENTED_THIS_RUN = false
RH_CLOSED_UNDER_P2 =
UNCONDITIONAL_RH_PROVED = false
COLLABORATOR_CHANGES_PRESERVED =
```

## Stop condition

Si et seulement si toutes les compiles et toutes les lignes d’admissibilité sont vertes, pousser l’audit sur `origin/main` puis s’arrêter. Ne pas commencer P3.

Si une obligation échoue, ne pas modifier la mathématique P2 pour la forcer. Ne pousser aucune régression. Rapporter uniquement le type exact qui n’a pas pu être dérivé et laisser P2 intact.
