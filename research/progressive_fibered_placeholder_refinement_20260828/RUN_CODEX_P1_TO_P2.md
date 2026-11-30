# Codex collaboration — progressive placeholder refinement P1 → P2

## Mission unique

Continuer exactement la trajectoire compilante déjà atteinte, sans retirer ni affaiblir aucun résultat de P0 ou P1.

Ce tour effectue une seule marche :

```text
P1 -> P2
```

Aucun P3 ne doit être implémenté dans ce tour.

P2 absorbe la source/capture et `M^Z=M` déjà prouvées, MAIS l’audit doit désormais certifier également toutes les conditions d’admissibilité qui rendent ces objets sémantiquement valides. Les conditions de type ne doivent plus rester implicites.

## Autorités obligatoires

Lire avant tout code :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
```

Le registre sémantique C1–C99 est normatif.

Pour P2, les contraintes directement absorbées ou auditées sont :

```text
C2   même membre
C4   source canonique complète
C5   même primeSide = M = M^Z
C9   même partenariat / même bloc
C23  même membre réellement sous le cutoff
C24  fibre locale = vrais zéros à la hauteur exacte
C25  même zéro et même miroir réellement localisés
C28  indices zéro/premier découplés
C29  indépendance des fenêtres zéro et premier
C30  bloc dans le domaine grammatical
C31  bloc non dégénéré
C51  canal premier du même partenariat, mêmes ancrages
C16  condition terminale inchangée
C17  contradiction sans conversion
C18  conservation de fermeture
```

Ne pas absorber les contraintes P3, P4 ou P5 dans ce tour.

## Baseline obligatoire

```text
BASELINE_P1_SHA = 59383406f7b88e648423103d054759e2e47929d5
LEAN_VERSION = 4.31.0
MATHLIB_VERSION = v4.31.0
P0_COMPATIBILITY_MODULE_COMPILES = true
P0_IFF_RH_COMPILES = true
P1_STRUCTURE_COMPILES = true
P1_IFF_P0_COMPILES = true
P1_IFF_RH_COMPILES = true
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
```

Le HEAD contient des mises à jour documentaires après cette baseline. Travailler sur le HEAD courant de `main`, sans reset ni revert.

## Git

```bash
git status --short
git rev-parse HEAD
git fetch origin main
git rev-parse origin/main
```

Règles : main uniquement ; aucune branche ; aucun reset ; aucun revert de P0/P1 ; préserver les changements documentaires ; pousser uniquement après toutes les compiles vertes.

## Fichiers à lire

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean
RhGapCriterion/Round27ALocalZeroContext.lean
RhGapCriterion/Round27BSelectedPrimeBlock.lean
RhGapCriterion/Round27CDecoupledPartnership.lean
RhGapCriterion/Round27DLocalizedPartnership.lean
RhGapCriterion/Round27EFiberedPartnershipTDD.lean
```

## Stratégie de non-régression

Ne pas réécrire P1. Créer :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
```

Le module P1 doit continuer à compiler sans modification mathématique.

---

# P2 local — contenu exact

Créer une structure propositionnelle paramétrée par le même contexte, par exemple :

```text
FiberedFirstReturnClosureP2At X
```

Elle doit conserver P1 comme champ entier :

```text
p1 : FiberedFirstReturnClosureP1At X
```

Puis ajouter uniquement des faits déjà prouvés sur `X.partnership` et sa capture.

## P2.1 Source canonique

Témoin attendu :

```text
X.partnership.source_canonical
```

## P2.2 Capture zéro complète

Témoin attendu :

```text
X.capture_zero_members_full
```

## P2.3 Même zéro dans la capture

```text
X.zero_mem_capture
```

## P2.4 Même miroir dans la capture

```text
X.mirror_mem_capture
```

## P2.5 Même primeSide = histoire première réelle

```text
X.capture_primeSide_eq_M
```

## P2.6 Même primeSide = histoire reconstruite depuis les zéros

```text
X.capture_primeSide_eq_MZ
```

Les deux derniers champs doivent avoir littéralement le même membre gauche `X.partnership.capture.primeSide`.

---

# Audit d’admissibilité P2 obligatoire

Cet audit fait partie du TDD et ne doit pas ajouter de nouvelle hypothèse.

## A1 — cutoff du même membre

Prouver depuis le contexte existant que le même `X.zero` appartient à la constellation sous le cutoff utilisé par `X.partnership.context`/capture. Réutiliser les preuves déjà présentes ; ne pas ajouter un champ arbitraire si le fait est un théorème.

## A2 — fibre locale vraie

Exercer :

```text
X.partnership.context.members_eq
X.partnership.context.mem_members_height
X.partnership.context.mem_members_isZero
```

ou les théorèmes équivalents disponibles, afin de certifier que le contexte local représente bien uniquement des vrais zéros à la hauteur exacte du même membre.

## A3 — localisation du même couple

Exercer :

```text
X.partnership.zero_mem_context
X.partnership.mirror_mem_context
X.partnership.localizes_true_pair
```

et raccorder ces théorèmes aux identités P1/P2 du même `X.zero` et du même `X.mirror`.

## A4 — découplage de rang

Exercer les théorèmes :

```text
decoupled_capture_indices_are_free
decoupled_primeSide_independent_of_zero_window
decoupled_zeroSide_independent_of_prime_window
```

Le TDD doit montrer qu’aucune égalité `zeroStart = primeStart` ni `zeroLength = primeLength` n’est utilisée pour construire P2.

## A5 — bloc admissible

Exercer sur `X.partnership.block` :

```text
start_ge_two
len_pos
start_lt_end
block_identity
```

Le but n’est pas d’ajouter ces champs à P2 si P1 les transporte déjà par le même `X.partnership`, mais de certifier qu’aucun bloc dégénéré ou hors domaine n’a été substitué.

## A6 — mêmes ancrages

Vérifier explicitement :

```text
X.partnership.block_start
X.partnership.block_pEnd
```

contre les bornes de `X.partnership.capture.primeSide`.

---

# P2 universel

Définir `FirstReturnMemberSensitiveFidelityP2` pour le même contexte fully-aligned.

Le champ terminal ne doit pas être redéfini. Il doit rester exactement la projection :

```text
(H T X).p1.returnEq
```

ou une expression définitionnellement identique.

---

# Théorèmes obligatoires

Compiler :

```text
P2_to_P1
P1_to_P2
P2_iff_P1
P2_iff_P0
riemannHypothesis_of_P2
P2_of_riemannHypothesis
P2_iff_riemannHypothesis
```

La fermeture RH doit passer par la projection P2 vers P1/P0. Aucune preuve terminale parallèle.

Créer aussi une contradiction locale qui se réduit littéralement à :

```text
X.liftedMemberDoesNotReturn h.p1.returnEq
```

Aucune conversion des termes de carrier n’est autorisée.

---

# TDD obligatoire

```text
T1   P0/P1 continuent à compiler et fermer RH conditionnellement
T2   P2 contient exactement le même P1
T3   source canonique du même partenariat
T4   capture zéro complète du même cutoff
T5   même X.zero dans la capture
T6   même X.mirror dans la capture
T7   même primeSide = M
T8   même primeSide = M^Z
T9   même membre gauche dans T7 et T8
T10  cutoff/local fiber admissibility audit PASS
T11  local context contains only true zeros at same height
T12  same zero/mirror localize in same context
T13  zero/prime rank-decoupling audit PASS
T14  primeSide independence from zero window PASS
T15  zeroSide independence from prime window PASS
T16  selected block start domain PASS
T17  selected block nondegenerate PASS
T18  selected block anchors = capture anchors PASS
T19  P2 -> P1
T20  P1 -> P2
T21  P2 <-> P1
T22  P2 <-> P0
T23  P2 -> RH
T24  P2 <-> RH
T25  local contradiction uses literal p1.returnEq versus liftedMemberDoesNotReturn
```

Ajouter un RED test qui échoue si P2 expose un nouvel énoncé terminal différent de P1.

Ajouter un RED/structural test qui échoue si la construction de P2 nécessite une égalité artificielle entre indices zéro et indices premiers.

---

# Interdictions scientifiques

Aucune nouvelle prémisse parmi : RH ; position centrale ; R12 ; fidélité orientée ; nouveau `FirstReturnMemberSensitiveFidelity` hors chaîne P0/P1/P2 ; contact commun ; annulation du compteur droit ; unitarité ; normalité ; auto-adjonction terminale ; non-compensation von Mangoldt non théorémisée ; nouvelle hypothèse de densité ; nouveau budget ; nouvel objet terminal.

Ne pas ajouter von Mangoldt à P2. Il appartient à P5.

Ne pas ajouter fibre/Tour/contacts/défaut radial à P2. Ils appartiennent à P3.

Ne pas ajouter premier retour/curl/Perron à P2. Ils appartiennent à P4.

---

# Compilation obligatoire

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
lake build RhGapCriterion
```

Mettre à jour l’import racine uniquement après les compiles ciblées vertes.

Audit : zéro sorry, zéro admit, zéro nouvel axiome ; axiomes autorisés seulement `propext`, `Classical.choice`, `Quot.sound`.

---

# Rapport obligatoire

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
ROOT_COMPILES =
FULL_BUILD =

P2_SOURCE_CANONICAL =
P2_ZERO_CAPTURE_COMPLETE =
P2_SAME_ZERO_IN_CAPTURE =
P2_SAME_MIRROR_IN_CAPTURE =
P2_PRIMESIDE_EQ_M =
P2_PRIMESIDE_EQ_MZ =
P2_SAME_PRIMESIDE_BOTH_SIDES =

P2_CUTOFF_ADMISSIBILITY =
P2_LOCAL_FIBER_TRUE_ZERO_ONLY =
P2_LOCAL_FIBER_SAME_HEIGHT_ONLY =
P2_LOCALIZES_SAME_ZERO_AND_MIRROR =
P2_ZERO_PRIME_RANK_DECOUPLED =
P2_PRIMESIDE_INDEPENDENT_OF_ZERO_WINDOW =
P2_ZEROSIDE_INDEPENDENT_OF_PRIME_WINDOW =
P2_BLOCK_START_GE_TWO =
P2_BLOCK_LEN_POSITIVE =
P2_BLOCK_START_LT_END =
P2_BLOCK_CAPTURE_ANCHORS_IDENTICAL =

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

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET =

CURRENT_REFINEMENT_STAGE = P2
NEXT_REFINEMENT_STAGE = P3
P3_IMPLEMENTED_THIS_RUN = false
RH_CLOSED_UNDER_P2 =
UNCONDITIONAL_RH_PROVED = false
COLLABORATOR_CHANGES_PRESERVED =
```

## Stop condition

Si toutes les lignes sont vertes, pousser sur `origin/main` et s’arrêter. Ne pas commencer P3 dans ce tour.
