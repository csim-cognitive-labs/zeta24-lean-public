# OPUS — ROUND27G COMPILE-ONLY / AUCUNE NOUVELLE RECHERCHE

## Mission stricte

Tu ne dois PAS conduire un nouveau tour de recherche mathématique.
Tu ne dois PAS chercher un producteur de `field33`.
Tu ne dois PAS travailler sur H6.
Tu ne dois PAS créer H7.
Tu ne dois PAS ajouter d'objet scientifique nouveau, sauf correction minimale imposée par une erreur de type/API du fichier déjà écrit.

Le raisonnement et le code à certifier ont été préparés par l'audit OpenAI. Ta tâche est :

1. synchroniser `main` ;
2. compiler `Round27GSemanticAlignmentRepair.lean` DIRECTEMENT ;
3. corriger uniquement les erreurs Lean de syntaxe, namespace, coercion, API ou preuve locale ;
4. conserver exactement le sens et les énoncés scientifiques du fichier ;
5. quand le build direct est vert, root-importer Round27G ;
6. lancer `lake build` global ;
7. mettre les documents maîtres en conformité avec le verdict DÉJÀ FIXÉ ci-dessous ;
8. commit/push sur `main` ;
9. rendre le rapport de certification.

Aucune initiative de recherche supplémentaire n'est autorisée dans ce tour.

---

# 0. SHA attendu

Le SHA de départ est celui contenant :

- `research/round27_semantic_alignment_repair_20260820/ANALYSIS.md`
- `formalization/rh_gap_criterion/RhGapCriterion/Round27GSemanticAlignmentRepair.lean`
- ce prompt.

Synchronise strictement :

```bash
git switch main
git fetch --prune origin
git status --porcelain
git pull --ff-only origin main
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Exiger `HEAD = origin/main = remote main` et worktree clean.

---

# 1. Lecture obligatoire

Lis AVANT compilation :

```text
research/round27_semantic_alignment_repair_20260820/ANALYSIS.md
formalization/rh_gap_criterion/RhGapCriterion/Round27GSemanticAlignmentRepair.lean
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
CLAUDE.md
docs/RH_Hypotheses.md
```

Ne réinterprète pas l'audit.

---

# 2. Compilation directe

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/Round27GSemanticAlignmentRepair.lean
```

Si erreur :

- corrige seulement la preuve ou l'API locale ;
- n'affaiblis aucun énoncé ;
- n'ajoute aucune hypothèse ;
- ne remplace pas un résultat par `True` ou par un objet plus faible ;
- aucun `sorry`, `admit`, `axiom`.

Les énoncés scientifiques à préserver exactement sont :

```text
OrderedConstellationTrouble
orderedConstellationTrouble_of_offline
GlobalZeroPrimePartnership.prime_history_determines_zero_source
MirrorPairDefect.signedSeparation
MirrorPairDefect.signedSeparation_eq_two_mul_radial
canonicalLocalizedPartnershipAtCutoff
canonicalLocalizedPartnership_context_independent_of_zero_window
canonicalLocalizedPartnership_operator_independent_of_zero_window
offLine_positive_member_yields_partnership_and_ordered_trouble
```

Si une signature est impossible pour une raison de type réelle, rapporte d'abord le diagnostic dans le rapport mais choisis la correction MINIMALE conservant le même contenu mathématique.

---

# 3. Root import et build

Seulement après build direct vert, ajouter :

```lean
import RhGapCriterion.Round27GSemanticAlignmentRepair
```

à `formalization/rh_gap_criterion/RhGapCriterion.lean`.

Puis :

```bash
lake build
```

Ne pas utiliser `lake -j 8 build`.

---

# 4. Corrections documentaires OBLIGATOIRES, sans nouvelle interprétation

Après build vert, corriger les maîtres selon les règles suivantes.

## 4.1 `docs/RH_STRATEGIE_SEMANTIQUE.md`

La sémantique reste l'autorité de sens. Elle ne doit PAS être pilotée par un résultat d'implémentation.

Dans la section ajoutée après Round27 :

SUPPRIMER / CORRIGER les affirmations :

```text
« la recherche d'une loi purement intrinsèque au partenariat est close »
« le premier énoncé réellement absent est donc le renforcement simultané de la provenance aux deux positions »
```

Remplacer par le sens suivant :

- Round27 a testé six classes particulières Q1–Q6 ;
- ces six classes sont classées, mais elles n'épuisent pas toutes les lois possibles du partenariat ;
- le méta-théorème `unconditional_law_produces_field33_iff_rh` mesure la force de l'implication finale, il ne constitue pas un théorème d'exhaustion ;
- H6 est une piste analytique de provenance, pas le verrou sémantique ;
- le verrou sémantique reste EXACTEMENT §64 ;
- le trouble collectif ordonné (répétition/voisinage/passage successif nul) reste une partie active du sens de §§31–36 ; il ne doit pas être réduit à `card ≥ 2` dans une fibre de hauteur.

Ne mettre AUCUN nom Lean dans la partie purement sémantique si le style du document l'interdit.

## 4.2 `docs/RH_STRATEGIE_MATHEMATIQUE.md`

Mettre Round27G dans la matrice à cinq colonnes.

Corriger :

```text
FULL_SEMANTIC_ALIGNMENT = false avant Round27G
ROUND27_A_F = ARCHITECTURAL_PROGRESS, not exhaustive closure
```

Après Round27G vert, enregistrer :

```text
ORDERED_COLLECTIVE_TROUBLE_REACTIVATED = true
GLOBAL_PRIME_TO_ZERO_WELD = true
CAPTURE_ZERO_WINDOW_IS_LOCAL_CONTEXT = false
ZERO_WINDOW_INDEPENDENCE_PROVED = true
RADIAL_DEFECT_PERSISTENCE = true
ORDERED_TROUBLE_AND_LOCALIZED_PARTNERSHIP_COMMON_WITNESS = true
```

Ne pas écrire que `capture.zeroSide` contient le vrai couple localisé.

Réécrire le paragraphe sur le méta-no-go :

```text
unconditional_law_produces_field33_iff_rh
= FORCE ACCOUNTING / META-EQUIVALENCE
!= EXHAUSTION THEOREM
```

H6 doit être reclassée :

```text
H6_CLASS = ANALYTIC_PROVENANCE_CANDIDATE / UNRESOLVED
H6_ORIENTATION_SENSITIVE = false at current type
H6_IS_GLOBAL_FIRST_MISSING_RELATION = false
H6_IMPLIES_FIELD33 = unknown
```

## 4.3 `docs/RH_Hypotheses.md`

H6 ne doit plus être présentée comme « la seule route non décidée » ni priorité globale 1.

Conserver H6 comme candidat analytique :

```text
STATUS = UNRESOLVED_ANALYTIC_RESOURCE
PROOF_PREMISE = false
ORIENTATION_SENSITIVE = false
Q_IMPLIES_FIELD33 = unknown
GLOBAL_PRIORITY = NOT_ESTABLISHED
```

La recherche active doit être décrite comme :

```text
UNIQUE_LOGICAL_LOCK = field33 / admissibility
CANDIDATE_SPACE_NOT_EXHAUSTED = true
Q1_Q6_TESTED_CLASSES = closed individually
H6 = one analytic candidate, not the semantic lock
```

Aucune conjecture dans les dépendances.

## 4.4 `CLAUDE.md`

Mettre `PRIMARY_EXECUTOR = Opus` si déjà retenu.

Retirer toute instruction qui affirme :

```text
FIRST_ACTUAL_MISSING_ARROW = H6
INTRINSIC_PARTNERSHIP_LAWS_CLOSED = true
```

Ajouter :

```text
ROUND27F_META_NO_GO_CLASS = FORCE_ACCOUNTING_NOT_EXHAUSTION
ORDERED_COLLECTIVE_TROUBLE_ACTIVE = true
CAPTURE_ZERO_WINDOW_LOCALIZATION = false
H6 = ANALYTIC_RESOURCE_ONLY_UNTIL_WELD
OPEN_LOCK_COUNT = 1
```

## 4.5 `research/full_semantic_lean_reimplementation_20260819/SEMANTIC_GAPS_FOUND.md`

Corriger A/F/G :

- A : la fibre de hauteur corrige l'appartenance du couple mais ne remplace pas le trouble ordonné ;
- F : `MirrorPairDefect` réunit les données du couple, mais son `verticalGap=0` n'est PAS l'entrée successive de `constellationGaps` ;
- G : la persistance radiale est prouvée ; Round27G réactive en plus le témoin du trouble ordonné issu du même cas hors ligne.

Ne pas déclarer que toutes les manifestations collectives sont numériquement identifiées.

---

# 5. Ce que tu NE DOIS PAS faire

Interdit dans ce tour :

```text
- tenter de prouver SimultaneousTwoPositionPoleLaw
- créer H7
- rouvrir Corr
- chercher une nouvelle fonction analytique
- modifier field33
- créer un 34e champ
- changer la définition du verrou
- déclarer RH
- présenter `unconditional_law_produces_field33_iff_rh` comme no-go exhaustif
- supprimer Round27A–F
```

---

# 6. Certification finale

Rapport exact :

```text
ROUND27G_COMPILE_ONLY_DONE = true|false
BRANCH = main
HEAD_INITIAL =
HEAD_FINAL =
ORIGIN_MAIN_FINAL =
WORKTREE_FINAL = clean|dirty
ROUND27G_DIRECT_BUILD = green|red
ROOT_IMPORTED = true|false
FULL_BUILD = green|red
FULL_BUILD_JOBS =
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound

ORDERED_COLLECTIVE_TROUBLE = theorem name | FAILED
GLOBAL_PRIME_TO_ZERO_WELD = theorem name | FAILED
PAIR_INTRINSIC_SEPARATION = theorem name | FAILED
ZERO_WINDOW_CONTEXT_INDEPENDENCE = theorem name | FAILED
ZERO_WINDOW_OPERATOR_INDEPENDENCE = theorem name | FAILED
COMMON_OFFLINE_CASE_WITNESS = theorem name | FAILED

TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
FIELD33_PRODUCED = false
RIEMANN_HYPOTHESIS_PROVED = false
OPEN_LOCK_COUNT = 1
H6_RECLASSIFIED = true|false
META_NO_GO_RECLASSIFIED_AS_FORCE_ACCOUNTING = true|false
MASTER_DOCS_SYNCHRONIZED = true|false
```

Arrête-toi après cette certification. Aucun nouveau tour scientifique dans la même session.
