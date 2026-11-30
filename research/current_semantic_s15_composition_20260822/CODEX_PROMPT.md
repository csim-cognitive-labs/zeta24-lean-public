# CODEX — S15 CURRENT SEMANTIC CORPUS COMPOSITION

## Mission unique

Continuer UNIQUEMENT la stratégie sémantique courante S0-S15.

Les nouvelles pistes issues du papier Claude/Anthropic (`PAPER-WEIL-INERTIA-SAME-EVENT`, `PAPER-LOCALIZED-INERTIA-PRIME-BUDGET`) sont en RESERVE et NE DOIVENT PAS être activées dans ce tour.

Objectif : après certification technique du HEAD courant, tenter la composition exhaustive des rigidités déjà présentes S0-S14 sur le MEME vrai cas hors ligne et déterminer si elles dérivent `False` sans aucune nouvelle prémisse scientifique.

## 0. Synchronisation et gouvernance

```text
git checkout main
git pull --ff-only
```

Lire avant tout code :

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_AUDIT_VALIDATION_THEOREMES.md
docs/RH_Hypotheses.md
docs/experiments/CLAUDE_ZETA23_WEIL_INERTIA_AUDIT_20260822.md
```

Le dernier document n'est qu'un audit de RESERVE. Il ne modifie pas le workstream actif.

Interdictions :

```text
NO new axiom
NO sorry
NO admit
NO new target-strength premise
NO new scientific structure field
NO zero-rank=prime-rank
NO zero-gap=prime-gap
NO boundary vanishing assumption
NO naturality assumption
NO W=0 / N=N0 assumption
NO use of paper routes as active premise
NO declaration of a unique new lock
```

Les corrections Lean strictement techniques sont autonomes si et seulement si :

```text
theorem type unchanged
hypotheses unchanged
conclusion unchanged
semantic meaning unchanged
```

## 1. Recertifier le build courant

Depuis la racine Lean appropriée :

```text
lake build
```

Puis auditer :

```text
sorry = 0
admit = 0
new axiom = 0
```

Vérifier les `#print axioms` de `FullyAlignedIntegerLiftWeld.lean` et des théorèmes terminaux utilisés.

Ne pas interpréter un build vert comme une preuve de RH.

## 2. Certifier S12-S13 exactement

Auditer les types et les dépendances de :

```text
alignedTotalMultiplicityNat_eq_left_add_line_add_right
alignedLeftZeroFinset_image_reflect_eq_right
alignedLeftMultiplicityNat_eq_right
alignedTotalMultiplicityNat_eq_line_add_two_right
alignedRightZeroFinset_coe_image_eq_rightHalf
alignedRightMultiplicityNat_eq_rightHalfMultiplicityNat
alignedRightMultiplicityNat_cast_eq_nprime_half
alignedTotalCountInt_sub_line_eq_two_W
alignedDiscreteArgumentLift_gap_eq_two_W
FullyAlignedSameEventContext.alignedOffLinePairCount_pos
FullyAlignedSameEventContext.sameObjectDiscreteArgumentLift_gap_ge_two
```

Pour chacun, confirmer :

```text
TRUE_ZETA_SUPPORT = yes
SAME_CUTOFF = yes
REFLECTION_PRESERVES_MULTIPLICITY = actually used
NO_FREE_N_N0_W = yes
NO_TARGET_PREMISE = yes
```

Si une de ces affirmations est fausse, arrêter et donner le type exact. Sinon promouvoir S12-S13 à `ROOT_BUILD_CERTIFIED` après le root build.

## 3. Construire la vue exhaustive S0-S14 SANS nouvelle science

Le but n'est pas de créer encore un paquet décoratif. Si un objet d'agrégation est techniquement nécessaire, il doit être un `def`/`structure` dont CHAQUE champ est directement dérivé d'un théorème existant à partir d'un même `FullyAlignedSameEventContext X`.

Le contexte doit exposer au minimum, sur le même `X` :

```text
S0 true zero + offLine
S1 exact mirror + same multiplicity
S2 ordered same-height fiber
S3 full capture + M^Z=M + prime->zero source
S4 start/last row defects + nonzero grammar weights + AV/AW/BG consequences
S5 H3 prefix defects + H11 mixed curl readout
S6 first real grammatical return + opposite endpoint changes
S7 direct/reflected Perron-carrier welds + common Laurent datum
S8 radial block operator + off-line non-return + stage/covariance theorems already available
S9 same-event partnership/capture
S10 identified right-half representative
S11 same-pair positive contribution <= D_right and N'(1/2,T)>0
S12 N=N0+2W and W=N'(1/2,T) representation
S13 lift_total-lift_line=2W>=2
S14 exact unweighted and weighted rectangle identities
```

Aucun champ ne peut être une nouvelle propriété supposée.

## 4. Tenter S15 par composition réelle

Chercher une preuve :

```lean
False
```

à partir du seul contexte précédent.

Ne PAS énumérer des faits sans tenter de les combiner.

Pour chaque composition candidate, écrire explicitement :

```text
A = theorem/type exact
B = theorem/type exact
COMMON OBJECT = exact X / rho / mirror / T / start / finish / block
SUBSTITUTION = equation/rewrite exact
DEDUCTION = proposition obtenue
NEXT USE = theorem/type exact qui consomme cette proposition
```

Priorité à la réutilisation des relations déjà présentes, pas à l'invention de relations nouvelles.

Les familles de combinaisons ci-dessous sont des CHECKS INTERNES du même corpus, pas de nouvelles routes et aucune n'est déclarée obligatoire :

### C1 — integer lift × argument principle

Vérifier s'il existe DEJA un théorème qui identifie ou contraint le lift exact S13 avec un argument/compteur du même cutoff S14. Ne rien supposer si le pont n'existe pas.

### C2 — first-return endpoint defects × H3/H11

Télescoper/composer les deux défauts opposés du même premier retour en utilisant seulement les identités H3/H11 déjà prouvées. Vérifier si le retour grammatical impose réellement une égalité sur la quantité lue ; ne pas l'inventer.

### C3 — Perron/carrier × radial Tour × same block return

Substituer les deux Perron-carrier welds dans toutes les identités de bloc déjà compilées et vérifier si une relation existante consomme le fait que les endpoints et la paire sont les mêmes. Ne pas transformer covariance en commutation.

### C4 — M^Z=M × source-sensitive defects

Vérifier les théorèmes existants de reconstruction/source afin de voir s'ils transportent une information row-sensitive actuellement non consommée. `M^Z=M` seul ne suffit pas et ne doit pas être surinterprété.

### C5 — right-half individual/global × exact counting

Substituer l'identité du représentant `rho_R`, la multiplicité, `W`, `N'` et `D_right` dans tous les théorèmes exacts disponibles sur le même cutoff. Chercher une incompatibilité déjà prouvée, sans borne supplémentaire supposée.

## 5. Classification obligatoire si `False` n'est pas obtenu

Si aucune chaîne ne ferme, NE PAS écrire « un nouveau verrou X est nécessaire ».

Produire un tableau des seules implications réellement tentées :

```text
COMPOSITION_ID
INPUT_THEOREMS
SAME_OBJECT_CERTIFIED
DERIVED_STATEMENT
NEXT_EXISTING_CONSUMER_FOUND
IF_NO_CONSUMER: exact search scope
COUNTERMODEL_TO_THIS_EXACT_DERIVATION
STATUS = DERIVED / TYPE_MISMATCH / NO_EXISTING_CONSUMER / EXACTLY_REFUTED
```

Puis donner :

```text
HOFF_TO_FALSE_DERIVED = true|false
CURRENT_STRATEGY_REFUTED = true|false
```

`CURRENT_STRATEGY_REFUTED=true` est autorisé UNIQUEMENT avec un contre-modèle satisfaisant S0-S14 ou une contradiction interne de la sémantique elle-même.

L'absence de fermeture ne vaut pas réfutation.

## 6. Si `False` est obtenu

Alors seulement :

1. compiler le théorème local `hoff -> False` ;
2. réutiliser l'universalisation existante jusqu'à Mathlib `RiemannHypothesis` ;
3. `lake build` global ;
4. `#print axioms` ;
5. 0 sorry / admit / nouvel axiome ;
6. mettre à jour les maîtres et `RH_Hypotheses.md` ;
7. commit/push `main`.

## 7. Livrable final

Toujours retourner :

```text
START_HEAD =
FINAL_HEAD =
ROOT_FULL_BUILD = PASS|FAIL
SORRY =
ADMIT =
NEW_AXIOMS =
S12_S13_ROOT_CERTIFIED = true|false
S0_S14_SAME_OBJECT_CERTIFIED = true|false
S15_COMPOSITIONS_ATTEMPTED =
HOFF_TO_FALSE_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
CURRENT_STRATEGY_REFUTED = true|false
FIRST_ACTUAL_TYPE_FAILURE_IF_ANY =
```

Si des fixes Lean purement techniques sont nécessaires, les appliquer, rebuilder et continuer automatiquement. S'arrêter uniquement pour un choix scientifique réel.