# CODEX — S15 CURRENT CORPUS + ZETA23 GENERIC LEAN REUSE

## Mission

Continuer EXACTEMENT le prompt principal :

```text
research/current_semantic_s15_composition_20260822/CODEX_PROMPT.md
```

puis appliquer les compléments ci-dessous.

La stratégie active ne change pas. Les routes historiques et les routes asymptotiques du papier
Claude/Anthropic restent RESERVE ONLY.

## 0. Synchronisation

```bash
git checkout main
git pull --ff-only
```

Lire :

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/experiments/ANTHROPIC_ZETA23_LEAN_REUSE_AUDIT_20260822.md
research/current_semantic_s15_composition_20260822/CODEX_PROMPT.md
```

## 1. Compiler la nouvelle conséquence S8

Nouveau module :

```text
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedMetricInertiaReadout.lean
```

Il doit représenter uniquement la déduction :

```text
T_d = [[0,R^-d],[R^d,0]], R>1
M_d = T_dᴴ*T_d - I
    = diag(R^(2d)-1, R^(-2d)-1)
d != 0 -> the two diagonal real entries have opposite signs
```

Sur `FullyAlignedSameEventContext X` :

```text
d = Re(X.zero)-1/2
X.base.discovery.offLine -> d != 0
```

Aucune nouvelle hypothèse scientifique n'est autorisée.

Corrections techniques autonomes autorisées :

- noms exacts d'API Mathlib ;
- syntaxe Matrix/Fin ;
- `rw`, `simp`, `simpa`, `norm_num`, `ring`, `linarith` ;
- explicitation d'arguments ;
- orientation d'égalité ;
- preuve technique de `Real.rpow` strictement monotone.

Interdictions :

- changer le type mathématique d'un théorème ;
- ajouter normalité, Hermitianity de `T_d`, unitarité ou fidélité orientée ;
- ajouter une borne analytique ;
- remplacer le bloc `X.block` par `[2,4)` ;
- perdre l'identité de `X.zero` ;
- ajouter une prémisse provenant du papier.

Puis lancer un `lake build` ROOT complet et l'audit axiomes.

Retour obligatoire :

```text
METRIC_INERTIA_MODULE_COMPILED =
METRIC_INERTIA_ROOT_CERTIFIED =
THEOREM_TYPES_CHANGED =
HYPOTHESES_ADDED =
```

## 2. Audit externe direct de anthropics/zeta-23-lean

Le dépôt public de référence est :

```text
https://github.com/anthropics/zeta-23-lean
TAG = v1.0
```

Ne te fonde pas sur le papier : inspecte directement les sources Lean.

Audit ciblé obligatoire :

```text
Zeta23/LinAlg/PosIndex.lean
Zeta23/LinAlg/Sylvester.lean
Zeta23/LinAlg/Inertia.lean
Zeta23/LinAlg/RankTrace.lean
Zeta23/LinAlg/Weyl.lean
Zeta23/ZeroSide.lean
Zeta23/Analytic/RectangleLogDeriv.lean
AUDIT.md
lean-toolchain
lake-manifest.json
```

Confirmer les TYPES EXACTS pertinents, notamment :

```text
RHLinalg.posIndex
RHLinalg.negIndex
RHLinalg.finrank_le_posIndex_of_posDefOn
RHLinalg.posIndex_conj_le
RHLinalg.posIndex_add_le
RHLinalg.rank_trace_ineq
RHLinalg.weyl_posIndexAbove_le
RHLinalg.cauchySchwarz_count
Zeta23.ZeroSide.ZeroBlockData
Zeta23.ZeroSide.ZeroBlockData.posIndex_blockQ_le
```

Vérifier que ces objets sont génériques/non-RH avant toute utilisation.

Important :

```text
external Lean = v4.33.0-rc2
our Lean      = v4.31.0
```

Donc NE PAS ajouter le dépôt externe comme Lake dependency dans ce tour.

## 3. Règle de portage

Porter une source externe n'est autorisé QUE si tu trouves d'abord une chaîne S15 concrète de
la forme :

```text
CURRENT_THEOREM_A
+ CURRENT_THEOREM_B
-> exact input type of EXTERNAL_THEOREM
-> NEW DERIVED CURRENT STATEMENT
-> EXISTING CURRENT CONSUMER
```

Si aucun `EXISTING CURRENT CONSUMER` n'existe, NE PORTE RIEN.

Si un port devient réellement utile :

1. porter uniquement le minimum transitif nécessaire ;
2. conserver copyright/SPDX/Apache-2.0 attribution ;
3. adapter uniquement les API Lean 4.33 -> 4.31 ;
4. conserver les TYPES mathématiques ;
5. zéro axiom/sorry/admit ;
6. `#print axioms` ;
7. root build.

Le port complet de Zeta23 est interdit dans ce tour.

## 4. Nouvelle composition interne C6 — metric inertia readout

Ajouter C6 aux tentatives S15, sans remplacer C1-C5.

### C6-A : metric defect × same-event block

Utiliser :

```text
X.blockOperator_radial
X.radialDefect_ne_zero
X.blockMetricDefect_oppositeSigns
```

Chercher dans le dépôt courant un théorème EXISTANT qui consomme :

```text
- un défaut hermitien/diagonal de signes opposés ;
- une forme quadratique sur le même bloc ;
- un invariant de rang, déterminant, trace, énergie, index ou signature ;
- un objet Perron/carrier du même block ;
- un compteur W/N' du même cutoff.
```

Ne pas inventer ce pont.

### C6-B : exact relation to W

Tester si les théorèmes ACTUELS permettent de passer de :

```text
one identified off-line pair
-> one hyperbolic metric defect
```

à une contribution du même `W(T)` ou `rightHalfMultiplicityNat T`.

Une simple définition de somme directe ou de compteur n'est pas une nouvelle information et
ne vaut pas contradiction.

### C6-C : generic RHLinalg if and only if consumer exists

Si un vrai objet Hermitien courant `Q` et un vrai pull-back courant `Bᴴ Q B` apparaissent,
comparer son type à :

```lean
RHLinalg.posIndex_conj_le
```

Si un vrai `P+Q` courant possède déjà :

```text
P PSD
rank bound
Q Hermitian
posIndex bound
independent Frobenius/trace information
```

alors tester `RHLinalg.rank_trace_ineq`.

Sinon classer :

```text
EXTERNAL_RHLINALG_HAS_CURRENT_CONSUMER = false
```

et continuer S15 sans port.

## 5. Tentatives de fermeture RH

C1-C6 doivent être réellement composées, pas seulement listées.

Pour CHAQUE tentative :

```text
COMPOSITION_ID =
INPUT_A = exact theorem/type
INPUT_B = exact theorem/type
INPUT_C = exact theorem/type if needed
COMMON_ZERO =
COMMON_MIRROR =
COMMON_T =
COMMON_BLOCK =
COMMON_START_FINISH =
REWRITE_CHAIN =
DERIVED_STATEMENT =
NEXT_EXISTING_CONSUMER =
RESULT = DERIVED | TYPE_MISMATCH | NO_CONSUMER | EXACT_COUNTERMODEL | CONTRADICTION
```

Chercher explicitement une chaîne :

```text
hoff
-> ... all derived facts ...
-> False
```

Ne pas présélectionner la forme de `False`.

Les conclusions suivantes sont autorisées comme CONCLUSIONS si elles sont dérivées, jamais
comme prémisses :

```text
normality
internal naturality
oriented entry equality
W=0
N=N0
N'=0
D_right=0
boundary cancellation
```

## 6. Si aucune fermeture n'apparaît

Ne pas conclure qu'une nouvelle propriété est nécessaire.

Donner seulement :

```text
S15_CLOSURE_FOUND = false
CURRENT_STRATEGY_REFUTED = false   # sauf contre-modèle complet S0-S14
```

et la liste EXACTE des compositions tentées avec leurs sorties.

En particulier :

```text
NO_CONSUMER != REFUTATION
RHLINALG_NOT_APPLICABLE != REFUTATION
METRIC_DEFECT_COMPATIBLE_WITH_HOFF != REFUTATION
```

## 7. Si une fermeture apparaît

Alors :

1. écrire le théorème `hoff -> False` ;
2. compiler ;
3. universaliser avec les théorèmes existants ;
4. obtenir Mathlib `RiemannHypothesis` sans nouvelle prémisse ;
5. root build ;
6. axiom audit ;
7. commit/push main.

## 8. Rapport final

```text
START_HEAD =
FINAL_HEAD =
ROOT_FULL_BUILD =
SORRY =
ADMIT =
NEW_AXIOMS =

S0_S14_SAME_OBJECT_CERTIFIED =
S12_S13_ROOT_CERTIFIED =
METRIC_INERTIA_MODULE_COMPILED =
METRIC_INERTIA_ROOT_CERTIFIED =

ZETA23_V1_DIRECTLY_AUDITED =
ZETA23_GENERIC_LINALG_CERTIFIED_EXTERNALLY =
EXTERNAL_TOOLCHAIN_MISMATCH_CONFIRMED =
EXTERNAL_RHLINALG_HAS_CURRENT_CONSUMER =
EXTERNAL_FILES_PORTED =

C1_RESULT =
C2_RESULT =
C3_RESULT =
C4_RESULT =
C5_RESULT =
C6_RESULT =

HOFF_TO_FALSE_DERIVED =
RIEMANN_HYPOTHESIS_PROVED =
CURRENT_STRATEGY_REFUTED =
```
