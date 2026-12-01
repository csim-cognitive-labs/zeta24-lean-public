# Audit de réutilisation Lean — anthropics/zeta-23-lean

Date : 2026-08-22

## Gouvernance

Cet audit NE CHANGE PAS la stratégie active S0-S15.

```text
ACTIVE_WORKSTREAM = CURRENT_SEMANTIC_MASTER_COMPLETION
EXTERNAL_REPO = anthropics/zeta-23-lean
EXTERNAL_TAG_AUDITED = v1.0
EXTERNAL_RESULTS_ACTIVE_AS_PREMISES = false
```

Les objets externes ne sont admissibles dans le workstream courant que si leur type est :

1. mathématiquement indépendant de RH ;
2. directement consommable par un objet S0-S14 du même cas ;
3. porté/compilé dans notre toolchain sans changement de type mathématique.

## Certification externe vérifiée

Le dépôt public contient un audit reproductible. Au tag `v1.0` :

```text
Lean = v4.33.0-rc2
Mathlib = 51e6992efd06126df61a496bebf8f49482a4e129
Zeta23 sources: no sorry
new project axioms: 0
#print axioms on audited theorems = [propext, Classical.choice, Quot.sound]
comparator/kernel replay = reported successful
```

Notre formalisation RH utilise actuellement Lean `v4.31.0`. Un import Lake direct du projet
externe n'est donc PAS considéré comme une réutilisation sûre. Toute réutilisation active doit
porter le minimum de sources nécessaire et recompiler sous notre toolchain.

## Briques génériques réellement réutilisables

### A. `Zeta23/LinAlg/PosIndex.lean`

Namespace `RHLinalg`, sans zêta :

```text
posIndex
negIndex
posIndexAbove
posIndex_eq_rank_of_posSemidef
rtrace
frobSq
rtrace_eq_sum_eigenvalues
frobSq_hermitian_eq_sum_sq_eigenvalues
```

Classification : `PORTABLE_GENERIC_LEAN`.

### B. `Zeta23/LinAlg/Sylvester.lean`

```text
hermForm
PosDefOn
finrank_le_posIndex_of_posDefOn
posDefOn_range_hermPosPart
hermForm_le_of_eigenvalues_le
```

Classification : `PORTABLE_GENERIC_LEAN`.

### C. `Zeta23/LinAlg/Inertia.lean`

```lean
posIndex_conj_le {Q} (hQ) (B) :
  posIndex (isHermitian_conjTranspose_mul_mul B hQ) <= posIndex hQ
```

C'est l'inertie sous pull-back `Bᴴ Q B`. Le fichier contient aussi `posIndex_add_le`.

Classification : `PORTABLE_GENERIC_LEAN`.

### D. `Zeta23/LinAlg/RankTrace.lean`

Théorème principal :

```text
P PSD
rank P <= r
Q Hermitian
posIndex Q <= b
c > 0
----------------------------------------
c*rtrace(P) - c^2/4*r + 2c*rtrace(Q) - c^2*b <= frobSq(P+Q)
```

Classification : `PORTABLE_GENERIC_LEAN`.

### E. `Zeta23/LinAlg/Weyl.lean`

```text
weyl_posIndexAbove_le
cauchySchwarz_count
```

Classification : `PORTABLE_GENERIC_LEAN`, aucun consommateur S15 identifié à ce stade.

### F. `Zeta23/ZeroSide.lean` — couche abstraite

Le début du fichier est explicitement zêta-free et définit `ZeroBlockData` :

```text
m : multiplicity
v : evaluation vector
sigma : involution
m_sigma : multiplicity preserved
v_sigma : reflected vector = conjugate vector
PairReps : one representative per off-line pair
```

Il démontre notamment :

```text
sum_split
pair_term
onPart_posSemidef
rePart_posSemidef
imPart_posSemidef
posIndex_sub_le_rank
posIndex_blockA_le
blockP_posSemidef
rank_blockP_le
posIndex_blockQ_le
```

Le point important : `posIndex_blockQ_le` est un MAJORANT sous pull-back. Il ne garantit pas
qu'une paire déterminée reste visible comme une direction d'inertie après une compression
arbitraire. Il ne ferme donc pas S15 à lui seul.

Classification : `PORTABLE_ABSTRACT_PAIR_MODEL`, reserve.

### G. `Zeta23/Analytic/RectangleLogDeriv.lean`

Contient un principe de l'argument pondéré générique et le calcul de résidus sur rectangles.
Notre S14 possède déjà des identités exactes spécialisées au demi-plan droit. Aucun besoin de
port immédiat.

Classification : `ALREADY_COVERED_BY_CURRENT_S14`.

## Nouvelle conséquence interne activée, sans import externe

Le papier a suggéré de regarder l'inertie d'une paire hors ligne. Notre S8 possède déjà un
objet plus local :

```text
T_d = [[0,R^-d],[R^d,0]],  R>1.
```

Nous avons donc ajouté, depuis NOS théorèmes seulement :

```text
M_d := T_dᴴ T_d - I
    = diag(R^(2d)-1, R^(-2d)-1).
```

Sous `d != 0`, les deux coordonnées diagonales ont des signes opposés. Sur le
`FullyAlignedSameEventContext`, `d = Re(rho)-1/2` et `offLine` fournit exactement `d != 0`.

Fichier :

```text
SemanticTransportClosure20260821/FullyAlignedMetricInertiaReadout.lean
```

Cette brique est une CONSEQUENCE de S8, pas une nouvelle hypothèse et pas une nouvelle route.

## Test de fermeture actuel

La nouvelle donnée locale donne :

```text
offLine -> same-event hyperbolic metric defect
```

Mais aucune contradiction n'en découle encore. Pour utiliser les outils `RHLinalg`, il faut
un pont EXISTANT vers un objet Hermitien global/prime-side du même cas, par exemple un vrai
pull-back ou une vraie identité trace/Frobenius. Aucun tel pont n'est supposé.

Donc :

```text
ZETA23_GENERIC_LINALG_REUSABLE = true
DIRECT_LAKE_IMPORT_SAFE = false
MINIMAL_PORT_JUSTIFIED_NOW = false
METRIC_INERTIA_READOUT_ADDED_FROM_OUR_S8 = true
EXTERNAL_THEOREM_CLOSES_RH_DIRECTLY = false
CURRENT_STRATEGY_REFUTED = false
```

## Règle pour le tour S15

Codex doit d'abord rechercher un consommateur réel de `blockMetricDefect_oppositeSigns` dans
le corpus courant. Si un consommateur exige seulement `posIndex`, Sylvester ou l'inertie sous
pull-back, alors seulement le minimum `RHLinalg` nécessaire peut être porté sous Lean 4.31,
avec conservation exacte des types mathématiques et des notices Apache-2.0.

Ne pas porter le projet Zeta23 complet et ne pas activer son argument asymptotique dans ce
tour.
