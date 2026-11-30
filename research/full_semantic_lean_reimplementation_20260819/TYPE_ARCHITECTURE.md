# TYPE_ARCHITECTURE — la colonne vertébrale Lean réimplémentée

Date : 2026-08-19
Modules : `RhGapCriterion/Round27A…F`
Statut : compilés, `sorry = 0`, `admit = 0`, axiomes = `[propext, Classical.choice, Quot.sound]`.

## 0. Vue d'ensemble

```text
Round27A  LocalZeroContext            §§24–25   contexte zéro local RÉEL
          MirrorPairDefect            §§29–35   objet commun du couple
Round27B  SelectedPrimeBlock          §§47–48   deux ancrages réels
          BlockCrossOperator          §§45–52   tour/transport généralisés
Round27C  GlobalZeroPrimePartnership  §§37–41   partenariat global
          DecoupledZeroPrimeCapture   §§38,42   capture à 4 indices découplés
Round27D  CanonicalLocalizedZeroPrimePartnership  §§43–54  LE PORTEUR
Round27E  FiberedPartnershipTDD (P)   §§58–62   33 propriétés DU MÊME P
Round27F  audit du producteur         §§55–64   no-go compilés
```

## 1. `Round27A` — contexte local et défaut du couple

### `constellationHeightFiber (S T γ) : Finset ℂ`

La fibre de hauteur de la constellation : les membres de hauteur exactement `γ`.
C'est le contexte local que le §25 demande, et non une fenêtre de RANG.

### `LocalZeroContext (T)`

| champ | rôle sémantique |
|---|---|
| `zero` | le vrai membre (§28) |
| `height_lt` | appartenance à la constellation bornée (§24) |
| `members` | le contexte local |
| `members_eq` | le contexte EST la fibre de hauteur du membre |

Théorèmes clés (réparation du défaut A) :

```text
LocalZeroContext.zero_mem_members   : (L.zero : ℂ) ∈ L.members
LocalZeroContext.mirror_mem_members : (reflectConjZero L.zero : ℂ) ∈ L.members
LocalZeroContext.mem_members_height : ∀ z ∈ L.members, z.im = (L.zero:ℂ).im
LocalZeroContext.mem_members_isZero : ∀ z ∈ L.members, IsNontrivialZetaZero z
```

Contrairement à `Round26FR.carrier_pair_localizes_captured_true_pair`, l'appartenance porte
sur le contexte RÉELLEMENT utilisé.

### `MirrorPairDefect`

| champ | rôle |
|---|---|
| `zero`, `mirror` | le couple (§30) |
| `radial` | la **différence propre** signée (§35) |
| `verticalGap` | l'écart vertical interne (§33) |
| `mirror_eq`, `radial_eq`, `verticalGap_eq` | provenance |

Deux projections DISTINCTES, jamais identifiées :

```text
same_height                : (D.mirror:ℂ).im = (D.zero:ℂ).im          -- collision §31
verticalGap_eq_zero        : D.verticalGap = 0                        -- écart nul §33
mirror_radial              : (D.mirror:ℂ).re - 1/2 = -D.radial        -- radial §52
two_le_localContext_card   : D.radial ≠ 0 → 2 ≤ L.members.card        -- répétition §32
projections_never_identified : D.radial ≠ 0 → verticalGap = 0 ∧ radial ≠ verticalGap
```

Le dernier théorème est l'interdiction explicite exigée par l'audit F.

## 2. `Round27B` — bloc sélectionné et tour généralisée

### `SelectedPrimeBlock`

`pStart`, `pLen`, `2 ≤ pStart`, `0 < pLen`. Dérivés : `pEnd`, `ratio = p pEnd / p pStart`.

```text
one_lt_ratio    : 1 < B.ratio
rpow_injective  : Function.Injective (fun x => B.ratio ^ x)
```

`rpow_injective` est ce qui rend le bloc capable de TRANSPORTER la différence propre.

### Transport et opérateur généralisés

```text
blockHeightPhase B γ           = exp (-(γ log ratio) I)
BlockCrossTransport B ρ        = !![0, q(ratio,ρ); q(ratio,ρ⋆), 0]
BlockCrossOperator B ρ         = (blockHeightPhase B ρ.im)⁻¹ • BlockCrossTransport B ρ
blockCrossOperator_eq_radial   : = !![0, ratio^(-d); ratio^d, 0],  d = Re ρ − 1/2
```

Spécialisation historique : `terminalPrimeBlock = ⟨2,2⟩`, `ratio = crossBlockRatio = 11/5`,
`blockCrossOperator_terminal : BlockCrossOperator terminalPrimeBlock ρ = TrueZeroReflectedCrossOperator ρ`
(par `rfl`). Rien n'est perdu de l'ancienne architecture.

### Le théorème d'indépendance de bloc (réparation du défaut D)

```lean
blockCrossOperator_orientedFidelity_iff_critical (B) (ρ) :
    (BlockCrossOperator B ρ 0 1 = BlockCrossOperator B ρ 1 0) ↔ ρ.re = 1/2
```

Le bloc `[2,4)` n'a AUCUN privilège. L'audit demandait soit une loi de sélection, soit une
généralisation ; la généralisation est faite, et elle prouve en prime que le choix du bloc est
mathématiquement immatériel.

Plus l'algèbre complète généralisée : involution, adjoint, `T T†`, `T† T`, produit hors
diagonale égal à `1`.

## 3. `Round27C` — partenariat global et découplage des rangs

### `GlobalZeroPrimePartnership`

Un seul champ de données (`source`) plus sa canonicité. Théorèmes :
`reconstructs_prime_history`, `MZ_eq_M`, `factors_through_zero_channel`.
**Aucun indice, aucune fenêtre** : le §38 est respecté au niveau du type.

### `DecoupledZeroPrimeCapture` (réparation du défaut B)

Quatre indices indépendants : `zeroStart`, `zeroLength`, `primeStart`, `primeLength`.

```lean
decoupled_capture_indices_are_free :
    ∀ T zs zl ps pl, ∃ C, C.zeroStart = zs ∧ C.zeroLength = zl
                        ∧ C.primeStart = ps ∧ C.primeLength = pl
decoupled_primeSide_independent_of_zero_window : ...  -- réparation du défaut C
decoupled_zeroSide_independent_of_prime_window : ...
```

Le second théorème énonce comme un FAIT ce que l'audit reprochait de dissimuler :
`encodeZeroGrammar` consomme la source GLOBALE, pas la fenêtre locale.

## 4. `Round27D` — le porteur unique

`CanonicalLocalizedZeroPrimePartnership (T)` réunit `global`, `context`, `capture`, `block`,
`defect`, les deux carriers et les deux fibres, avec des champs de SOUDURE :

```text
capture_source : capture.source = global.source
capture_height : capture.height = T
defect_zero    : defect.zero    = context.zero
block_start    : block.pStart   = capture.primeStart     -- BLOCK-IDENTITY
block_len      : block.pLen     = capture.primeLength    -- BLOCK-IDENTITY
directCarrier_eq / reflectedCarrier_eq / directFiber_eq / reflectedFiber_eq
```

### Les six tests structuraux obligatoires

| test | théorème |
|---|---|
| RANK-DECOUPLING | `decoupled_capture_indices_are_free` (27C) |
| WINDOW-MEMBERSHIP | `localizes_true_pair` |
| BLOCK-IDENTITY | `block_identity` |
| GRAMMAR-IDENTITY | `directCarrier_state_from_primeSide`, `orientedIndicator_from_primeSide`, `directCarrier_signedTransition_from_primeSide`, `block_entry_from_primeSide`, `block_exit_from_primeSide`, `block_grammatical_return` |
| DEFECT-PERSISTENCE | `operator_zero_one_eq_defect`, `operator_one_zero_eq_defect`, `radial_defect_recovered_from_operator`, `defect_two_manifestations` |
| SAME-P-DEPENDENCY | `fiberedPartnershipTDDMinusFidelity_holds` (27E) |

### La chaîne de persistance (réparation du défaut G)

```text
MirrorPairDefect                       (27A, champ `defect`)
  → manifestation constellation         two_le_localContext_card / pair_mem_localContext
  → partenariat localisé                defect_zero
  → bloc + ancrages                     block_start / block_len / block_identity
  → tour harmonique                     canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio
  → carriers direct/réfléchi            direct_holonomy / reflected_holonomy
  → transport orienté                   transport_eq_branch_holonomies
  → manifestation radiale               operator_zero_one_eq_defect / operator_one_zero_eq_defect
  → injectivité                         radial_defect_recovered_from_operator
```

Chaque flèche est un théorème ou une projection typée.

## 5. `Round27E` — le TDD dépendant

```lean
structure FiberedPartnershipTDD {T} (P : CanonicalLocalizedZeroPrimePartnership T) : Prop
```

**Exactement 33 champs.** Le SUJET est le paramètre `P` ; l'identité du porteur n'est pas une
34e propriété. Chaque champ mentionne `P`.

* champs 1–32 : `fiberedPartnershipTDDMinusFidelity_holds` les prouve tous, sans hypothèse ;
* champ 33 : `orientedFidelitySurface : P.operator 0 1 = P.operator 1 0`, ouvert.

Fermeture :

```lean
riemannHypothesis_of_fiberedPartnershipTDD
    (H : ∀ ρ B zs zl, FiberedPartnershipTDD (canonicalLocalizedPartnership ρ B zs zl))
  : RiemannHypothesis
```

Un seul argument, `EXTERNAL_CLOSURE_PREMISE_COUNT = 0`.

Sondes : `fidelity_is_strictly_necessary_for_partnership`, `field33_iff_critical`,
`minusFidelity_carries_no_terminal_force`.

### Note d'honnêteté

Trois rôles (13, 14, 20) reposent sur des faits de grammaire universels. Ils sont énoncés en
deux temps : la projection qui identifie l'objet de `P` concerné, puis le fait grammatical sur
cet objet. Ils sont donc des propriétés de `P` — sans exagérer leur force.

## 6. `Round27F` — audit du producteur

Voir `FIELD_33_PRODUCER_AUDIT.md`.
