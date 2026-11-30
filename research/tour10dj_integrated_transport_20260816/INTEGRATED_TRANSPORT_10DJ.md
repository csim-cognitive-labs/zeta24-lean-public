# Tour 10DJ — expérience terminale INTÉGRÉE du transport de vrai zéro

Module unique : `formalization/rh_gap_criterion/RhGapCriterion/Round26EDTrueZeroFullRigidityIntegration.lean`
(importé par `RhGapCriterion.lean`, `lake build RhGapCriterion` OK, `#print axioms` =
`[propext, Classical.choice, Quot.sound]` sur toute la chaîne, 0 `sorry`, 0 `admit`,
0 nouvel axiome).

Cible conservée : `TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION` / `IntrinsicZeroTransportCore`.
Aucun budget, aucune nouvelle reformulation de RH, aucun pivot vers `ChebyshevExponentFamily`.

---

## 1. L'objet intégré construit

```text
Cρ      := reflectedRowCoeff ρ                                    (Round26AV)
Zρ(x)   := nontrivialZeroResidueTerm x ρ / x^(1/2)                (§A, nouveau)
        =  Cρ * x^(ρ - 1/2)                                       centeredTrueZeroRow_eq
Returnρ(M,N) := Zρ(p M) / Zρ(p N)
        =  towerCharacter (p N / p M) ρ                           trueZeroReturnTransport_eq
Grammar(M,N) := ∏_{Ico M N} (1 - 2·cross n) = σM·σN               (Round26DF)
QReturnρ(M,N) := Grammar · Returnρ
        =  twistedTowerCharacter N ρ / twistedTowerCharacter M ρ   trueZeroQReturn_eq
```

Le carrier n'est jamais posé comme `Tr.T := twistedTowerCharacter` : il est défini par
`trueZeroCarrier ρ n = σ n · Zρ(1) / Zρ(p n)` et son égalité à la tour tordue est un
THÉORÈME (`trueZeroCarrier_eq`).

## 2. Résultat principal — la cible EA est coupée en deux, proprement

```text
trueZeroTransportCore ρ : IntrinsicZeroTransportCore              -- EXHIBÉ
trueZeroCarrier_realizes_harmonic_tower_modulus                   -- PROUVÉ, inconditionnel
trueZeroCarrier_realizesPrimeHolonomy_iff : ... ↔ (ρ:ℂ).re = 1/2  -- PROUVÉ équivalent
trueZeroTarget_content : (clause1 ∧ clause2) ↔ (ρ:ℂ).re = 1/2
```

Ce que `Round26EA` laissait ouvert (« EXHIBER le carrier depuis les vrais zéros ») est
FAIT. La moitié `RealizesHarmonicTowerModulus` de la cible est acquise sans hypothèse.
Toute la charge restante est dans le SEUL conjoint `RealizesPrimeHolonomyUpToUnitPhase`,
et ce conjoint est ici démontré exactement équivalent à `Re ρ = 1/2` — avec le carrier
réellement construit, non plus avec un carrier hypothétique.

## 3. La cause structurelle, prouvée et non postulée

`Cρ = reflectedRowCoeff ρ` est le SEUL point de toute la chaîne où `IsNontrivialZetaZero ρ`
est réellement consommé (via `zetaZeroMultiplicity_pos`). Et c'est exactement le facteur
qui s'annule dans le quotient de retour (`trueZeroReturnTransport_eq`, `only_zerohood_input`).

`integrated_system_is_zerohood_free` rejoue le système ENTIER — bloc grammatical, loi de
rayon, réciprocité sous réflexion, comportement en `m`, énergie réfléchie — sur un point
ARBITRAIRE `z : ℂ`. Tout vaut à l'identique. `off_line_countermodel` /
`critical_countermodel` exhibent `z = 1/2 + δ + iγ` et `z = 1/2 + iγ`, qui ne sont pas des
zéros et satisfont respectivement rayon ≠ 1 et rayon = 1 sur tous les blocs.

```text
IDENTITÉ ALGÉBRIQUE                       = tout le graphe §1 (vaut pour tout z ∈ ℂ)
CONTRAINTE ARITHMÉTIQUE INDÉPENDANTE      = aucune sur le rayon (voir §5)
PROPRIÉTÉ SPÉCIFIQUE AUX VRAIS ZÉROS      = Cρ ≠ 0, et rien d'autre
```

## 4. Étages `p^m` : le `PRIME_POWER_INTERVAL` de EA existe réellement

`trueZeroPrimePowerIntervalWeld` (4 faits simultanés, mêmes données, aucune hypothèse
asymptotique) :

```text
Zρ(1) / Zρ(p_n^m)  =  towerCharacter(p n, ρ)^m        (via towerCharacter_pow)
Λ(p_n^m)           =  log p n
primePowerWeight(p_n^m) = 1/m                          (ExplicitFormulaBridge)
log · primePowerWeight  = Λ                            (log_mul_primePowerWeight)
```

`explicitFormulaBridge_at_p` instancie en plus les ponts d'Abel `ψ ↔ Π` et
`PiMangoldt_eq_PiWeighted` à la MÊME position première `p n`. L'entier `m` du côté premier
et l'exposant `m` du côté spectral sont le même entier. Verdict : la structure d'étages
annoncée par EA est REELLE ; elle est une identité, pas une contrainte.

## 5. Audit du dépôt — quelles rigidités existantes agissent sur CE transport

| propriété demandée | théorème existant | agit sur le rayon ? |
|---|---|---|
| holonomie finie | `prod_one_sub_two_cross`, `abs_prod_one_sub_two_cross` | NON — `norm_trueZeroQReturn` prouve que le facteur grammatical est invisible dans le module |
| fermeture de bloc / entrée-sortie d'intervalle | `twistedTowerCharacter_block(_prod)`, `twistedTower_ratio` | NON — identités exactes |
| invariance de changement d'étage | `towerCharacter_pow` | NON — identité |
| compatibilité prime ↔ prime-power | `trueZeroPrimePowerIntervalWeld` (ce tour) | NON — identité |
| conservation de module sous réflexion | `twistedTowerCharacter_reflect`, `norm_trueZeroQReturn_mul_reflect` | NON — symétrie (produit = 1 des deux côtés) |
| non-compensation réfléchie | `reflectedPairEnergy_nonneg`, `energyBaseTwo_le` | NON — ce sont des bornes INFÉRIEURES |
| retour de module 1 | `norm_twistedTower_ratio_eq_one_iff`, `GrammarSpectralTransportCompatibility` | DÉTECTEUR (équivalent à la conclusion) |
| égalité de deux réalisations | `intrinsic_transport_weld_forces_critical_line` | consomme `TowerTransportBounded`, hypothèse |
| compatibilité zéro ↔ prime | `primeGapMidpointError_eq_left_right_rest` | seule vraie relation à deux côtés — voir §6 |

Balayage exhaustif : toute inégalité compilée sur `reflectedPairEnergy` /
`totalReflectedPairEnergy` est une MINORATION (`_nonneg`, `energyBaseTwo_le`,
`_le_totalReflectedPairEnergy`, `_ge_card_nsmul`). La seule majoration du dépôt est
`PrimeChannelEnergyBounded`, qui est une DÉFINITION et reste interdite comme prémisse.
Aucune borne, d'aucune sorte, n'est compilée sur `reflectedPairRestPrimitive`.

Tout théorème du dépôt qui CONCLUT `re = 1/2` consomme en hypothèse un effondrement radial
déjà équivalent (`reflectedPairRatio` égal à deux échelles, égalité de caractères d'échelle,
`ZeroSideChannelSubexponential`, `TowerTransportBounded`).

## 6. La flèche exacte absente

```text
OBJET X   primeGapMidpointError j                            (quantité premiÈRE réelle)
   ↓      Round26DF.primeGapMidpointError_eq_left_right_rest  (théorème existant, hors ligne)
OBJET Y   LEFT(ρ) + RIGHT(ρ) + REST(ρ)                        (décomposition côté zéros)
   ↓      Round26AV / Round26DH / Round26DN                   (théorèmes existants)
OBJET Z   ‖QReturnρ(M,N)‖ = (p N / p M)^(-(β - 1/2))          (rayon du transport)
   ↓
[FLÈCHE EXACTE ABSENTE]  une MAJORATION de REST(ρ) sur les positions p j
   ↓
contrainte de rayon      β = 1/2
```

1. **Information déjà présente avant la flèche** : l'identité exacte à deux côtés de la
   MÊME quantité réelle `primeGapMidpointError j` ; la positivité de l'énergie réfléchie à
   chaque étage sans compensation possible ; le télescopage grammatical de module 1 ; le
   support arithmétique exact `p^m` avec poids `1/m`.
2. **Information qui devrait sortir après la flèche** : une majoration de
   `primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j)` uniforme en `j`, qui empêche
   REST d'absorber la croissance géométrique de LEFT/RIGHT en `(p j)^β`.
3. **Objets présents des deux côtés** : `p j` (position première réelle), `ρ` (vrai zéro),
   `primitiveThetaPart`, `chebyshevθ`. La flèche ne manque pas d'objets : elle manque
   d'inégalité.
4. **Pourquoi aucun théorème actuel ne la réalise** : toutes les inégalités compilées du
   corpus sur cette famille sont des minorations (§5) ; `Round26AL` montre que la seule
   arête restante est la sous-exponentialité du RESTE ÉTIQUETÉ, et
   `ReflectedPairRestSubexponential` n'est démontrée nulle part ; le réaudit 10AX avait
   déjà établi que la rigidité `ψ` hors ligne se résout dans REST.

La rigidité finale n'apparaît PAS lorsque toutes les structures sont instanciées
simultanément : le graphe §1 est intégralement une identité algébrique valable pour tout
point du plan, et les seules relations à deux côtés du dépôt (Chebyshev §6) laissent un
terme REST non majoré.

## 7. Verdict

```text
CENTERED_TRUE_ZERO_ROW_CONSTRUCTED               = true
TRUE_ZERO_RETURN_CONSTRUCTED                     = true
TRUE_ZERO_RETURN_EQUALS_TOWER_CHARACTER          = true
GRAMMAR_HOLONOMY_ATTACHED                        = true
TRUE_ZERO_Q_BLOCK_EQUALS_TWISTED_Q_RATIO         = true
PRIME_POWER_LEVELS_REALIZED                      = true
EXPLICIT_FORMULA_PRIME_POWER_LINK                = true
REFLECTED_TRUE_ZERO_RETURN_CONSTRUCTED           = true
REFLECTION_RECIPROCAL_RADIUS_PROVED              = true
REFLECTED_PAIR_ENERGY_INSTANTIATED               = true
CHEBYSHEV_LINK_ON_SAME_TRANSPORT                 = true   (hors ligne seulement)
INTRINSIC_ZERO_TRANSPORT_CORE_INSTANTIATED       = true
ALL_EXISTING_RIGIDITIES_CROSS_TESTED             = true
INDEPENDENT_RADIUS_CONSTRAINT_FOUND              = false
OFF_LINE_CONFIGURATION_CONTRADICTION             = false
TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION_PROVED = false
RIEMANN_HYPOTHESIS_PROVED                        = false
```

Premier point qui NE compile PAS : aucun — les treize premiers indicateurs sont compilés.
Ce qui n'existe pas est l'énoncé de la flèche §6 (majoration de REST), qui n'est pas
transformé ici en nouveau `Budget`.
