# Tour 10AI — RAPPORT — Reconstruction fondationnelle : audit de fidélité

```text
STARTING_MAIN_SHA = 443860583f24d22af14ba909ff9b2da94bb98894
REMOTE_MAIN_SHA   = 443860583f24d22af14ba909ff9b2da94bb98894
LOCAL_REMOTE_MATCH = true
GIT_STATUS_SHORT   = clean at start

SEMANTIC_ARCHITECTURE     = FROZEN_AND_STRONG
CURRENT_MATHEMATICAL_NODE = MATH-R0/R1
SIGNED_CROSS_UPPER_BOUND_TOUCHED = false
RIEMANN_HYPOTHESIS_COMPILED = false
```

## 1. Résultat central

La perte de rigidité est localisée **exactement**, et elle l'est **par preuve**,
pas par expérience :

```text
FIRST_UNCERTIFIED_MAP   = sourceZeroChannel  (la TOUTE PREMIÈRE flèche)
FIRST_PROVABLY_LOSSY_MAP = sourceZeroChannel  (non-injectivité COMPILÉE)
```

Elle ne vient d'aucune des opérations que la doctrine soupçonnait (plancher
entier, fenêtre finie, projection ℂ→ℝ, somme). Elle vient de la **bonne
formation absente du type `ZeroSource`**.

## 2. Audit de `ZeroSource` (§5 de la mission)

`ZeroSource` (`PrimeDeterminedZeroCompleteGrammar.lean:79`) a exactement deux
champs et **aucune** condition de bonne formation :

```text
member : ℂ → Prop
mult   : ℂ → ℕ
```

Vérification champ par champ, sur le TYPE réel et non sur les commentaires :

```text
¬ member ρ → mult ρ = 0                  ABSENT DU TYPE
member ρ → 0 < mult ρ                    ABSENT DU TYPE
local finiteness by height               ABSENT DU TYPE
closure under conjugation                ABSENT DU TYPE
closure under ρ ↦ 1 - conj ρ             ABSENT DU TYPE
multiplicity compatibility w/ symmetries ABSENT DU TYPE
```

La finitude locale est traitée AILLEURS, par totalisation : `zeroHeightFinset`
vaut `∅` si l'ensemble n'est pas fini. Ce n'est pas une hypothèse, c'est un
défaut silencieux.

## 3. Les deux théorèmes de perte (compilés ce tour)

Module : `formalization/rh_gap_criterion/RhGapCriterion/ZeroSourceFidelityAudit.lean`

### 3.1 Le canal est aveugle aux membres de multiplicité nulle

```text
sourceZeroChannel_adjoin_null_member :
  S.mult w = 0 →
  ∀ x, sourceZeroChannel ⟨fun ρ => S.member ρ ∨ ρ = w, S.mult⟩ x
     = sourceZeroChannel S x
```

Le terme de résidu d'un point de multiplicité nulle est nul ; la somme ne bouge
pas. Mais le prédicat `member`, lui, a changé — et rien dans le type ne
l'interdit.

Témoin concret, **le pôle lui-même** : `1` n'est jamais un zéro non trivial (le
troisième conjoint de `IsNontrivialZetaZero` est `ρ ≠ 1`), donc
`canonicalZetaZeroSource.mult 1 = 0`. Déclarer `1` membre de la source canonique
donne une source DIFFÉRENTE au canal IDENTIQUE.

D'où, compilés :

```text
sourceZeroChannel_not_injective  : ¬ Function.Injective sourceZeroChannel
encodeZeroGrammar_not_injective  : ∀ n k, ¬ Injective (encodeZeroGrammar · n k)
```

`ENCODE_ZERO_GRAMMAR_INJECTIVE` n'est donc pas seulement `NOT_PROVED` comme
l'écrivaient les maîtres : il est **FAUX** sur le type entier. C'est une
correction de statut, obtenue par preuve.

### 3.2 Le porteur brut de constellation est aveugle à TOUTE la multiplicité

`CLAUDE.md` §12 propose de réutiliser les champs bruts de constellation comme
matière première du porteur fidèle. C'est impossible tel quel :

```text
zeroHeightSet_ignores_mult                       : rfl
zeroOrderedMembers_ignores_mult                  : rfl
zeroConstellationWindow_blind_to_multiplicity    : rfl
zeroConstellationWindowHeights_blind_to_multiplicity : rfl
zeroConstellationWindowGaps_blind_to_multiplicity    : rfl
zeroCountUpTo_blind_to_multiplicity              : rfl
```

Universels en `S`, `g`, `T`, `n`, `k`, sans hypothèse, par `rfl` : `zeroHeightSet`
ne lit que `member`. Et cette cécité **survit à la normalisation**
(`isNormalizedZeroSource_double_mult`) : doubler la multiplicité d'une source
normalisée redonne une source normalisée de constellation identique.

### 3.3 Le diagnostic exact

```text
sourceZeroChannel        lit mult,   aveugle aux membres de multiplicité nulle
zeroConstellationWindow  lit member, aveugle à TOUTE la multiplicité
```

**Aucun des deux porteurs existants ne transporte `Z_FULL` en entier**, et leurs
cécités sont complémentaires. C'est le contenu formel de `MATH-R0`.

## 4. La réparation minimale (Prop, pas structure)

Conformément à `CLAUDE.md` §14, aucune nouvelle structure n'est créée. La
condition manquante est une `Prop` sur le type existant :

```text
IsNormalizedZeroSource S : Prop := ∀ ρ, S.member ρ ↔ 0 < S.mult ρ
```

Dossier §14 :

```text
NEW_OBJECT_NAME = IsNormalizedZeroSource
EXISTING_TYPES_AUDITED = true — aucun prédicat équivalent n'existe dans le dépôt
WHY_A_RELATION_PROP_IS_SUFFICIENT = elle suffit ; aucune structure n'est requise
CONTIENT ρ.re = 1/2 / RH / zeroMemberState = NON
KNOWN_FOR_CANONICAL_SOURCE = PROVED (isNormalizedZeroSource_canonical)
INDEPENDENT_OF_RH = true (ne mentionne que member et mult)
NEEDED_FOR_THEOREM = true (elle élimine exactement le noyau du §3.1)
```

Conséquence compilée, et c'est la simplification structurelle du tour :

```text
normalized_eq_of_mult_eq :
  IsNormalizedZeroSource S → IsNormalizedZeroSource S' → S.mult = S'.mult → S = S'
```

> **Sur la classe normalisée, `Z_FULL` se réduit à la seule fonction
> `mult : ℂ → ℕ`.** Le champ `member` est redondant.

C'est la bonne définition de `Z_FULL` pour `MATH-R0`, et elle ne coûte aucun
type nouveau.

## 5. Registre de fidélité (§9 CLAUDE.md / §11 stratégie mathématique)

`INJ` = injective prouvée, `LI` = inverse à gauche, `KER` = noyau caractérisé.

| MAP | INJ | LI | KER | floor | ℂ→ℝ | Σ/∫ | perte propre à cette flèche |
|---|---|---|---|---|---|---|---|
| `sourceZeroChannel` | **FALSE (prouvé)** | non | **partiel (prouvé)** | non | non | Σ | membres de multiplicité nulle ; sommabilité non exigée |
| `sourceSmoothedZeroFormula` | non | non | non | non | non | + | aucune (bijection affine en le canal) |
| `sourceSmoothedZeroPrimitive` | non | non | non | non | non | × | aucune pour `x ≠ 0` |
| `sourcePsiRecovered` | non | non | non | **OUI** | non | − | n'échantillonne qu'aux entiers |
| `sourcePiMangoldt` | non | non | non | via ψ | **OUI** | ∫ | **partie imaginaire jetée** |
| `sourcePrimeCountReal` | non | non | non | via ψ | via π | Σ μ | aucune nouvelle |
| `sourcePrimeCount` | non | non | non | **OUI (entier)** | — | — | tout le sous-entier |
| `sourcePrimePosition` | non | non | non | via count | — | — | aucune nouvelle |
| `sourcePrimeGap` | non | non | non | via pos | — | — | valeur absolue de position |
| `encodeZeroGrammar` | **FALSE (prouvé)** | non | non | via count | — | — | hérite de tout |

```text
RIGIDITY_MAP_LEDGER_COMPLETE = true
```

Noter les deux pertes qui n'avaient jamais été nommées : **la partie imaginaire
est jetée en `sourcePiMangoldt`** (`.re`), et **la sommabilité n'est jamais
exigée** — `tsum` de Mathlib vaut `0` sur une famille non sommable, donc toute
source non sommable a le canal d'une source vide. Ce second point est identifié
mais **non prouvé** ici : il exige une source non sommable explicite, ce qui n'a
pas été construit. Statut honnête : `SUMMABILITY_KERNEL = IDENTIFIED_NOT_PROVED`.

## 6. Direction P_FULL → Z_FULL (§3 de la mission)

Auditée, non redémontrée. Graphe effectivement compilé :

```text
P_FULL
→ primeEulerProduct
→ IsPrimeDeterminedZetaContinuation F
→ primes_determine_zeta_meromorphic_continuation   (F = ζ hors 1)
→ primes_determine_nontrivial_zero_multiset        (mêmes zéros, mêmes mult.)
→ primeDeterminedZeroMember_eq                     (funext/propext sur member)
→ primeDeterminedZeroMultiplicity_eq               (égalité sur ℂ TOUT ENTIER)
→ primeDeterminedZeroSource_eq_canonical           (égalité de ZeroSource)
→ prime_determined_any_zero_source_object_eq       (congrArg : tout objet dérivé)
```

```text
P_TO_Z_RIGIDITY = FULL
```

Point important pour la suite : cette direction transporte les DEUX champs
(`member` par `primeDeterminedZeroMember_eq`, `mult` par
`primeDeterminedZeroMultiplicity_eq`, cette dernière normalisée sur ℂ entier).
Elle est donc compatible avec `IsNormalizedZeroSource` sans retouche.

## 7. Classement de `P_FULL` (§6 de la mission)

| candidat | détermine ζ | détermine ZeroSource | récupérable depuis Z | arrondi | perte connue |
|---|---|---|---|---|---|
| P-1 `p / piCount / gnat` | non prouvé seul | non | oui (canonique) | **oui** | tout le sous-entier |
| P-2 Mangoldt / ψ / θ | oui (via Euler) | oui | oui | non | aucune connue |
| P-3 `primeEulerProduct` | **oui** | oui | non prouvé | non | aucune connue |
| P-4 `IsPrimeDeterminedZetaContinuation F` | **oui, par hypothèse** | **oui, compilé** | non prouvé | non | aucune connue |

```text
P_FULL_CANDIDATE_RANKING = P-4 > P-3 > P-2 > P-1
P_FULL_CANDIDATE = IsPrimeDeterminedZetaContinuation  (porte le théorème central)
Z_FULL_CANDIDATE = ZeroSource + IsNormalizedZeroSource ≃ mult : ℂ → ℕ
```

`(count,pos,gap)` (P-1) est le plus faible des quatre : c'est le seul qui passe
par un plancher entier. Il ne doit plus être appelé `P_FULL`.

## 8. Expérience E-F1 — profil par étage (pré-enregistrée)

`PREREGISTRATION.md` écrit avant tout calcul ; `stage_profile.py` ;
`stage_profile_results.json`. 15 paires OFF / ON1 apparié (multiplicity-matched),
domaine honnête `x ≤ 211` repris de 10AH.

Contrôle de cohérence prédit avant calcul : `Δ_L1 ≡ Δ_L2` — **confirmé**.

```text
LSD par étage (L1 canal … L6 primeCountReal) : 0.0 partout
REVERSE_LSD par étage                        : 0.0 partout  (pas de biais du critère)
FIRST_LEVEL_WHERE_DIFFERENCE_DISAPPEARS      : aucun — la différence
                                               SURVIT jusqu'à L6 pour les 15 OFF
                                               ET pour les 15 contrôles ON
```

Lecture obligatoire : la différence ne disparaît nulle part ; simplement, le
contrôle ON apparié est détecté **exactement comme** le OFF. À tous les étages,
y compris le canal brut avant tout arrondi, le porteur détecte la
**non-canonicité**, pas la **ligne**.

C'est l'issue pré-enregistrée §8 « LSD(L1) ≈ 0 », dont le pré-enregistrement dit
qu'elle est un résultat négatif fort.

### 8.1 Pourquoi — forme close observée

Le rapport des amplitudes OFF/ON suit

```text
sup|Δ_OFF| / sup|Δ_ON|  ≈  cosh((β − 1/2) · log x_sup)
```

vérifié sur les 15 configurations : erreur relative `2·10⁻⁷` à β=0.501,
`1·10⁻³` à β=0.55, `2·10⁻²` à β=0.75.

Statut : **OBSERVATION NUMÉRIQUE + explication heuristique**
(`x^β + x^{1−β} = 2x^{1/2} cosh((β−1/2) log x)`), ni théorème ni conjecture
promue. Aucune preuve Lean ne s'appuie dessus.

Conséquence qualitative : la sensibilité à la sortie de ligne est **d'ordre
deux** en `(β − 1/2)`, le contrôle ON apparié reproduisant tout le premier ordre.
C'est l'explication exacte du `LSD = 0` de 10AH pour `|β−1/2| ≤ 0.15`, et elle
montre que **remonter en amont dans la chaîne n'achète aucune spécificité de
ligne** — la compression n'était pas la coupable.

### 8.2 Ce que E-F1 ne dit pas

Il ne dit pas que le canal n'est pas injectif sur la classe normalisée : les
différences survivent partout, ce qui est plutôt un indice de fidélité. Il dit
seulement que la fidélité ainsi obtenue n'est **pas line-specific par
survivance**. Fidélité et spécificité de ligne sont deux propriétés distinctes,
et ce tour les sépare nettement.

## 9. Statut des hypothèses de fidélité

```text
HF1 sourceZeroChannel fidèle
    STATUS = REFUTED_ON_FULL_TYPE, OPEN_ON_NORMALIZED_CLASS
    Réfuté tel quel (§3.1, compilé). Sur IsNormalizedZeroSource la question
    reste ouverte et devient : mult ↦ channel est-elle injective ?
    Support théorique : les pôles de la transformée de Mellin du canal sont
    exactement les ρ, de résidu −mult(ρ). C'est la vraie piste d'unicité.
    Obstruction connue : sommabilité (cf. §5).
    CIRCULARITY_RISK = LOW

HF2 sourceSmoothedZeroFormula / sourcePsiRecovered premier porteur fidèle
    STATUS = SUBSUMED_BY_HF1
    Δ_L2 ≡ Δ_L1 et Δ_L3 ≡ x·Δ_L1 : ces étages sont formellement équivalents au
    canal, pas des hypothèses distinctes. Le pré-enregistrement l'avait prédit,
    le calcul l'a confirmé. Ne pas les compter comme trois hypothèses.
    sourcePsiRecovered, lui, est strictement plus faible (floor).

HF3 noyau de la projection invariant par ligne critique
    STATUS = NOT_ADVANCED, CIRCULARITY_RISK = HIGH
    Non testé. Le noyau prouvé au §3.1 EST ligne-invariant (adjoindre un point
    de multiplicité nulle ne change aucun statut de ligne), mais c'est le
    fragment trivial du noyau ; il n'autorise aucune conclusion sur le reste.
    Classement : HF4_GENUINE_KERNEL_INVARIANCE pour ce fragment seul.

HF4 les deux directions se composent déjà en inverse
    STATUS = PARTIALLY_CLOSED_NEGATIVELY
    Ψ_FULL ∘ Φ_FULL = id est FAUX sur ZeroSource entier : Φ_FULL n'est pas
    injective (§3.1), donc aucun inverse à gauche n'existe. L'énoncé ne peut
    survivre que restreint à IsNormalizedZeroSource — où il reste ouvert.

HF5 classe admissible A non circulaire
    STATUS = FIRST_BRICK_DELIVERED
    IsNormalizedZeroSource est la première condition de A, prouvée pour la
    source canonique et indépendante de RH.
```

```text
TOP_FIDELITY_HYPOTHESIS = HF1 restreinte à IsNormalizedZeroSource
WHY_TOP = c'est la seule dont l'obstacle prouvé a été levé ce tour, et la seule
          dont le support théorique (pôles de Mellin) est un énoncé
          d'unicité classique et non une intuition.
```

## 10. Réponses au canevas du rapport (§22 de la mission)

```text
P_TO_Z_FULL_DETERMINATION_AUDITED = true (§6)
ZERO_SOURCE_WELL_FORMEDNESS_AUDITED = true (§2) — AUCUNE condition dans le type
RIGIDITY_MAP_LEDGER_COMPLETE = true (§5)

FIRST_UNCERTIFIED_MAP = sourceZeroChannel
FIRST_PROVABLY_LOSSY_MAP_IF_ANY = sourceZeroChannel (non-injectivité compilée)

HF1_STATUS = REFUTED_ON_FULL_TYPE / OPEN_ON_NORMALIZED_CLASS
HF2_STATUS = SUBSUMED_BY_HF1
HF3_STATUS = NOT_ADVANCED (fragment trivial seulement)
HF4_STATUS = PARTIALLY_CLOSED_NEGATIVELY
HF5_STATUS = FIRST_BRICK_DELIVERED

PREREGISTRATION_COMPLETE = true
EXPERIMENT_STAGE_PROFILE_COMPLETE = true (L1..L6 ; L7..L10 réutilisés)
FINITE_PROJECTION_COLLISIONS_FOUND = true — mais PROUVÉES, pas numériques
FIRST_COLLISION_LEVEL = L1 (sourceZeroChannel)
OFF_ON_SPECIFICITY_AT_FAITHFUL_LEVEL = LSD = 0 à TOUS les étages, y compris L1

FIRST_FAITHFUL_CARRIER_IDENTIFIED = false
INJECTIVITY_THEOREM_FOUND = false (la NON-injectivité, elle, est prouvée)
LEFT_INVERSE_THEOREM_FOUND = false
KERNEL_CHARACTERIZED = partiel — un fragment exhibé, pas la caractérisation

NEW_ADMISSIBILITY_PROP_REQUIRED = true → IsNormalizedZeroSource (Prop, pas type)
NEW_OBJECTS_CREATED = 1 Prop (IsNormalizedZeroSource) ; 0 structure ; 0 grammaire
NEW_LEMMAS_CREATED = 16
CERTIFIED_INTERMEDIATE_MATHEMATICAL_LOCK_COUNT = 0

MZ_EQ_M_PROJECTED = PROVED (inchangé)
FULL_MZ_EQ_M_INFORMATION_EQUIVALENCE = FALSE (et non plus seulement NOT_PROVED)
COMPLETE_GRAMMAR_SEMANTIC_COMPLETENESS = NOT_CERTIFIED (inchangé)

SIGNED_CROSS_UPPER_BOUND_TOUCHED = false
RIEMANN_HYPOTHESIS_COMPILED = false

FINAL_VERDICT = FIRST_LOSS_LOCALIZED
NEXT_TOUR_AUTHORIZED = false
```

## 11. Prochaine cible de preuve exacte

```text
NEXT_EXACT_PROOF_TARGET =

  theorem sourceZeroChannel_injective_on_normalized
    {S S' : ZeroSource}
    (hS : IsNormalizedZeroSource S) (hS' : IsNormalizedZeroSource S')
    (hsum : ⟨condition de sommabilité à définir, sans RH⟩)
    (h : ∀ x : ℝ, 2 < x → sourceZeroChannel S x = sourceZeroChannel S' x) :
    S = S'
```

Par `normalized_eq_of_mult_eq` (déjà compilé), il SUFFIT de prouver
`S.mult = S'.mult`. Le champ `member` se déduit gratuitement. C'est la
simplification que ce tour achète : la cible de fidélité est passée d'une
égalité de structures à une égalité de fonctions `ℂ → ℕ`.

Voie de preuve à instruire au tour suivant : unicité des développements en
résidus / identification des pôles de la transformée de Mellin, `-mult(ρ)` étant
le résidu au pôle `ρ`. Avant tout développement lourd, auditer Mathlib pour
`AnalyticOnNhd` / prolongement unique / `MellinTransform` — ce tour n'a pas fait
cet audit-là.

## 12. Ce qui n'a PAS été fait

```text
E-F2 collisions synthétiques numériques — SUPERSÉDÉE : une collision EXACTE et
     PROUVÉE a été obtenue (§3.1), ce qui est strictement plus fort qu'une
     collision numérique finie. Aucune recherche numérique de collision n'a
     donc été lancée.
E-F3 OFF/ON au niveau fidèle — FAIT au sens du profil par étage (§8), qui
     couvre tous les étages L1..L6 au lieu du seul niveau projeté de 10AH.
Audit Mathlib des théorèmes d'unicité (Mellin / Dirichlet) — NON FAIT.
     C'est le prérequis explicite du §11.
Sommabilité : noyau IDENTIFIÉ, NON PROUVÉ (§5).
```
