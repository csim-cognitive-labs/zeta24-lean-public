# TOUR 10AJ — COMPOSITION SANS PERTE DES RIGIDITÉS ACQUISES

```text
STARTING_MAIN_SHA = 160d1d351b4493c0b0307c2bf16a2264a40a5252
CURRENT_SEMANTIC_STEP     = SEM-6
CURRENT_MATHEMATICAL_NODE = MATH-F8/F11_TERMINAL_INCOMPATIBILITY
```

Nouveau module : `RhGapCriterion/Round26B4LosslessRigiditySpine.lean`.
Aucune structure, aucun alphabet, aucune grammaire, aucune énergie créés.

---

## 1. Résultat principal n°1 — la colonne vertébrale compile

`lossless_offline_rigidity_spine` réunit, sous la SEULE hypothèse `Re ρ ≠ 1/2`, les neuf
rigidités F2–F11 **simultanément sur le même objet** :

| # | Contenu | Source réutilisée |
|---|---|---|
| 1 | `reflectConjZero ρ ≠ ρ` | `reflectConjZero_ne_self_iff` |
| 2 | même hauteur | `reflectConjZero_zeroHeight` |
| 3 | même multiplicité | `reflectConjZero_multiplicity` |
| 4 | même constellation bornée, ∀T | `reflectConjZero_mem_heightConstellation` |
| 5 | identités ordonnées distinctes | `zeroOrderKey_injective` |
| 6 | caractères d'échelle distincts | `voiceScaleCharacter_injective` |
| 7 | entrée individuelle différente sur une colonne exacte | `offline_member_gives_labelled_table_entry_defect` |
| 8 | MÊMES étiquettes premières sur cette colonne | `crosswalk_labels_row_independent` |
| 9 | `LEFT ≠ RIGHT` au dernier niveau complexe `psi` | `reflectedPair_psi_separated` |

Pure composition. Aucune hypothèse de non-compensation, aucune énergie, aucun `Complex.re`.

```text
LOSSLESS_RIGIDITY_SPINE_COMPILED = true
```

---

## 2. Résultat principal n°2 — `PrimeSideLabelledEntryUniqueness` est REJETÉE

C'est le résultat le plus conséquent du tour, et il **corrige les maîtres**.

Les deux maîtres (`RH_STRATEGIE_MATHEMATIQUE.md` §10, `CLAUDE.md` §11) désignaient
`PrimeSideLabelledEntryUniqueness` comme LE candidat d'arête terminale. Le tour établit
qu'elle ne peut pas jouer ce rôle.

### 2.1 La prémisse est GRATUITE

Les quatre étiquettes du crosswalk — `crosswalkPrimeGap`, `crosswalkTransition`,
`crosswalkPatternBlock`, `crosswalkGrammarWeight` — ne dépendent de la case que par sa
**colonne**. Elles sont prouvées row-indépendantes (`crosswalk_labels_row_independent`,
déjà au dépôt). Deux cases d'une même colonne, portées par des zéros **arbitrairement
différents**, satisfont donc déjà les quatre hypothèses.

### 2.2 Conséquence exacte compilée

```lean
primeSideLabelledEntryUniqueness_is_row_blindness :
  PrimeSideLabelledEntryUniqueness →
  a.column = b.column →
  zeroPrimeStepContribution (crosswalkMember a) n a.column
    = zeroPrimeStepContribution (crosswalkMember b) n b.column
```

`PrimeSideLabelledEntryUniqueness` **n'est pas une loi de détermination côté premier**.
C'est exactement l'assertion que la table étiquetée est **aveugle à la ligne** : tous les
zéros d'une colonne y porteraient la même contribution individuelle.

```lean
primeSideLabelledEntryUniqueness_refutes_row_rigidity :
  PrimeSideLabelledEntryUniqueness → RowContributionDefect ... → False
```

Elle contredit donc frontalement RIG-6..RIG-9 pour **deux lignes distinctes quelconques**,
y compris deux zéros **sur la ligne critique**. La prouver reviendrait à réfuter la
rigidité de ligne individuelle, pas à prouver RH.

### 2.3 Réponses exigées par la mission §6

```text
NAIVE_LABEL_UNIQUENESS_WELL_TYPED                      = true
NAIVE_LABEL_UNIQUENESS_COMPATIBLE_WITH_MULTIPLE_ZERO_ROWS = false
NAIVE_PRIME_SIDE_ENTRY_UNIQUENESS_REJECTED_OR_SUPPORTED   = REJECTED (compilé)
```

L'objection anticipée par la mission est donc **confirmée et démontrée**, pas seulement
soupçonnée.

---

## 3. Résultat principal n°3 — l'arête terminale exacte, sans perte

Les deux contributions individuelles ne s'annulent jamais en un point réel `> 0`
(`nontrivialZeroResidueTerm_ne_zero`). Leur **rapport** est donc un objet complexe bien
défini et non nul, qui conserve intégralement l'identité des deux membres :

```text
reflectedPairRatio ρ x = terme(x, 1-conj ρ) / terme(x, ρ)
```

### 3.1 Loi d'échelle exacte (compilée)

```text
reflectedPairRatio ρ (λ·x) = λ^((1-conj ρ) - ρ) · reflectedPairRatio ρ x
```

L'exposant est écrit **sur les porteurs complets** : aucune partie réelle n'est extraite.

### 3.2 Équivalence terminale (compilée)

```lean
reflectedPairRatioScaleInvariant_iff_critical_line :
  ReflectedPairRatioScaleInvariant ρ ↔ (ρ : ℂ).re = 1 / 2
```

avec

```text
ReflectedPairRatioScaleInvariant ρ :=
  ∀ λ x > 0, reflectedPairRatio ρ (λ·x) = reflectedPairRatio ρ x
```

Le sens direct compose la loi d'échelle avec `scale_transport_separates_zeros`, donc en
dernière analyse avec `voiceScaleCharacter_injective` (RIG-5). La réciproque est le point
fixe de l'involution (RIG-3).

Forme prête pour la globalisation :

```lean
all_reflectedPairRatioScaleInvariant_gives_critical_line :
  (∀ ρ, ReflectedPairRatioScaleInvariant ρ) → ∀ ρ, IsNontrivialZetaZero ρ → ρ.re = 1/2
```

### 3.3 Contrôle de perte (mission §18)

```text
USES_COMPLEX_RE              = false
USES_NORM                    = false
USES_ABS                     = false
USES_SQUARE                  = false
USES_ENERGY                  = false
USES_FLOOR                   = false
USES_UNLABELLED_COLLECTIVE_SUM = false
USES_ZERO_MEMBER_STATE       = false
```

```text
DOES_THIS_RELATION_LOSE_ZERO_IDENTITY  = false
DOES_THIS_RELATION_LOSE_COMPLEX_PHASE  = false
DOES_THIS_RELATION_LOSE_REAL_PART      = false
DOES_THIS_RELATION_LOSE_MULTIPLICITY   = false   (facteur scalaire conservé au numérateur
                                                  et au dénominateur, jamais annulé)
DOES_THIS_RELATION_LOSE_ORDER          = false
DOES_THIS_RELATION_LOSE_PRIME_PAIRING  = false
```

---

## 4. Classement H-A .. H-D

| | H-A row uniqueness | H-B ordre zéro/premier | H-C caractère × grammaire | H-D unicité analytique |
|---|---|---|---|---|
| STATUS | PARTIELLEMENT ACQUISE | NO_EXISTING_POSITION_BRIDGE_FOUND | **RETENUE — c'est §3** | NON RETENUE CE TOUR |
| EXISTING_RIGIDITIES_USED | F5,F6,F7 | F2,F4 | F3,F5,F6,F8 | F0,F6,F10 |
| CIRCULARITY_RISK | faible | faible | faible | **élevé** |
| PRIORITY | 2 | 4 | **1** | 3 |

**H-A** — `ROW_IDENTIFIES_ZERO` est acquis en version **continue** : `scale_transport_separates_zeros`
donne l'identification à partir de TOUTES les échelles réelles positives. Sur la seule grille
discrète des premiers, l'identification n'est PAS prouvée. La distinction demandée par la
mission est donc tranchée : `ROW_IDENTIFIES_ZERO` (continu) ≠ `PRIMES_ALLOW_ONLY_ONE_ZERO_ROW`
(non prouvé, et **non impliqué** par le précédent).

**H-B** — audit historique effectué (`orderedInternalGapWithNext`, `constellationGaps`, `gnat`,
crosswalk, collision). Le crosswalk relie ligne et colonne mais **aucun théorème ne compare
l'ordre interne des zéros à l'ordre grammatical premier**. Conformément à la mission, cette
correspondance n'a PAS été inventée par analogie.

**H-D** — écartée ce tour pour la raison exacte donnée par la mission : « primes determine all
zeros » ne suffit pas. La détermination `P_FULL → Z_FULL` reconstruit la paire hors ligne
**avec** cette paire ; il n'y a aucune contradiction. Aucune incompatibilité supplémentaire
n'a été trouvée dans le dépôt.

---

## 5. Expériences (PROOF_PREMISE = false)

Préenregistrées dans `PREREGISTRATION.md` avant tout calcul. Résultats : `RESULTS.json`.

| Exp | Critère préenregistré | Résultat |
|---|---|---|
| E-A (5 zéros, K=12) | aucune collision de ligne | **PASS** — 10/10 paires distinctes, séparation min 2.2e-2 |
| E-A (100 zéros, K=6) | aucune collision de ligne | **PASS** — 4950/4950 paires distinctes, séparation min 8.6e-5 |
| E-B | ON exactement 0, OFF > 0 | **PASS** |
| E-D | V=0 sur ON, V>0 sur OFF | **PASS** |
| E-D prédiction | V monotone en `\|2Re ρ − 1\|` | **FAIL** |

### 5.1 L'échec préenregistré, et sa cause exacte

La prédiction de monotonicité **échoue**, et elle est rapportée telle quelle.

Cause identifiée, non ajustée après coup : le rapport vaut exactement

```text
reflectedPairRatio ρ x = C(ρ) · x^(1-2·Re ρ),   C(ρ) = ρ(ρ+1)/((1-conj ρ)(2-conj ρ))
```

vérifié numériquement à **5.4e-51** près (mp.dps=50). Le rapport est un **quotient ordonné**,
alors que la paire est **non ordonnée** : l'exposant `1-2β` change de signe entre `β` et
`1-β`, et `max_λ |λ^e − 1|` est très asymétrique en `e`. La statistique `V` hérite donc de
cette asymétrie.

Observation **post-hoc, explicitement pas un PASS** : la statistique symétrisée
`max(V(ρ), V(reflect ρ))` est, elle, monotone et prend la même valeur en `β` et `1-β`.

Cette expérience confirme numériquement la loi d'échelle compilée §3.1. Elle ne prouve rien.

---

## 6. Portée exacte — ce que ce tour ne prétend PAS

`ReflectedPairRatioScaleInvariant ρ ↔ Re ρ = 1/2` est une **équivalence**. Elle ne prouve
pas RH et n'est pas présentée comme telle. Sa valeur est de nature exactement suivante :

- l'arête terminale est désormais énoncée **sur le porteur fidèle**, sans `Complex.re`,
  sans norme, sans énergie, sans lissage — ce que le programme exigeait mais n'avait pas ;
- elle **converge** avec le contenu des tours 10AC et 10AH (« l'information de ligne voyage
  par un exposant de croissance »). Le maître sémantique §6 avait mis ces conclusions en
  quarantaine en supposant qu'elles étaient un **artefact des projections lissantes**. Ce
  tour montre le contraire : l'exposant réapparaît **identiquement** sur le porteur complet,
  sans aucune projection. Ce n'était donc pas un artefact.

Conformément à la mission §15, aucune non-implication n'est affirmée :

```text
DIRECT_TERMINAL_COMPOSITION_NOT_FOUND = true
EXISTING_RIGIDITIES_DO_NOT_SUFFICE    = NON AFFIRMÉ (aucune preuve formelle de non-implication)
```

---

## 7. Rapport final

```text
LOSSLESS_RIGIDITY_SPINE_COMPILED = true

F0_PRIME_FULL_DETERMINATION_USED   = false (disponible, non nécessaire à la colonne)
F1_NORMALIZED_ZERO_SOURCE_USED     = n/a  (travail direct sur la source canonique)
F2_COMPLEX_IDENTITY_ORDER_USED     = true
F3_REFLECTION_FIXED_POINT_USED     = true
F4_OFFLINE_PAIR_RIGIDITY_USED      = true
F5_SCALE_CHARACTER_INJECTIVITY_USED = true
F6_INDIVIDUAL_PRIME_CONTRIBUTION_USED = true
F7_LABELLED_TABLE_USED             = true
F8_GRAMMAR_INDIVIDUAL_COUPLING_USED = true
F9_SAME_LABELS_DIFFERENT_ENTRIES_USED = true
F10_SEPARATE_TRANSPORT_USED        = true
F11_COMPLEX_PSI_SEPARATION_USED    = true

ALL_FOUND_RIGIDITIES_PRESERVED_SIMULTANEOUSLY = true

NAIVE_PRIME_SIDE_ENTRY_UNIQUENESS_REJECTED_OR_SUPPORTED = REJECTED (compilé)

HA_STATUS = PARTIALLY_ACQUIRED (continuous scale only)
HB_STATUS = NO_EXISTING_POSITION_BRIDGE_FOUND
HC_STATUS = RETAINED_AND_COMPILED
HD_STATUS = NOT_RETAINED_THIS_TOUR

TOP_HYPOTHESIS = H-C
WHY_TOP = seule route consommant F3+F5+F6+F8 sans aucun opérateur non injectif

PREREGISTRATION_COMPLETE = true
EXPERIMENTS_RUN          = E-A, E-B, E-D
EXPERIMENTAL_RANKING     = E-A PASS, E-B PASS, E-D PASS, E-D prediction FAIL (cause identifiée)
EXPERIMENTS_ARE_PROOF_PREMISES = false

DIRECT_TERMINAL_COMPOSITION_FOUND = false
NEW_TERMINAL_EDGE_COMPILED        = true

EXACT_MISSING_ARITHMETIC_RELATION = ReflectedPairRatioScaleInvariant
  (trivialité du caractère de rapport de la paire réfléchie sur les contributions
   individuelles aux points réels — exposant de croissance, PAS une énergie)

REFLECT_FIXED_POINT_COMPILED = true  (depuis la relation manquante)
CRITICAL_LINE_COMPILED       = true  (depuis la relation manquante)
RIEMANN_HYPOTHESIS_COMPILED  = false

NEW_OBJECTS_CREATED = 2 Prop/def (reflectedPairRatio, ReflectedPairRatioScaleInvariant)
                      0 structure, 0 grammaire, 0 énergie
NEW_LEMMAS_CREATED  = 10

ENERGY_THEOREMS_USED           = false
SIGNED_CROSS_UPPER_BOUND_TOUCHED = false
OLD_LOSSY_RESULT_USED_AS_FOUNDATION = false

sorry = 0 ; admit = 0 ; new_axioms = 0
allowed_axioms only : propext, Classical.choice, Quot.sound

FINAL_VERDICT = UNIQUE_NONLOSSY_MISSING_RELATION_ISOLATED
                + TERMINAL_EDGE_COMPILED
                + HISTORICAL_CANDIDATE_REJECTED

NEXT_EXACT_PROOF_TARGET =
  dériver `ReflectedPairRatioScaleInvariant` d'un théorème premier réel, ou prouver
  formellement qu'aucune composition de F0–F11 ne le donne.

NEXT_TOUR_AUTHORIZED = false
```
