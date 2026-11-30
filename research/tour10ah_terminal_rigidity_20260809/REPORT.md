# TOUR 10AH — RAPPORT : FORCE TERMINALE DE LA RIGIDITÉ DÉJÀ DÉMONTRÉE

```text
STARTING_MAIN_SHA = a66bd760d3de65e301bfb2c0d8eed2012293f4f2
PULLED_TO         = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
FINAL_MAIN_SHA    = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
REMOTE_MAIN_SHA   = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
LOCAL_REMOTE_MATCH = true

CURRENT_SEMANTIC_STEP = SEM-5
CURRENT_MATHEMATICAL_NODE = MATH-5
STRATEGIC_ACTIVE_LOCK = TERMINAL_FORCE_OF_PROVED_RIGIDITY

RIGIDITY_0_EXISTS = PROVED
RIEMANN_HYPOTHESIS_COMPILED = false
NEW_OBJECTS_CREATED = 0
NEW_LEMMAS_CREATED = 0
LEAN_MODIFIED = false
```

---

## 1. RÉSULTAT PRINCIPAL

Les deux moitiés du tour — l'audit formel et l'exercice expérimental — convergent sur
un seul et même fait, obtenu par deux méthodes indépendantes :

> **L'information « partie réelle du zéro » n'atteint l'histoire première que par un
> EXPOSANT DE CROISSANCE analytique. Elle n'atteint jamais l'ordre, les familles, les
> transitions, les successions ou les assemblages.**

Côté formel, c'est un théorème compilé, universel en le constructeur et en le défaut
(§3). Côté expérimental, c'est la mesure de spécificité de ligne sur 888 comparaisons
appariées, qui s'annule identiquement au voisinage de la ligne (§4).

Conséquence stratégique : la famille R2 (quantitative) n'est pas un choix par défaut
faute de mieux. C'est la **seule famille dont le canal porte effectivement
l'information de ligne critique**. Ce tour fournit la « justification formelle
explicite » que `CLAUDE.md §5` exigeait avant de prioriser R2.

---

## 2. R0-H0 — LA COMPOSITION TERMINALE N'EXISTE PAS DANS LE CORPUS

```text
R0_H0_STATUS = FAILED_NO_COMPOSITION_EXISTS
CURRENT_CORPUS_AUDITED = true   (291 modules Lean, RhGapCriterion/)
HISTORICAL_CORPUS_AUDITED = true
DIRECT_THEOREM_SEARCH_DONE = true
COMPOSITION_SEARCH_DONE = true
```

Recherche par **signature de conclusion** et non par nom. Toutes les routes compilées
atteignant `RiemannHypothesis` ou `∀ ρ, IsNontrivialZetaZero ρ → ρ.re = 1/2` :

| # | Théorème terminal | Prémisse ouverte | Famille |
|---|---|---|---|
| 1 | `riemann_hypothesis_from_prime_gap_exact_mellin_subexponential` | `PrimeGapExactMellinSubexponential` | R2 |
| 2 | `riemann_hypothesis_from_thetaMellin_subexponential` | `Subexponential thetaMellinLocalEnergy` | R2 |
| 3 | `riemann_hypothesis_from_midpoint_majorant_subexponential` | majorant médian sous-exponentiel | R2 |
| 4 | `riemann_hypothesis_from_scale_four_subexponential` | `Subexponential thetaScaleFourMellinEnergy` | R2 |
| 5 | `riemann_hypothesis_of_annular_accumulation` | `ProjectedAnnularScaleFourAccumulation` ∀ρ | R2 |
| 6 | `riemann_hypothesis_from_R_and_innovation_window_subexponential` | `Subexponential` de `R` + innovation | R2 |
| 7 | `capture_defect_preservation_everywhere_gives_rh` | `CapturePreservesIntruderDefect` ∀T | contrôle terminal |

**Constat exact.** Six routes sur sept se terminent sur une prémisse quantitative non
prouvée. La septième se termine sur une prémisse dont
`capture_defect_preservation_iff_critical_line` prouve qu'elle est **exactement
équivalente** à la conclusion tronquée : ce n'est pas un chaînon, c'est une réécriture.

**Aucun composant de `RIGIDITY-0` ne décharge aucune de ces sept prémisses.** Les
acquis de `RIGIDITY-0` sont des ÉGALITÉS EXACTES (`M^Z = M`, positions, écarts,
comptages, ordre) ; les prémisses ouvertes sont des LOIS DE TAILLE. Une égalité ne
borne rien. C'est la même barrière que 10AC avait déjà nommée, ici confirmée par
énumération exhaustive des conclusions terminales.

```text
DIRECT_TERMINAL_COMPOSITION_FOUND = false
```

---

## 3. R0-H1 — CIRCULARITÉ ÉTABLIE PAR LE TERME DE PREUVE LUI-MÊME

```text
R0_H1_STATUS = R0_H1_ONLY_CANONICITY
DOES_ADMISSIBLE_ASSUME_CANONICAL_SOURCE = true (par conséquence immédiate)
DOES_ADMISSIBLE_ASSUME_ZETA_CONTINUATION = true (c'est sa définition)
DOES_ADMISSIBLE_READ_REAL_PART = false
DOES_ADMISSIBLE_ASSUME_CRITICAL_LINE = false
```

L'audit ne repose sur aucune interprétation : le théorème d'unicité universelle est,
littéralement, un `congrArg`.

```lean
theorem prime_determined_any_zero_source_object_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    {α : Sort*} (G : ZeroSource → α) :
    G (primeDeterminedZeroSource F) = G canonicalZetaZeroSource :=
  congrArg G (primeDeterminedZeroSource_eq_canonical F hF)
```

`IsPrimeDeterminedZetaContinuation F` force `F = ζ` sur `ℂ \ {1}`, donc
`primeDeterminedZeroSource F = canonicalZetaZeroSource`. Toute propriété `G` de la
source admissible est alors la propriété correspondante de la source canonique.

**L'admissibilité ne contraint donc jamais une partie réelle : elle transporte une
identité d'objets.** Affirmer une propriété de ligne critique de la source admissible,
c'est exactement l'affirmer de la source canonique — c'est-à-dire affirmer RH.

```text
CANONICAL_SOURCE_UNIQUENESS = PROVED
CANONICAL_SOURCE_UNIQUENESS_IMPLIES_RH = NOT_PROVED (et non atteignable par cette route)
```

---

## 4. R0-H2 — RÉFUTÉE FORMELLEMENT, PUIS CONFIRMÉE EXPÉRIMENTALEMENT

```text
R0_H2_STATUS = REFUTED_ON_CURRENT_OBJECTS
```

### 4.1 La réfutation formelle est déjà compilée et universelle

`Round26B4GrammaticalInsensitivityClosure.lean` quantifie sur **tout** constructeur
déterministe `F` de l'histoire reconstruite et **tout** défaut candidat `D` :

```lean
theorem offline_grammatical_defect_is_exactly_rh
    (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (D : α → Prop) (hprime : ¬ D (F p gnat)) :
    (∀ ρ, (ρ:ℂ).re ≠ 1/2 → D (F zerosPrimePosition zerosPrimeGap))
      ↔ (∀ ρ, (ρ:ℂ).re = 1/2)
```

Toute signature « membre hors ligne → défaut grammatical » est donc **équivalente à
RH, jamais strictement plus faible**. Et `derived_object_invariant_under_any_zero_hypothesis`
donne la forme nue de l'obstruction : sous n'importe quelle hypothèse portant sur
n'importe quel zéro, l'objet dérivé reste **le même objet**.

La raison structurelle est nommée par `capture_prime_side_is_intruder_insensitive` : le
côté premier de la capture vaut `gnat (n + i)` quelles que soient la hauteur et la
présence d'un intrus.

**R0-H2 était donc close avant d'être testée.** Aucun nouveau calcul n'était requis
pour la réfuter ; l'expérience ci-dessous n'ajoute qu'une confirmation indépendante.

### 4.2 Confirmation expérimentale — spécificité de ligne (pré-enregistrée)

Réanalyse de **888 comparaisons appariées** de Tour 10L. L'appariement est vérifié dans
le code source de l'expérience (`comparable()`, `line_members()`, `off_members()`) :

```text
SAME_MEMBER_COUNT = 4 = 4        SAME_MULTIPLICITY_MASS = oui
SAME_HEIGHTS = oui               SAME_CONJUGATION_STRUCTURE = oui
ONLY_REAL_PART_DIFFERS = oui
```

Métrique pré-enregistrée `LSD(d) = (#OFF rompt plus tôt − #ON rompt plus tôt) / n`,
avec `d = |β − 1/2|` :

| \|β−1/2\| | OFF plus tôt | identique | ON plus tôt | n | LSD |
|---|---|---|---|---|---|
| 0.01 | 0 | 58 | 0 | 58 | **0.000** |
| 0.02 | 0 | 58 | 0 | 58 | **0.000** |
| 0.03 | 0 | 58 | 0 | 58 | **0.000** |
| 0.04 | 0 | 58 | 0 | 58 | **0.000** |
| 0.05 | 0 | 58 | 0 | 58 | **0.000** |
| 0.075 | 0 | 58 | 0 | 58 | **0.000** |
| 0.10 | 0 | 57 | 0 | 57 | **0.000** |
| 0.125 | 0 | 57 | 0 | 57 | **0.000** |
| 0.15 | 0 | 56 | 0 | 56 | **0.000** |
| 0.20 | 1 | 53 | 0 | 54 | 0.018 |
| 0.25 | 3 | 51 | 0 | 54 | 0.056 |
| 0.30 | 11 | 41 | 0 | 52 | 0.211 |
| 0.35 | 18 | 34 | 0 | 52 | 0.346 |
| 0.40 | 25 | 29 | 0 | 54 | 0.463 |
| 0.45 | 31 | 21 | 0 | 52 | 0.596 |
| 0.49 | 36 | 16 | 0 | 52 | 0.692 |

```text
LINE_SPECIFIC_DISCRIMINATION = VANISHES_IDENTICALLY_FOR |β−1/2| ≤ 0.15
RIGIDITY_PASS_CRITERION (LSD(d) > 0 ∀ d > 0) = FAIL
ON_CONTROL_EVER_BREAKS_EARLIER = false
```

Deux lectures, toutes deux nécessaires :

1. **Le sens est correct.** Le contrôle ON apparié ne rompt JAMAIS avant OFF, dans
   aucun des 888 cas. La perturbation hors ligne est bien la plus destructrice.
2. **Mais ce n'est pas une rigidité.** `off_critical_line_gives_zero_constellation_gap`
   produit un écart **exactement nul** dès que `β ≠ 1/2`, sans seuil. Une rigidité est
   un fait exact et discret. Ce qui est mesuré ici est continu en `β`, s'annule sur
   tout un intervalle autour de `1/2`, et croît avec l'éloignement : c'est une mesure
   de **magnitude**, limitée par la résolution.

---

## 5. R0-H3 — DÉTECTEUR DE NON-CANONICITÉ, GOUVERNÉ PAR L'AMPLITUDE

```text
R0_H3_STATUS = GENERIC_CANONICITY_DETECTOR
```

### 5.1 Pourquoi 8 configurations de Tour 10K survivaient

Question explicitement posée par le tour. Réponse : **les 8 survivantes sont exactement
les 8 configurations de plus faible amplitude analytique injectée**, toutes aux hauteurs
`γ ∈ {100, 1000}`, très au-dessus de la résolution de la base à 5 zéros.

```text
β=0.50 γ=100    β=0.50 γ=1000    β=0.55 γ=100    β=0.55 γ=1000
β=0.60 γ=100    β=0.60 γ=1000    β=0.75 γ=1000   β=0.90 γ=1000
```

Ce n'est pas un effet de ligne : à `γ = 100`, `β = 0.75` et `β = 0.90` SONT détectées
alors que `β = 0.55` et `β = 0.60` ne le sont pas. La survie est gouvernée par la
suppression en `1/|ρ|` combinée à la croissance en `x^β` — une seule quantité.

### 5.2 Loi d'amplitude — test pré-enregistré ÉCHOUÉ, à déclarer comme tel

Hypothèse mécaniste pré-enregistrée : `A(x) = Σ_m x^{β_m} / (|ρ_m| · log x)`, seuil de
détection `A(53) ≥ 0.5`.

```text
P1_PREREGISTERED_RESULT = 15 / 25   (critère : ≥ 22 / 25)
P1_VERDICT = FAIL
```

**Le test pré-enregistré échoue et n'est pas requalifié.** Les 10 désaccords sont tous
des faux négatifs : le seuil `0.5`, fixé a priori, est trop élevé — l'approximation
asymptotique de `Ei` sous-estime l'amplitude aux `log x` modérés du domaine exact.

Observation descriptive **post-hoc**, explicitement non comptée comme test réussi :

```text
max A parmi les NON détectées = 0.079202
min A parmi les DÉTECTÉES     = 0.111336
→ un seuil unique sépare les 25 configurations
STATUS = POST_HOC_DESCRIPTIVE_NOT_A_PREREGISTERED_TEST
```

La forme fonctionnelle ordonne donc parfaitement les issues, mais le seuil est lu sur
les données. Cela demande une confirmation indépendante et **ne peut pas** être présenté
comme une loi validée par ce tour.

Ce qui est solidement acquis, indépendamment du seuil : la détection est monotone en
`β` **et** en `1/γ`, ce qui exclut toute explication grammaticale, l'ordre et les
familles ne dépendant pas de `γ`.

---

## 6. R0-H4 — CONTRÔLE TERMINAL, NON PROMU

```text
R0_H4_STATUS = TERMINAL_CONTROL
```

`capture_defect_preservation_iff_critical_line` : la conservation du défaut est
**exactement équivalente** à la ligne critique bornée. De plus
`no_encoder_transports_the_defect` réfute la route pour **tout** encodeur satisfaisant
l'égalité de capture. Utilisé ici uniquement comme référence de vérité pour calibrer
R0-H1/H2/H3. Jamais proposé comme lemme intermédiaire.

---

## 7. DOMAINES EXACTS — DÉCLARATION HONNÊTE

```text
EXACT_EVALUABLE_DOMAIN (5 zéros)   = x ≤ 53   (indice 16)
EXACT_EVALUABLE_DOMAIN (100 zéros) = x ≤ 211  (indice 47)
WHY = la troncature de la somme sur les zéros, non la précision numérique, est la limite
LARGEST_CERTIFIED_ZERO_MANIFEST = K = 100 (CERTIFIED)
```

```text
PILOT_10K_STATUS   = NOT_EXECUTABLE_FOR_RECONSTRUCTION_OBSERVABLES
RANKING_100K_STATUS = NOT_EXECUTABLE_FOR_RECONSTRUCTION_OBSERVABLES
HOLDOUT_1M_STATUS  = NOT_EXECUTABLE_FOR_RECONSTRUCTION_OBSERVABLES / NOT_READ
```

Une observable définie par une reconstruction à 100 zéros n'est pas évaluable
exactement sur 10 000, 100 000 ou 1 000 000 de premiers. Le tour refuse de prétendre le
contraire. Aucun holdout n'a été lu, donc aucun holdout n'a pu servir à réviser une
hypothèse. Aucun « vrai zéro » n'a été fabriqué.

---

## 8. MATRICE DE QUALITÉ DES RIGIDITÉS

| | R0-H1 injectivité | R0-H2 grammaire | R0-H3 reconstruction | R0-H4 collision |
|---|---|---|---|---|
| FORMAL_UPSTREAM_STRENGTH | HIGH | HIGH | MEDIUM | HIGH |
| TERMINAL_BRIDGE_QUALITY | CIRCULAR | CIRCULAR | NONE | CIRCULAR (terminal-équiv.) |
| EMPIRICAL_CANONICAL_STABILITY | n/a | HIGH | HIGH | n/a |
| EMPIRICAL_OFFLINE_SENSITIVITY | n/a | LOW | MEDIUM | HIGH (exacte) |
| EMPIRICAL_LINE_SPECIFICITY | n/a | **LOW** (nulle si d ≤ 0.15) | **LOW** | HIGH |
| ADVERSARIAL_ROBUSTNESS | n/a | LOW | LOW | HIGH |
| CIRCULARITY_RISK | **HIGH** | **HIGH** | MEDIUM | **HIGH** |
| FORMALIZATION_COST | LOW | LOW | HIGH | n/a |
| PRIORITY_RANK | 4 | 3 | 2 | contrôle |

```text
TOP_RIGIDITY_CANDIDATE = NONE_IN_R0
```

Aucune candidate R0 ne satisfait simultanément R1 (dérivée de RIGIDITY-0), R2 (pont
terminal non circulaire) et R3 (non-circularité). R0 ne ferme pas SEM-5.

---

## 9. CE QUE CE TOUR ÉTABLIT POUR LA SUITE

L'audit et l'expérience identifient **le canal unique** par lequel `Re(ρ)` atteint
l'histoire première : l'exposant de croissance `x^β` du terme de zéro dans la formule
explicite. Ce canal est déjà l'objet exact des routes terminales 1–6 du §2, toutes de
famille R2.

C'est un résultat **positif** malgré le verdict négatif sur R0 : il justifie
formellement la priorité de R2, au lieu de l'accepter par défaut. La sensibilité de
ligne mesurée au §4.2 et la loi d'amplitude du §5 sont l'ombre finie et
résolution-limitée de la même quantité que `Subexponential thetaScaleFourMellinEnergy`
contrôle exactement.

```text
NEXT_EXACT_PROOF_TARGET = SIGNED_CROSS_UPPER_BOUND
  (borne supérieure du terme croisé signé de la décomposition exacte compilée,
   seule arête manquante identifiée de la route R2 la mieux instrumentée)
ROUTE_1 = via `rawRWindowEnergy_eq_diagonal_add_signed_correlation` + conjugué de
          `signed_correlation_ge_neg_half_diagonal`
ROUTE_2 = via `riemann_hypothesis_from_midpoint_majorant_subexponential`, énoncé sans
          intégrale, purement arithmétique sur les écarts premiers
```

---

## 10. RAPPORT NORMALISÉ

```text
STARTING_MAIN_SHA = a66bd760d3de65e301bfb2c0d8eed2012293f4f2
FINAL_MAIN_SHA = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
REMOTE_MAIN_SHA = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
LOCAL_REMOTE_MATCH = true

CURRENT_SEMANTIC_STEP = SEM-5
CURRENT_MATHEMATICAL_NODE = MATH-5
STRATEGIC_ACTIVE_LOCK = TERMINAL_FORCE_OF_PROVED_RIGIDITY

RIGIDITY_0_EXISTS = PROVED
RIGIDITY_0_TERMINAL_FORCE = NOT_ESTABLISHED_BY_R0
RIGIDITY_0_INSUFFICIENCY_PROVED = false

R0_H0_STATUS = FAILED_NO_COMPOSITION_EXISTS
R0_H1_STATUS = R0_H1_ONLY_CANONICITY
R0_H2_STATUS = REFUTED_ON_CURRENT_OBJECTS
R0_H3_STATUS = GENERIC_CANONICITY_DETECTOR
R0_H4_STATUS = TERMINAL_CONTROL

PRIME_DETERMINES_CANONICAL_SOURCE = PROVED
CANONICAL_SOURCE_UNIQUENESS_IMPLIES_RH = false

HISTORICAL_TOUR10K_REUSED = true
HISTORICAL_INTRUDERS_DETECTED = 17
HISTORICAL_INTRUDERS_NOT_DETECTED = 8
WHY_8_SURVIVED = lowest injected analytic amplitude (γ ∈ {100,1000}), not a line effect

PREREGISTRATION_COMPLETE = true
CANONICAL_TEST_STATUS = PASS (baseline exact, reproduced)
OFFLINE_TEST_STATUS = COMPLETE (888 matched pairs)
ONLINE_MATCHED_CONTROL_STATUS = COMPLETE
LINE_SPECIFIC_DISCRIMINATION = VANISHES_FOR |β−1/2| ≤ 0.15

PILOT_10K_STATUS = NOT_EXECUTABLE
RANKING_100K_STATUS = NOT_EXECUTABLE
HOLDOUT_1M_STATUS = NOT_EXECUTABLE / NOT_READ

TOP_RIGIDITY_CANDIDATE = NONE_IN_R0
DIRECT_TERMINAL_COMPOSITION_FOUND = false

NEW_OBJECTS_CREATED = 0
NEW_LEMMAS_CREATED = 0
LEAN_MODIFIED = false
sorry = 0 / admit = 0 / new_axioms = 0 (inchangés — aucun module Lean touché)

STRATEGIC_ACTIVE_LOCK_COUNT = 1
CERTIFIED_INTERMEDIATE_MATHEMATICAL_LOCK_COUNT = 0
RIEMANN_HYPOTHESIS_COMPILED = false

FINAL_VERDICT = CURRENT_RIGIDITY_NOT_LINE_SPECIFIC_IN_TESTS
                + R0_CLOSED_NEGATIVELY_BY_AUDIT
NEXT_TOUR_AUTHORIZED = false
```
