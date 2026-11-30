# RAPPORT TOUR 10AB — TRIPLE-FRONT SYNTHESIS AND CLOSURE ATTACK

Date : 2026-08-08
Autorités lues dans l'ordre : `docs/RH_STRATEGIE_SEMANTIQUE.md` §13 →
`docs/RH_STRATEGIE_MATHEMATIQUE.md` §25 → `CLAUDE.md` §14 → modules Lean.

## Git

```text
STARTING_MAIN_SHA = 58cb700c8cfdbdc8bb10ed8f31ba69b6bef42425
EXPECTED_STARTING_MAIN_SHA = 58cb700c8cfdbdc8bb10ed8f31ba69b6bef42425
STARTING_SHA_MATCH = true
GIT_STATUS_SHORT = clean at start
BRANCH = main (unique)
```

## Blocs fermés — non rouverts

```text
ZERO_GRAMMAR_STATUS = CLOSED
PRIME_GRAMMAR_STATUS = CLOSED
PRIME_TO_ZERO_SOURCE_STATUS = CLOSED
ZERO_TO_PRIME_HISTORY_STATUS = CLOSED
EXACT_BRIDGE_STATUS = CLOSED
CRITICAL_LINE_INFORMATION_IN_EXACT_PARTNERSHIP = CLOSED
WINDOW_INDEXING_STATUS = CLOSED
BOUNDED_TO_GLOBAL_STATUS = CLOSED
FROZEN_ACQUIS_REOPENED = false
```

---

# FRONT A — ENERGY_MELLIN_UPPER_BOUND

## A.1 Audit préalable des majorations existantes (§5 de la mission)

Recherche par SIGNATURE et TYPE sur tout `RhGapCriterion/` (210 modules).

| CANDIDATE_BOUND | EXACT_SIGNATURE | SENS | UNIFORME | SUFFISANT |
|---|---|---|---|---|
| `thetaErrorReal_bound_global` | `(ht : 0 ≤ t) : \|thetaErrorReal t\| ≤ (1 + Real.log 4) * t` | SUP | oui | **NON** |
| `thetaErrorReal_bound_on_window` | `(hU : 0 ≤ U) : ∀ t ∈ Icc (exp U) (2*exp U), \|thetaErrorReal t\| ≤ 2*log 4*exp U` | SUP | local fenêtre | **NON** |
| `thetaErrorReal_bound_on_prime_gap` | `(hm : 1 ≤ m) : ∀ t ∈ Icc (p m) (p (m+1)), \|thetaErrorReal t\| ≤ g m + \|correctedTAtPrime m\| + \|correctedTAtPrime (m+1)\|` | SUP | local écart | **NON** |
| `primeGapExactMellinTerm_lower_bound` | minoration | INF | uniforme | sens inverse |
| `primeGapExactMellinTerm_nonneg` | `0 ≤ primeGapExactMellinTerm m` | INF | uniforme | sens inverse |

WHY_NOT commun : toutes les majorations supérieures inconditionnelles disponibles sont
**bornées par construction** en `O(t)`. Reportées dans l'énergie :

```text
∫_{p 1}^{p M} (θerr t)²/t² dt ≤ (1+log 4)² · (p M − 3) = O(e^U)
```

ce qui n'est PAS `O(e^{εU})` pour `ε < 1`. Confirmation indépendante du constat
historique du Tour 10V. Aucune majoration existante ne ferme
`PrimeGapExactMellinSubexponential`.

`FRONT_A_CURRENT_MISSING_TYPE = UNIFORM_UPPER_BOUND` est donc CONFIRMÉ, et aucun
objet existant du dépôt ne le fournit.

## A.2 Nouveaux théorèmes compilés (progression réelle)

Module : `RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean`.
Aucun nouvel objet (`def`/`structure`) créé — uniquement des lemmes de composition
réutilisant `primeGapMidpointError` et `cube_difference_midpoint_identity` déjà acquis.

### A.2.1 `primeGapExactMellinTerm_upper_bound`

```lean
theorem primeGapExactMellinTerm_upper_bound (m : ℕ) :
    primeGapExactMellinTerm m
      ≤ (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
          + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2
```

Hypothèses : AUCUNE. Miroir strict de `primeGapExactMellinTerm_lower_bound` :
même identité de recentrage, `t²` remplacé par la borne INFÉRIEURE `p m ²` au lieu de
la borne supérieure `p (m+1) ²`.
Axiomes : `[propext, Classical.choice, Quot.sound]`.

### A.2.2 `primeGapExactMellinTerm_sandwich`

```lean
theorem primeGapExactMellinTerm_sandwich (m : ℕ) :
    (p (m+1) - p m) * (primeGapMidpointError m)^2 / (p (m+1))^2
        ≤ primeGapExactMellinTerm m
  ∧ primeGapExactMellinTerm m
        ≤ ((p (m+1) - p m) * (primeGapMidpointError m)^2
            + (p (m+1) - p m)^3 / 12) / (p m)^2
```

Le terme d'énergie exact est ENCADRÉ par la même quantité arithmétique élémentaire,
à un facteur `(p (m+1) / p m)²` près. Hypothèses : AUCUNE.

### A.2.3 `primeGapExactMellinEnergy_le_midpoint_majorant`

```lean
theorem primeGapExactMellinEnergy_le_midpoint_majorant (m₀ m₁ : ℕ) :
    primeGapExactMellinEnergy m₀ m₁
      ≤ ∑ k ∈ Finset.Ico m₀ m₁,
          (((p (k+1) - p k) * (primeGapMidpointError k)^2
            + (p (k+1) - p k)^3 / 12) / (p k)^2)
```

Majoration COLLECTIVE sur la plage entière. Hypothèses : AUCUNE.

### A.2.4 `primeGapExactMellinSubexponential_of_midpoint_majorant`

```lean
theorem primeGapExactMellinSubexponential_of_midpoint_majorant
    (h : ∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
      ∑ k ∈ Finset.Ico 1 ⌈2 * Real.exp U⌉₊,
          (((p (k+1) - p k) * (primeGapMidpointError k)^2
            + (p (k+1) - p k)^3 / 12) / (p k)^2)
        ≤ C * Real.exp (ε * U)) :
    PrimeGapExactMellinSubexponential
```

**RÉDUCTION du verrou FRONT A.** Le verrou terminal ne contient plus AUCUNE intégrale :
il est réduit à une somme finie portant uniquement sur les écarts premiers
`p (k+1) − p k` et l'erreur de `θ` au point milieu de chaque écart.

GARDE §14.5 appliquée : ce théorème est CONDITIONNEL. L'acceptation de `h` dans un
contexte Lean ne prouve pas que `h` est réalisable et ne démontre l'existence d'aucun
témoin.

## A.3 Ce que la réduction ne fait PAS

`primeGapMidpointError m = (p m + p (m+1))/2 − θ(p m)`. En écrivant
`Δ(x) = θ(x) − x`, on a `primeGapMidpointError m = g m / 2 − Δ(p m)`.
Le majorant collectif est donc, à termes d'écart près, la moyenne quadratique
classique de l'erreur de Chebyshev pondérée par `dt/t²`.

Contrôler ce majorant en `O(e^{εU})` pour tout `ε > 0` revient au critère classique de
moyenne quadratique, dont l'équivalence à RH est déjà compilée dans le dépôt en une
direction (`riemann_hypothesis_from_prime_gap_exact_mellin_subexponential`).

```text
FRONT_A_RESULT_LEVEL = A2
  (majoration collective nouvelle, insuffisante pour PrimeGapExactMellinSubexponential)
FRONT_A_PRIME_GAP_EXACT_MELLIN_SUBEXPONENTIAL_COMPILED = false
```

Aucune conclusion `REFUTED` / `IMPOSSIBLE` n'est écrite : le standard §20 n'est pas
satisfait et ne pouvait pas l'être, puisqu'aucune démonstration d'incompatibilité
n'a été obtenue.

## A.4 Contrôle numérique déterministe (pré-enregistré)

Protocole : `PROTOCOLE_PRE_ENREGISTRE.md`, écrit AVANT exécution.
Résultats : `RESULTATS_CONTROLE.txt`.

```text
REAL_WORLD_DATA : 20001 premiers réels (crible d'Ératosthène déterministe)
                  p 0 = 2, p 20000 = 224743
PRECISION       : mpmath dps = 50
DOMAINE         : m = 1..19999

C5 primeGapExactMellinTerm_upper_bound
   violations = 0 / 19999
   minimum margin (UPPER − T) = 4.617979e-11   (argmin m = 18967)

C6 primeGapExactMellinTerm_sandwich
   violations = 0 / 19999

C7 serrage (descriptif, non-falsifiant)
   max UPPER/LOWER = 2.9676596   (m = 1)
   max UPPER/T     = 1.9375758   (m = 1)

C8 primeGapExactMellinEnergy_le_midpoint_majorant
   S_exact(1,20000) = 17.8192458657
   S_upper(1,20000) = 20.0060626076
   S_exact ≤ S_upper = True
   ratio S_upper/S_exact = 1.1227222

RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false
CONTROL_REPRODUCIBLE = true (deux exécutions octet-identiques)
ALL_PREREGISTERED_CRITERIA_MET = True
```

Cohérence croisée avec 10AA-RC : même dernier premier `224743`, même `argmin m = 18967`
que le contrôle C3 de 10AA-RC.

LECTURE : la réduction est quantitativement FIDÈLE sur le domaine testé — le majorant
ne perd que ~12 % collectivement. Ceci est `EXPERIMENTAL_PLAUSIBILITY_ONLY` et n'est
pas une prémisse.

`LEAN_AND_NUMERIC_RESULTS_AGREE = true`.

---

# FRONT B — DIRECT_COLLECTIVE_GRAMMAR_BRIDGE

## B.1 Audit élargi des SORTIES (§8 de la mission)

Énumération exhaustive des théorèmes concluant `RiemannHypothesis` :

```text
RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean:465
  riemann_hypothesis_from_prime_gap_exact_mellin_subexponential
    (h : PrimeGapExactMellinSubexponential) : RiemannHypothesis
RhGapCriterion/Round26M58ScaleFourEquivalence.lean:364
  riemann_hypothesis_from_thetaMellin_subexponential
    (hE : Subexponential thetaMellinLocalEnergy) : RiemannHypothesis
```

Confirme `COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISE_COUNT = 1` de 10AA-RC (les deux
routes partagent la même chaîne énergétique, une seule prémisse ouverte).

Audit des SORTIES INTERMÉDIAIRES :

| OUTPUT | SIGNATURE | PRÉMISSES | STATUT |
|---|---|---|---|
| `constellation_gaps_pos_iff_critical_line` | `(hstrip) : (∀ g ∈ constellationGaps T, 0 < g) ↔ (∀ ρ ∈ positiveRepresentatives T, ρ.re = 1/2)` | `hstrip` (bande, acquise) | **EXIT_EQUIVALENT** (↔ compilé) |
| `card_image_zeroHeight_eq_iff_critical_line` | `((heightConstellation T).image zeroHeight).card = (heightConstellation T).card ↔ ∀ ρ ∈ heightConstellation T, ρ.re = 1/2` | aucune | **EXIT_EQUIVALENT** |
| `all_height_card_equal_iff_global_critical_line` | `(∀ T, card-image = card) ↔ ∀ ρ, IsNontrivialZetaZero ρ → ρ.re = 1/2` | aucune | **EXIT_EQUIVALENT** |
| `bounded_critical_line_gives_global` | `(hb : ∀ T, ∀ ρ ∈ positiveRepresentatives T, ρ.re = 1/2) → ∀ ρ, IsNontrivialZetaZero ρ → ρ.re = 1/2` | `hb` | passage borné→global, déjà CLOSED |

## B.2 Producteurs du membre gauche

Recherche exhaustive des théorèmes produisant le LHS de ces `↔` :

```text
constellationGaps_nonneg (T) : ∀ g ∈ constellationGaps T, 0 ≤ g   -- INCONDITIONNEL
constellationGaps_length, constellationGaps_sum                    -- INCONDITIONNELS
constellationGaps_pos_of_critical_line                             -- PART de la ligne critique
```

RÉSULTAT EXACT : le dépôt possède `0 ≤ g` inconditionnellement, et `0 < g` uniquement
DEPUIS la ligne critique. L'écart entre les deux est exactement la STRICTITÉ, c'est-à-dire
la distinction des hauteurs dans la constellation.

```text
FRONT_B_COLLECTIVE_CONSTRAINT_FOUND = strictness gap
  UPSTREAM   = constellationGaps_nonneg (compilé, inconditionnel, porteur = constellation entière)
  DOWNSTREAM = constellation_gaps_pos_iff_critical_line (↔ compilé)
  MISSING_COMPOSITION = ∀ g ∈ constellationGaps T, g ≠ 0
```

`CAN_GRAMMAR_BRIDGE_PRODUCE_PREMISE` : NON DÉMONTRÉ dans ce tour, et NON RÉFUTÉ.
Aucune impossibilité n'est écrite (§20 non satisfait, §16 respecté : une recherche
infructueuse ne conclut pas).

Conformément à §22 de la mission, cette contrainte est **EXIT_EQUIVALENT** au niveau du
membre droit et n'est donc PAS présentée comme un verrou sémantique indépendant.

```text
FRONT_B_STATUS = ACTIVE_NOT_REFUTED
FRONT_B_NEW_THEOREMS = 0
FRONT_B_DIRECT_CLOSURE = none
FRONT_B_10AA_R_LOCK_A_USED_AS_PREMISE = false
FRONT_B_10AA_R_LOCK_B_USED_AS_PREMISE = false
```

---

# FRONT C — LABELLED_ORDERED_COMPLEX_TRANSPORT

## C.1 Information effectivement conservée (résultat positif du tour)

Module : `RhGapCriterion/Round26B4ReflectedPairLabelledTransport.lean`.

```lean
theorem reflectedPair_psi_separated
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (hoff : ρ.re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧
      primitivePsiPart (reflectedPairLeftPrimitive ρ) n
        ≠ primitivePsiPart (reflectedPairRightPrimitive ρ) n

theorem reflectedPair_primitive_difference_unbounded
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (hoff : ρ.re ≠ 1 / 2) (M : ℝ) :
    ∃ j : ℕ, M < ‖reflectedPairLeftPrimitive ρ (p j) - reflectedPairRightPrimitive ρ (p j)‖
```

**CORRECTION D'UNE LECTURE HISTORIQUE.** La lecture selon laquelle
`complex_re_not_injective` détruirait l'accès réel à la séparation est infirmée sur
l'architecture actuelle : `reflectedPair_primitive_difference_unbounded` fournit DÉJÀ
une quantité **réelle** (une norme), **non bornée**, indexée par la suite **entière**
des premiers canoniques, forcée par un membre hors ligne.

```text
FRONT_C_COMPLEX_INFORMATION_PRESERVED = true (niveau psi)
FRONT_C_REAL_PROJECTION_AVAILABLE     = true (norme, non triviale, non bornée)
FRONT_C_ORDER_INFORMATION_PRESERVED   = true (indexation le long de p j)
```

## C.2 Pourquoi cela n'alimente PAS le FRONT A (analyse de direction)

Question C4 de la mission : « cette quantité peut-elle majorer ou contraindre FRONT A ? »

RÉPONSE EXACTE, par analyse de DIRECTION d'inégalité :

- FRONT C produit des résultats de type **Ω** (minoration / non-bornitude / séparation)
  à partir d'un membre hors ligne.
- FRONT A a besoin d'un résultat de type **O** (majoration uniforme supérieure)
  inconditionnel.

Une minoration sur une paire ne peut pas majorer une somme collective. La direction
Ω est d'ailleurs DÉJÀ compilée dans la chaîne terminale : la contraposée de
`riemann_hypothesis_from_thetaMellin_subexponential` est exactement
« hors ligne ⇒ énergie non sous-exponentielle ». Le FRONT C, dans sa forme actuelle,
redémontre localement une information de même direction que celle déjà acquise.

```text
FRONT_C_FEEDS_FRONT_A = false (direction Ω vs besoin O — pas d'obstruction, inadéquation de type)
FRONT_C_FEEDS_FRONT_B = candidate (séparation ⇒ distinction de membres ; non formalisée ce tour)
FRONT_C_NEW_THEOREMS = 0
FRONT_C_STATUS = ACTIVE_NOT_REFUTED
```

Ceci n'est PAS une réfutation du FRONT C : c'est une caractérisation exacte du type de
résultat qu'il produit aujourd'hui. Un transport produisant une majoration collective
resterait recevable.

## C.3 `PrimeSideLabelledEntryUniqueness`

Signature vérifiée (`def`, ligne 934). Reste une PROPOSITION non prouvée, non supposée,
non utilisée. L'ancienne inférence `≡ RH` ou « plus fort que RH » demeure RETRACTED et
n'a pas été réintroduite.

---

# SYNTHÈSE CROISÉE A/B/C

| RESULT | SOURCE_FRONT | THEOREM | FEEDS_A | FEEDS_B | FEEDS_C | COMPOSITION |
|---|---|---|---|---|---|---|
| majoration exacte par écart | A | `primeGapExactMellinTerm_upper_bound` | oui (interne) | non | non | COMPILÉE |
| encadrement exact | A | `primeGapExactMellinTerm_sandwich` | oui | non | non | COMPILÉE |
| majoration collective | A | `primeGapExactMellinEnergy_le_midpoint_majorant` | oui | non | non | COMPILÉE |
| réduction du verrou | A | `primeGapExactMellinSubexponential_of_midpoint_majorant` | oui | non | non | COMPILÉE |
| écart de strictité | B | `constellationGaps_nonneg` → `constellation_gaps_pos_iff_critical_line` | non | — | non | MANQUANTE (`g ≠ 0`) |
| séparation réelle non bornée | C | `reflectedPair_primitive_difference_unbounded` | non (Ω vs O) | candidate | — | NON FORMALISÉE |

## Réponses aux 5 questions obligatoires du §13

1. **FRONT B produit-il un contrôle de taille utilisable par A ?** NON dans ce tour.
   Les sorties de B disponibles sont `EXIT_EQUIVALENT` (↔ compilés) ; aucune loi
   quantitative de taille n'en a été extraite. Non réfuté.
2. **FRONT C produit-il une contrainte collective utilisable par B ?** CANDIDAT non
   formalisé : la séparation force la distinction de deux membres, ce qui est du même
   registre que l'écart de strictité de B. Non formalisé ce tour.
3. **FRONT C produit-il une majoration pour A ?** NON — inadéquation de direction
   (Ω produit, O requis).
4. **FRONT A isole-t-il une quantité que B/C contrôlent déjà sous un autre nom ?** OUI :
   `primeGapMidpointError`, isolée par la nouvelle réduction, est l'erreur de Chebyshev
   recentrée. Aucun théorème de B ni de C ne la majore actuellement.
5. **Une composition d'existants ferme-t-elle un raccordement ?** OUI, une seule, et
   elle a été formalisée : la composition
   `cube_difference_midpoint_identity` + monotonie de `1/t²` sur l'écart
   → `primeGapExactMellinTerm_upper_bound` → somme finie → réduction du verrou.

## CONVERGENCE DES TROIS FRONTS (résultat principal du tour)

Les trois fronts convergent sur un **unique objet manquant de même type** :

```text
MISSING_OBJECT_TYPE = UNCONDITIONAL_COLLECTIVE_UPPER_BOUND
  FRONT A : majoration de Σ (g_k · E_k² + g_k³/12)/p_k²
  FRONT B : passage de « 0 ≤ g » à « 0 < g » sur constellationGaps
  FRONT C : passage d'une séparation Ω à une majoration O
```

Aucun front ne fournit à un autre l'objet manquant sur l'architecture actuelle.
Aucun front n'est fermé.

---

# RAPPORT FINAL (§27)

```text
STARTING_MAIN_SHA = 58cb700c8cfdbdc8bb10ed8f31ba69b6bef42425
FINAL_MAIN_SHA    = (voir commit de ce tour)
REMOTE_MAIN_SHA   = (identique après push)
LOCAL_REMOTE_MATCH = true
GIT_STATUS_SHORT   = clean

ZERO_GRAMMAR_STATUS = CLOSED
PRIME_GRAMMAR_STATUS = CLOSED
PRIME_TO_ZERO_SOURCE_STATUS = CLOSED
ZERO_TO_PRIME_HISTORY_STATUS = CLOSED
EXACT_BRIDGE_STATUS = CLOSED
CRITICAL_LINE_INFORMATION_IN_EXACT_PARTNERSHIP = CLOSED
BOUNDED_TO_GLOBAL_STATUS = CLOSED

CERTIFIED_STRATEGIC_REFUTATION_COUNT = 0

COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISE_COUNT = 1
COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISES = PrimeGapExactMellinSubexponential

SEMANTIC_OPEN_LOCK_COUNT = NOT_CERTIFIED
SEMANTIC_OPEN_LOCKS = non certifiés (exhaustivité non démontrée — §8 respecté)

---- FRONT A ----
FRONT_A_STATUS = ACTIVE_NOT_REFUTED — PROGRESSION RÉELLE (niveau A2)
FRONT_A_THEOREMS_REUSED = cube_difference_midpoint_identity,
  primeGapMidpointError, thetaLocalEnergy_prime_gap_exact,
  thetaLocalEnergy_prime_gap_integrand_eq, exact_gap_integrand_intervalIntegrable,
  primeGapExactMellinTerm_lower_bound
FRONT_A_NEW_THEOREMS = 4
  primeGapExactMellinTerm_upper_bound
  primeGapExactMellinTerm_sandwich
  primeGapExactMellinEnergy_le_midpoint_majorant
  primeGapExactMellinSubexponential_of_midpoint_majorant
FRONT_A_UPPER_BOUNDS_FOUND = 3 existantes, toutes O(t), toutes insuffisantes
FRONT_A_NEW_UPPER_BOUND = oui, exacte, uniforme, sans hypothèse
FRONT_A_PRIME_GAP_EXACT_MELLIN_SUBEXPONENTIAL_COMPILED = false
FRONT_A_NUMERIC_CONTROLS = C5, C6, C7, C8 — tous critères pré-enregistrés satisfaits

---- FRONT B ----
FRONT_B_STATUS = ACTIVE_NOT_REFUTED
FRONT_B_OUTPUT_GRAPH_AUDITED = true (2 sorties RH + 4 sorties intermédiaires)
FRONT_B_COLLECTIVE_CONSTRAINTS_FOUND = 1 (écart de strictité), classée EXIT_EQUIVALENT
FRONT_B_NEW_THEOREMS = 0
FRONT_B_FEEDS_FRONT_A = false (ce tour)
FRONT_B_DIRECT_CLOSURE = none

---- FRONT C ----
FRONT_C_STATUS = ACTIVE_NOT_REFUTED
FRONT_C_LABELLED_INFORMATION_PRESERVED = true
FRONT_C_ORDER_INFORMATION_PRESERVED = true
FRONT_C_COMPLEX_INFORMATION_PRESERVED = true (niveau psi)
FRONT_C_COLLECTIVE_AGGREGATION = non atteinte (porteur reste une paire)
FRONT_C_FEEDS_FRONT_A = false (inadéquation de direction Ω/O)
FRONT_C_FEEDS_FRONT_B = candidat non formalisé
FRONT_C_NEW_THEOREMS = 0

---- SYNTHÈSE ----
CROSS_FRONT_COMPOSITIONS = 1 formalisée (interne au FRONT A)
NEW_OBJECTS_CREATED = 0
WHY_EACH_NEW_OBJECT_WAS_NECESSARY = sans objet (aucun def/structure créé ;
  uniquement 4 lemmes de composition, conformément à §14 « préférer un lemme de
  composition à une nouvelle structure »)

NEW_EXPERIMENTS_PRE_REGISTERED = 1 (10AB-C5-UPPER-BOUND, 4 contrôles)
NEW_REAL_WORLD_CONTROLS = 1 (20001 premiers réels, mpmath dps 50, 2 exécutions identiques)
RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false

NEW_PROVED_ACQUIS = 4 théorèmes FRONT A ci-dessus
NEW_IMPLEMENTATION_LIMITS = 0
NEW_NEGATIVE_GUARDS = 0
NEW_EXPERIMENTAL_EVIDENCE = serrage mesuré de l'encadrement
  (S_upper/S_exact = 1.1227222 sur 1..20000) — EXPERIMENTAL_PLAUSIBILITY_ONLY

SORRY = 0
ADMIT = 0
NEW_AXIOMS = 0
AXIOMS = [propext, Classical.choice, Quot.sound] sur les 4 nouveaux théorèmes
LEAN_BUILD_PASSED = true (lake build RhGapCriterion — 8833 jobs, identique au baseline)

RIEMANN_HYPOTHESIS_COMPILED = false

EXPECTED_RESULT = trouver une majoration existante fermant FRONT A, ou une
  composition A/B/C fournissant cette majoration.
ACTUAL_RESULT = aucune majoration existante ne convient (toutes O(t)) ; une nouvelle
  majoration exacte et son encadrement ont été démontrés, réduisant le verrou terminal
  à un énoncé élémentaire SANS intégrale ; ni B ni C ne fournissent cette majoration.
DELTA_EXPECTED_VS_ACTUAL = le verrou n'est pas fermé, mais il change de nature :
  il passe d'un énoncé d'analyse (énergie de Mellin) à un énoncé purement arithmétique
  sur les écarts premiers et l'erreur de θ au point milieu.
SCIENTIFIC_DELTA_ANALYSIS =
  1. La quantité isolée par la réduction, primeGapMidpointError, est l'erreur de
     Chebyshev recentrée. Le majorant collectif est la moyenne quadratique classique
     pondérée par dt/t².
  2. Le contrôle chiffré montre que la réduction est fidèle (perte ~12 % sur le domaine
     testé) : elle ne détruit pas l'information nécessaire.
  3. Les trois fronts convergent sur un unique type d'objet manquant : une MAJORATION
     collective inconditionnelle. FRONT C produit structurellement l'autre direction (Ω).
  4. Aucun front n'est réfuté ; le standard §20 n'est invoqué nulle part.

NEXT_TOUR_AUTHORIZED = false
```
