# RAPPORT TOUR 10AC — POST-10AB EXACT CLOSURE ATTACK

Date : 2026-08-08

---

## 0. GIT

```text
STARTING_MAIN_SHA          = b58ecfc3323c22c5799e6e6d88af1f11bc31c8bc
EXPECTED_STARTING_MAIN_SHA = b58ecfc3323c22c5799e6e6d88af1f11bc31c8bc
STARTING_SHA_MATCH         = true
```

`FINAL_MAIN_SHA`, `REMOTE_MAIN_SHA`, `LOCAL_REMOTE_MATCH`, `GIT_STATUS_SHORT` : voir §12.

```text
MASTER_SEMANTIC_CORRECTED     = true  (docs/RH_STRATEGIE_SEMANTIQUE.md §15, strictement sémantique)
MASTER_MATHEMATICAL_CORRECTED = true  (docs/RH_STRATEGIE_MATHEMATIQUE.md §27, signatures exactes)
CLAUDE_MD_ALIGNED             = true  (CLAUDE.md §17)
POST_10AB_CORRECTIVE_MERGED   = true  (conservé comme provenance, non supprimé)

FROZEN_ACQUIS_REOPENED = false
```

---

## 1. LA DÉMONSTRATION DE PROGRESSION

### ÉTAPE SÉMANTIQUE → IMPLÉMENTATION MATHÉMATIQUE

```text
MATHEMATICAL_STEP_ID      = 10AC-A1
SEMANTIC_PARENT_STEP_IDS  = S-A (contrôle collectif de taille ; sémantique §13.2, §14.1)
SEMANTIC_PARENT_STATEMENT = obtenir depuis l'histoire première et son organisation une
                            contrainte quantitative collective assez forte pour alimenter
                            la chaîne terminale déjà compilée
MATHEMATICAL_STATEMENT    = primeGapExactMellinSubexponential_iff_midpoint_majorant
```

**WHY_THIS_MATHEMATICS_REALIZES_THE_SEMANTIC_STEP.**
Le Tour 10AB avait réduit le contrôle de taille à une somme arithmétique, mais par une
implication SEULE. Une réduction suffisante peut détruire exactement l'information que le
contrôle de taille doit mesurer : rien n'établissait que la constellation d'écarts survivait
à la réduction. L'étape sémantique S-A exige que la contrainte porte sur le porteur
collectif SANS perte. Le `↔` compilé établit précisément cette absence de perte.

**HOW_THE_CONSTRUCTION_IS_DERIVED_FROM_THE_SEMANTIC_REASONING.**
La stratégie sémantique interdit de substituer un objet plus pauvre à une étape. On a donc
cherché non pas une nouvelle majoration, mais la RÉCIPROQUE de celle de 10AB — c'est-à-dire
la preuve que l'objet 10AB n'est pas plus pauvre. Le mécanisme est venu des acquis eux-mêmes :
la preuve 10AB de la borne inférieure calculait déjà le numérateur complet avant de le
relâcher, et la grammaire des nombres premiers contenait déjà la loi d'ordre nécessaire
(entre un premier et son double se trouve un premier). Aucun objet nouveau n'a été requis.

**WHAT_INFORMATION_IS_PRESERVED.** La totalité : la constellation entière des écarts
premiers, l'ordre, les longueurs, les déviations signées, les positions.

**WHAT_INFORMATION_IS_DISCARDED.** Un facteur multiplicatif borné entre `1` et `4`,
uniforme en `m`.

**WHY_DISCARDED_INFORMATION_IS_IRRELEVANT.** La cible est une sous-exponentialité
(`≤ C·exp(εU)` pour tout `ε > 0`). Une constante multiplicative universelle est absorbée
par `C` et ne peut ni créer ni détruire la sous-exponentialité. C'est exactement pourquoi
la constante devait être UNIVERSELLE et non dépendante de `m`.

```text
WHOLE_CONSTELLATION_CARRIER_PRESERVED = true
  (les deux membres somment sur Finset.Ico 1 ⌈2·exp U⌉₊ ; aucun écart isolé n'est porteur)

UPSTREAM_PROVED_ACQUIS = primeGapExactMellinTerm_lower_bound (sa preuve),
                         primeGapExactMellinTerm_upper_bound,
                         cube_difference_midpoint_identity,
                         p_succ_le_two_mul (Bertrand, Basic.lean:292),
                         primeGapExactMellinEnergy_le_midpoint_majorant,
                         primeGapExactMellinSubexponential_of_midpoint_majorant
DOWNSTREAM_TARGET      = PrimeGapExactMellinSubexponential
EXACT_MISSING_COMPOSITION = AUCUNE — l'étape est fermée. Ce qui reste ouvert est le
                            contrôle de taille lui-même, pas sa forme.

CLAIM_STATUS   = PROVED
PROOF_EVIDENCE = §2 ci-dessous
```

---

## 2. S-A / FRONT A

```text
LEAN_FILE  = formalization/rh_gap_criterion/RhGapCriterion/
             Round26B4PrimeGapExactMellinFullSandwich.lean
LEAN_AXIOMS       = [propext, Classical.choice, Quot.sound]   (les 12 théorèmes)
LEAN_BUILD_RESULT = lake build RhGapCriterion → succès, 8834 jobs
```

### A1_FULL_LOWER_BOUND_COMPILED = true

```text
A1_EXACT_SIGNATURE =
theorem primeGapExactMellinTerm_full_lower_bound (m : ℕ) :
    (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
        + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p (m + 1) : ℝ) ^ 2
      ≤ primeGapExactMellinTerm m
LEAN_ASSUMPTIONS = aucune
```

Le numérateur est désormais IDENTIQUE des deux côtés du sandwich ; seul le dénominateur
change. L'observation du correctif post-10AB était exacte : le terme cubique positif était
déjà calculé puis relâché.

Également compilé : `primeGapExactMellinTerm_full_sandwich`.

### A1_SUCCESSOR_PRIME_UNIFORM_BOUND_COMPILED = true

```text
theorem p_succ_le_two_mul_real (m : ℕ) : (p (m + 1) : ℝ) ≤ 2 * (p m : ℝ)
```

PROUVÉ depuis l'acquis `p_succ_le_two_mul` (`Basic.lean:292`), lui-même dérivé de
`Nat.exists_prime_lt_and_le_two_mul` (Mathlib). **Jamais ajouté comme hypothèse.**

### A1_UNIFORM_FACTOR_COMPARISON_COMPILED = true — A1_FACTOR = 4

```text
theorem midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm (m : ℕ) :
    (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
        + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2
      ≤ 4 * primeGapExactMellinTerm m
LEAN_ASSUMPTIONS = aucune
```

`4` est DÉRIVÉE avant toute mesure : `b ≤ 2a ⇒ b² ≤ 4a² ⇒ N/a² ≤ 4·(N/b²)`, avec `N ≥ 0`.
Aucune constante n'a été ajustée sur des données.

### A1_COLLECTIVE_COMPARISON_COMPILED = true

```text
theorem midpoint_majorant_le_four_mul_primeGapExactMellinEnergy (m₀ m₁ : ℕ) :
    ∑ k ∈ Finset.Ico m₀ m₁, <majorant k> ≤ 4 * primeGapExactMellinEnergy m₀ m₁

theorem primeGapExactMellinEnergy_midpoint_majorant_two_sided (m₀ m₁ : ℕ) :
    primeGapExactMellinEnergy m₀ m₁ ≤ ∑ … ∧ ∑ … ≤ 4 * primeGapExactMellinEnergy m₀ m₁
```

Porteur : la plage ENTIÈRE.

### A1_MIDPOINT_MAJORANT_EQUIVALENCE_COMPILED = true

```text
theorem primeGapExactMellinSubexponential_iff_midpoint_majorant :
    PrimeGapExactMellinSubexponential ↔
      (∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
        ∑ k ∈ Finset.Ico 1 ⌈2 * Real.exp U⌉₊,
            ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
              + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
          ≤ C * Real.exp (ε * U))

theorem riemann_hypothesis_from_midpoint_majorant_subexponential
    (h : <membre droit>) : RiemannHypothesis
```

**PORTÉE — À NE PAS SUR-LIRE.** Les DEUX membres sont OUVERTS. Le `↔` ne prouve ni l'un ni
l'autre et n'établit l'existence d'aucun témoin (garde `CLAUDE.md` §14.5). Il établit que
la réduction 10AB est SANS PERTE. Une équivalence n'a jamais interdit une démonstration.

### A2_MIDPOINT_ERROR_RESIDUAL_IDENTITY_COMPILED = true

```text
A2_EXACT_SIGNATURE =
theorem primeGapMidpointError_eq_residual (m : ℕ) :
    primeGapMidpointError m
      = R m + (p 0 : ℝ) - Real.log (p m) + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2
LEAN_ASSUMPTIONS = aucune (bridge est appliqué à enumeration_bookkeeping, un THÉORÈME)

A2_THEOREMS_REUSED = bridge, enumeration_bookkeeping, theoremC
```

Conforme au contenu exact prédit par le correctif post-10AB §5.1.

### A2_GRAMMAR_COMPOSITION_FOUND = true

```text
theorem primeGapMidpointError_eq_gap_family_sum (m : ℕ) :
    primeGapMidpointError m
      = (∑ d ∈ (Finset.range m).image gnat,
            ∑ n ∈ (Finset.range m).filter (fun n => gnat n = d),
              ((g n : ℝ) - Real.log (p n)))
        + (p 0 : ℝ) - Real.log (p m) + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2
```

Le contenu entier du verrou FRONT A est réécrit dans la grammaire des écarts premiers.

```text
A2_COLLECTIVE_BOUND_FOUND = false
```

Motif : `theoremC` est une IDENTITÉ exacte. Elle recompose sans borner. Le manque est une
loi de taille, pas une identité supplémentaire.

### FRONT_A_REMAINING_LOCK

```text
majorer  ∑_{k ∈ Ico 1 ⌈2e^U⌉} (g_k · E_k² + g_k³/12) / p_k²   par  C·exp(εU), ∀ε>0
avec E_k = primeGapMidpointError k = R k + p 0 − log(p k) + g_k/2
```

Forme désormais strictement arithmétique ET démontrée fidèle à la mesure collective.

---

## 3. S-B / FRONT B

### ROUTE B1 — partition grammaticale du majorant

```text
B1_GRAMMAR_PARTITION_OF_MIDPOINT_MAJORANT = true
B1_BOUND_FOUND = false
B1_BOUND_EXACT_STATEMENT = n/a
```

`primeGapMidpointError_eq_gap_family_sum` fournit la partition exacte : familles d'écarts
`F_d`, plus deux termes de bord explicitement identifiés (`p 0 − log(p m)` et `g_m/2`).
Certifiée numériquement (Q6, Q7, Q8). Elle ne borne rien : la partition seule n'est pas un
progrès terminal, conformément à la mise en garde du prompt.

### ROUTE B2 — énergie reconstruite et porteur commun

```text
B2_PARTNERSHIP_ENERGY_COMPOSITION = raccordement de PORTEUR compilé
theorem R_eq_Tmode_add_aT_zero {m : ℕ} (hm : 1 ≤ m) : R m = Tmode m + aT 0
theorem primeGapMidpointError_eq_Tmode_affine {m : ℕ} (hm : 1 ≤ m) :
    primeGapMidpointError m
      = Tmode m + aT 0 + (p 0 : ℝ) - Real.log (p m)
        + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2
```

**Fait nouveau, établi par l'audit de signatures 10AC et jamais composé auparavant :**

```text
aT n = (g n : ℝ) - Real.log (p n)                             Basic.lean:1026
R m  = ∑ n ∈ range m, ((g n : ℝ) - Real.log (p n))            Basic.lean:36
canonicalTEnergy U = VTkernel aT (Real.exp U) (canonicalTHorizon U)
                                                   Round25G2CEnergyBridge.lean:185
```

`aT` est LITTÉRALEMENT le sommand de `R`. Le FRONT A (linéaire en `aT`) et le FRONT B
(bilinéaire en `aT`) portent donc sur la MÊME suite d'amplitudes.

```text
B2_ZERO_GRAMMAR_ACTUALLY_USED    = false  (le raccordement compilé est prime-side)
B2_PRIME_GRAMMAR_ACTUALLY_USED   = true   (theoremC, gnat, familles, Tmode)
B2_EXACT_BRIDGE_ACTUALLY_USED    = true   (bridge + enumeration_bookkeeping)
B2_COLLECTIVE_BOUND_FOUND        = false
```

`B2_ZERO_GRAMMAR_ACTUALLY_USED = false` est déclaré honnêtement : la route B2 telle que
compilée ce tour n'est donc PAS une réalisation complète du FRONT B. Elle rend seulement
le verrou énonçable dans `Tmode`, l'objet que
`zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy` relie au côté zéro. La
composition avec ce dernier reste à faire.

### FRONT_B_REMAINING_LOCKS

```text
1. loi de taille sur les contributions par famille dans theoremC (absente)
2. composition effective de primeGapMidpointError_eq_Tmode_affine avec
   zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy (non faite)
```

Le « strictness gap `0 < g` » de 10AB reste classé `EXIT_EQUIVALENT` et n'est PAS compté
comme verrou indépendant (interdiction §15.3 respectée).

---

## 4. S-C / FRONT C

### ROUTE C1 — table / raffinement → propriété collective

```text
C1_LABELLED_INFORMATION_PRESERVED_TO_COLLECTIVE_LEVEL = true
C1_COLLECTIVE_QUANTITY = ∑' ρ, zeroPrimeStepContribution ρ n k
                         (somme sur TOUTE la constellation, via
                          summable_zeroPrimeStepContribution + row_telescoping)
C1_FEEDS_FRONT_B = partiellement (même indexation première, pas de quantité commune)
C1_FEEDS_FRONT_A = false
```

**Maillon manquant EXACTEMENT localisé.** L'« incrément d'histoire première » de
`prime_history_increment_eq_tsum_zeroPrimeStepContribution_add_background` est

```text
smoothedVonMangoldtSum ((p (n+k+1) : ℕ) : ℝ) - smoothedVonMangoldtSum ((p (n+k) : ℕ) : ℝ)
smoothedVonMangoldtSum (x : ℝ) : ℂ
  := ∑ n ∈ Finset.range ⌈x⌉₊, (Λ n : ℂ) * (1 - (n : ℂ) / (x : ℂ))
```

— une somme sommatoire LISSÉE (noyau de Perron `1 − n/x`), à valeurs COMPLEXES.

Ce n'est PAS `aT n = (g n : ℝ) − Real.log (p n)`, l'incrément élémentaire sur lequel les
FRONTS A et B sont maintenant tous deux raccordés. Aucun théorème compilé du dépôt ne relie
ces deux quantités.

```text
EXACT_MISSING_LINK = égalité compilée entre l'incrément de smoothedVonMangoldtSum aux
                     points premiers et l'incrément élémentaire aT / chebyshevθ
STATUS = MISSING_COMPOSITION
```

Ce n'est ni une obstruction, ni une impossibilité, ni un `REFUTED`. Aucun drapeau du
standard §13.5 n'est invoqué.

### ROUTE C2 — séparation interne → budget collectif

```text
C2_SEPARATION_AGGREGATED = false
C2_PRIME_SIDE_COMPARISON_FOUND = false
C2_FEEDS_FRONT_B = false
C2_FEEDS_FRONT_A = false
```

Aucune tentative de transformer directement une minoration `Ω` en majoration `O` n'a été
faite (interdiction du prompt §7 respectée). La composition intermédiaire recherchée
—séparation interne → quantité positive agrégée → recomposition collective → comparaison
prime-side— bute sur le MÊME maillon que C1 : les objets de séparation
(`reflectedPair_psi_separated`, `reflectedPair_primitive_difference_unbounded`) vivent dans
`primitivePsiPart` / `nontrivialZeroResidueTerm`, du côté lissé, tandis que la quantité
prime-side désormais disponible est `aT`. Le maillon absent est le même qu'en C1.

```text
FRONT_C_REMAINING_LOCKS = 1 (le même maillon qu'en C1)
```

Aucun objet nouveau n'a été créé : l'audit démontre que le rôle manquant n'est rempli par
aucun objet existant, mais la création est reportée au tour qui l'attaquera.

---

## 5. ROUTES ET COMPARAISON

```text
FOR_EACH_OPEN_SEMANTIC_STEP_ROUTE_1 :
  S-A → ROUTE A1 (full sandwich + loi d'ordre de Bertrand)      → RÉUSSIE
  S-B → ROUTE B1 (partition grammaticale par familles)          → identité, pas de borne
  S-C → ROUTE C1 (table / raffinement / télescopage)            → maillon absent nommé

FOR_EACH_OPEN_SEMANTIC_STEP_ROUTE_2 :
  S-A → ROUTE A2 (midpointError → résidu cumulatif → grammaire) → identité, pas de borne
  S-B → ROUTE B2 (énergie reconstruite / porteur Tmode)         → porteur commun, pas de borne
  S-C → ROUTE C2 (séparation interne → budget collectif)        → même maillon absent qu'en C1
```

**ROUTE_COMPARISONS.**
A1 et A2 sont réellement distinctes : A1 est analytique-géométrique (monotonie de `1/t²` sur
l'écart, loi d'ordre des premiers) ; A2 est arithmétique-grammaticale (télescopage du résidu
cumulatif, partition par familles). A1 a fermé sa cible ; A2 a produit une identité exacte
mais aucune borne. A1 était la bonne route pour la question de FIDÉLITÉ ; A2 est la bonne
route pour la question de TAILLE, et c'est là qu'elle bute.

C1 et C2 partagent le même point de blocage. Ce n'est pas un renommage : ce sont deux
mécanismes distincts (télescopage sommatoire contre séparation de paire réfléchie) qui
échouent sur la même arête de composition, ce qui RENFORCE l'identification du maillon.

---

## 6. VERROUS

```text
CERTIFIED_LOCKS = 1
LOCK_ID = LOCK-10AC-SIZE
```

```text
LOCK_SEMANTIC_STEP_IDS       = S-A (contrôle collectif de taille)
LOCK_MATHEMATICAL_STATEMENT  = ∀ε>0, ∃C>0, ∀U≥0,
    ∑_{k ∈ Ico 1 ⌈2e^U⌉} (g_k·E_k² + g_k³/12)/p_k² ≤ C·e^{εU}
    avec E_k = R k + p 0 − log(p k) + g_k/2
LOCK_UPSTREAM_PROVED         = les 12 théorèmes 10AC + les 4 théorèmes 10AB
LOCK_DOWNSTREAM_TARGET       = RiemannHypothesis
    (via riemann_hypothesis_from_midpoint_majorant_subexponential)
LOCK_MISSING_COMPOSITION     = une LOI DE TAILLE sur les contributions par famille d'écarts.
    Toutes les partitions disponibles sont des identités exactes.
LOCK_NOT_ALREADY_PROVED_EVIDENCE = aucun `Subexponential` inconditionnel du dépôt ne porte
    sur cette somme ; toutes les instances inconditionnelles sont bornées par construction
    (constat 10V, non révoqué).
LOCK_NOT_EXIT_EQUIVALENT_EVIDENCE = ATTENTION, HONNÊTETÉ REQUISE : ce verrou EST de force
    RH, et le fichier 10Y le déclare explicitement. Il ne s'agit donc PAS d'une contrainte
    intermédiaire non équivalente à la sortie. Conformément à l'acquis gravé, une
    équivalence avec RH n'interdit pas une démonstration ; mais il est interdit de présenter
    ce verrou comme une loi indépendante.
LOCK_NOT_RENAMED_OLD_LOCK_EVIDENCE = c'est la MÊME prémisse ouverte que 10AA-RC / 10AB
    (`PrimeGapExactMellinSubexponential`), désormais sous une seconde forme démontrée
    ÉQUIVALENTE. Aucun verrou nouveau n'a été créé ; le nombre reste 1.
LOCK_CIRCULARITY_CHECK       = l'énoncé ne mentionne ni zéro, ni ζ, ni ligne critique.
    Il est construit depuis `p` et `chebyshevθ` seuls. Aucune prémisse RH n'y entre.
```

```text
SEMANTIC_OPEN_LOCK_COUNT = NOT_CERTIFIED
COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISE_COUNT = 1
```

### Deux hypothèses, attaquées dès ce tour

```text
HYPOTHESIS_1 = HYP-FAMILY-CANCELLATION
  Les contributions par famille d'écarts de theoremC se compensent à l'ordre requis :
  la contribution de chaque famille F_d croît, mais la somme signée sur les familles
  reste sous-exponentielle en raison du changement de signe observé entre petits et
  grands écarts.

HYPOTHESIS_1_SUPPORT = Q7 mesure un changement de signe NET et structuré : toutes les
  familles d ≤ 10 ont une contribution NÉGATIVE (d=2 : −21494.6, d=4 : −16632.2,
  d=6 : −19475.0, d=8 : −4877.2, d=10 : −2314.7) et toutes les familles d ≥ 12 une
  contribution POSITIVE (d=12 : +1522.8, … d=38 : +1659.2). La somme totale
  R 20000 = 494.67 est de trois ordres de grandeur inférieure aux contributions
  individuelles. C'est une compensation massive, exacte et déterministe.
HYPOTHESIS_1_EXPECTED_TRUE  = le seuil de changement de signe reste stable et la
  compensation persiste à toute échelle.
HYPOTHESIS_1_EXPECTED_FALSE = le seuil dérive et une famille domine asymptotiquement.
HYPOTHESIS_1_FIRST_ATTACK   = FAITE ce tour (mesure Q7). Statut : EXPERIMENTAL.
  La compensation est CERTIFIÉE sur le domaine fixé, JAMAIS prouvée universellement.
  Prochaine étape formelle : chercher si le seuil `d ≈ log(p)` est dérivable de la
  grammaire, ce qui reformulerait la loi de taille en une loi de seuil.

HYPOTHESIS_2 = HYP-COBOUNDARY-TRANSPORT
  `grammar_coboundary_does_not_break_subexponentiality` s'applique désormais aux
  incréments de `Tmode`, puisque `primeGapMidpointError_eq_Tmode_affine` raccorde le
  verrou à `Tmode`. La décomposition
  `transformation_conditioned_increment_decomposition` écrit ces incréments comme
  innovation + cobord grammatical borné.

HYPOTHESIS_2_SUPPORT = les trois théorèmes sont compilés et, depuis ce tour, portent sur
  le même objet. Le cobord `grammarPotentialV2` est à valeurs dans un ensemble FINI, donc
  borné, ce qui est exactement l'hypothèse `0 ≤ phi n ≤ 1` du théorème de transport.
HYPOTHESIS_2_EXPECTED_TRUE  = le contrôle de taille se réduit à celui de l'innovation seule.
HYPOTHESIS_2_EXPECTED_FALSE = l'innovation `6k + 3·grammarCrossV2 − log(p n)` n'est pas
  plus contrôlable que `aT` elle-même, le transport étant alors une tautologie.
HYPOTHESIS_2_FIRST_ATTACK   = FAITE ce tour, PARTIELLEMENT : le raccordement de porteur
  (`primeGapMidpointError_eq_Tmode_affine`) est COMPILÉ, ce qui rend l'hypothèse
  énonçable pour la première fois. L'application du transport ne l'est pas.
  OBSTACLE IDENTIFIÉ : le théorème de transport borne `|∑ innovation|` (LINÉAIRE),
  alors que le verrou est QUADRATIQUE en `E_k`. Le transport devra être appliqué à
  l'intérieur du carré, pas à la somme.
```

Aucun `LOCK FOUND → STOP` : les deux hypothèses ont reçu une première attaque effective.

---

## 7. NUMÉRIQUE

```text
NUMERIC_PROTOCOL_PRE_REGISTERED = true
  research/tour10ac_full_sandwich_20260808/PROTOCOLE_PRE_ENREGISTRE.md
  (écrit AVANT exécution ; constante 4 dérivée de Bertrand avant toute mesure)
REAL_WORLD_DATA_SOURCE = suite canonique des nombres premiers, crible déterministe
FIXED_INPUT_RANGE      = 20001 premiers, p 0 = 2, p 20000 = 224743, mpmath dps = 50
TOL_REL                = 1e-30 (déclarée avant exécution)
```

```text
Q1_FULL_LOWER_VIOLATIONS                 = 0 / 19999
  minimum margin (exact − low) = 4.599374934e-11 at m = 18967
Q2_FACTOR_COMPARISON_VIOLATIONS          = 0 / 19999
Q3_MAX_MIDPOINT_MAJORANT_OVER_EXACT_TERM = 1.937575802 at m = 1   (borne prouvée : ≤ 4)
Q4_MIDPOINT_MAJORANT_SUM_OVER_EXACT_ENERGY = 1.122722182
  S_lower (10AC) = 16.890376639
  S_exact        = 17.8192458657
  S_upper (10AB) = 20.0060626076
  S_exact/S_lower = 1.054993991
Q5_MIDPOINT_TO_RESIDUAL_IDENTITY_ERROR    = 3.497052396e-47   PASS
Q6_GRAMMAR_PARTITION_RECONSTRUCTION_ERROR = 4.924235125e-49   PASS
Q7_EXACT_CLASS_OR_FAMILY_CONTRIBUTIONS    = 40 familles ; R 20000 = 494.665828124
  d ≤ 10 : contributions NÉGATIVES ; d ≥ 12 : contributions POSITIVES (table complète
  dans RESULTATS_CONTROLE.txt)
Q8_EXACT_BOUNDARY_CONTRIBUTION            = voir RESULTATS_CONTROLE.txt

CRITÈRE DE SUCCÈS PRÉ-ENREGISTRÉ = SUCCÈS (Q1 = Q2 = 0 ; Q5, Q6 PASS)

RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false
PROBABILISTIC_PROOF_USED = false
```

Reproduction :
`./venv/bin/python research/tour10ac_full_sandwich_20260808/control_10ac.py`

Ces mesures certifient l'IMPLÉMENTATION. Elles ne modifient AUCUN statut de preuve.

Cohérence avec 10AB : `S_exact` et `S_upper` reproduisent exactement les valeurs 10AB
(17.8192458657 / 20.0060626076 / ratio 1.1227222). L'écart sur `min margin`
(4.599374934e-11 contre 4.617979e-11 en 10AB) provient du numérateur COMPLET de la nouvelle
borne inférieure, plus serrée : c'est l'écart ATTENDU, de signe correct.

---

## 8. FORMEL

```text
NEW_OBJECTS_CREATED = 0
WHY_EACH_NEW_OBJECT_WAS_NECESSARY = n/a — aucun `def` n'a été créé. Le majorant midpoint
  est resté exprimé inline, comme l'exigeait le prompt §4.3.

NEW_LEAN_THEOREMS = 12
  primeGapExactMellinTerm_full_lower_bound
  primeGapExactMellinTerm_full_sandwich
  p_succ_le_two_mul_real
  midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm
  midpoint_majorant_le_four_mul_primeGapExactMellinEnergy
  primeGapExactMellinEnergy_midpoint_majorant_two_sided
  primeGapExactMellinSubexponential_iff_midpoint_majorant
  riemann_hypothesis_from_midpoint_majorant_subexponential
  primeGapMidpointError_eq_residual
  primeGapMidpointError_eq_gap_family_sum
  R_eq_Tmode_add_aT_zero
  primeGapMidpointError_eq_Tmode_affine

SORRY = 0
ADMIT = 0
NEW_AXIOMS = 0
AXIOMS = [propext, Classical.choice, Quot.sound]  (les 12, vérifié par #print axioms)
LEAN_BUILD_PASSED = true  (lake build RhGapCriterion → 8834 jobs, succès)
```

---

## 9. SYNTHÈSE

### CROSS_FRONT_COMPOSITIONS

```text
1. A2 → B  : primeGapMidpointError_eq_residual place le contenu du verrou FRONT A dans
             `R`, objet déjà partitionné par la grammaire (theoremC). COMPILÉ.
2. B  → A  : R_eq_Tmode_add_aT_zero + primeGapMidpointError_eq_Tmode_affine placent ce
             contenu dans `Tmode`, le porteur du FRONT B. COMPILÉ.
3. A1 → tous : l'équivalence rend interchangeables les deux formes du verrou, donc toute
             borne obtenue par B ou C sur l'une vaut pour l'autre. COMPILÉ.
4. C  → A  : BLOQUÉ, maillon exactement nommé (§4).
```

### EXPECTED_RESULT vs ACTUAL_RESULT

```text
EXPECTED_RESULT (prompt §4) = full lower bound, Bertrand, comparaison de facteur 4,
                              équivalence de sous-exponentialité
ACTUAL_RESULT               = les quatre obtenus, plus le raccordement B2 non prévu
DELTA_EXPECTED_VS_ACTUAL    = +1 acquis (raccordement de porteur A↔B via aT/Tmode)
                              −0 : aucune cible A1 manquée
```

**DELTA_ANALYSIS.** La prédiction du correctif post-10AB était exacte dans les trois détails
vérifiables : (i) le terme cubique était déjà calculé puis relâché ; (ii) Bertrand était déjà
dans le dépôt et n'a pas eu à être supposé ; (iii) la constante `4` sortait effectivement de
`b ≤ 2a`. Le seul écart est un GAIN : l'audit de signatures a révélé que `aT` est
littéralement le sommand de `R`, fait présent dans le dépôt depuis longtemps mais jamais
composé, ce qui a permis le raccordement B2.

L'écart NÉGATIF, lui, est ailleurs et doit être dit clairement : aucune des routes A2, B1,
B2, C1, C2 n'a produit de BORNE. Toutes ont produit des identités exactes ou des
raccordements de porteur. La cible §3 du prompt — « réduire ou fermer le verrou » — est
atteinte pour la RÉDUCTION (le verrou est maintenant sous deux formes équivalentes, sans
intégrale, entièrement grammaticale) et NON atteinte pour la FERMETURE.

```text
NEW_PROVED_ACQUIS = les 12 théorèmes ci-dessus
NEW_IMPLEMENTATION_LIMITS = aucune
NEW_NEGATIVE_GUARDS = aucun
NEW_EXPERIMENTAL_EVIDENCE = Q1–Q8 (certification d'implémentation ; Q7 = compensation
  massive et structurée entre familles d'écarts, support de HYPOTHESIS_1)

CERTIFIED_STRATEGIC_REFUTATION_COUNT = 0
```

### Comparaison explicite avec 10AB

```text
CONFIRMÉ  : les 4 acquis 10AB, reproduits numériquement à l'identique.
CONFIRMÉ  : FRONT_C_FEEDS_FRONT_A = false, pour un motif SUPPLÉMENTAIRE et indépendant
            (maillon smoothedVonMangoldtSum ↮ aT), s'ajoutant au motif de direction Ω/O.
ÉTENDU    : MIDPOINT_MAJORANT_EQUIVALENT passe de NOT_YET_PROVED à PROVED.
RIEN N'EST RÉTRACTÉ.
```

```text
RIEMANN_HYPOTHESIS_COMPILED = false
NEXT_TOUR_AUTHORIZED = false
```

### NEXT_EXACT_ATTACK

```text
1. HYPOTHESIS_1 : dériver de la grammaire le seuil de changement de signe entre familles
   d'écarts mesuré en Q7, et le transformer en loi de taille.
2. HYPOTHESIS_2 : appliquer grammar_coboundary_does_not_break_subexponentiality À
   L'INTÉRIEUR du carré E_k², l'obstacle identifié étant que le transport est linéaire
   et le verrou quadratique.
3. FRONT C : compiler l'égalité manquante entre l'incrément de smoothedVonMangoldtSum aux
   points premiers et aT — condition nécessaire pour que C alimente A ou B.
```
