# TOUR 10AC — PROTOCOLE NUMÉRIQUE PRÉ-ENREGISTRÉ

Date d'écriture : 2026-08-08
Écrit AVANT toute exécution. Aucune constante ci-dessous n'est dérivée d'une observation
de données : toutes proviennent de théorèmes déjà compilés.

## 0. Statut épistémique

Ce contrôle est une **certification d'implémentation**. Il ne modifie AUCUN statut de
preuve. Une mesure finie n'est jamais une preuve universelle (`CLAUDE.md` §9, §13.5).

```text
RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false
PROBABILISTIC_PROOF_USED = false
```

## 1. Données — déterministes, réelles, fixées avant exécution

```text
SOURCE            = suite canonique des nombres premiers p k = Nat.nth Nat.Prime k
GENERATOR         = sympy.primerange (déterministe, aucun tirage)
FIXED_INPUT_RANGE = k ∈ [0, 20000], soit 20001 premiers, p 0 = 2, p 20000 = 224743
ARITHMETIC        = mpmath, dps = 50
COMPARISON_INDEX  = m ∈ [1, 19999]  (m et m+1 tous deux disponibles)
```

Plage identique à celle du contrôle 10AB (`CLAUDE.md` §15.5) pour comparabilité directe.

## 2. Quantités mesurées

Avec `a = p m`, `b = p (m+1)`, `θ_m = chebyshevθ (p m) = Σ_{q ≤ p m, q premier} log q`,

```text
mid m   = (a + b)/2 − θ_m                     -- primeGapMidpointError
N m     = (b − a)·(mid m)² + (b − a)³/12      -- numérateur commun
LOW m   = N m / b²                            -- borne inférieure FULL (10AC)
EXACT m = (b − a) − 2·θ_m·log(b/a) + θ_m²·(1/a − 1/b)   -- primeGapExactMellinTerm
UPP m   = N m / a²                            -- majorant midpoint (10AB)
R m     = Σ_{n < m} ((p(n+1) − p n) − log(p n))         -- résidu cumulatif
```

## 3. Questions pré-enregistrées, prédictions et tolérances

Toutes les prédictions sont des CONSÉQUENCES de théorèmes compilés. Toute violation
signifierait une erreur d'implémentation du contrôle, jamais une réfutation du théorème.

Tolérance relative unique déclarée avant exécution : `TOL_REL = 1e-30`
(mpmath dps = 50 ; marge de 20 chiffres pour l'accumulation sur 20000 termes).
Une violation est comptée si l'écart dépasse `TOL_REL · max(1, |grandeur comparée|)`.

### Q1 — `primeGapExactMellinTerm_full_lower_bound`

```text
TEST      : LOW m ≤ EXACT m
EXPECTED  : Q1_FULL_LOWER_VIOLATIONS = 0  sur les 19999 indices
CONSTANT  : aucune
```

### Q2 — `midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm`

```text
TEST      : UPP m ≤ 4 · EXACT m
EXPECTED  : Q2_FACTOR_COMPARISON_VIOLATIONS = 0
CONSTANT  : 4, DÉRIVÉE AVANT EXÉCUTION de p_succ_le_two_mul (Bertrand) :
            b ≤ 2a ⇒ b² ≤ 4a² ⇒ N/a² ≤ 4·N/b².
            Interdiction explicite d'ajuster cette constante après mesure.
CONSTANT_OR_THRESHOLD_DERIVED_BEFORE_RUN = true
```

### Q3 — fidélité terme à terme

```text
MESURE    : Q3_MAX_MIDPOINT_MAJORANT_OVER_EXACT_TERM = max_m (UPP m / EXACT m)
EXPECTED  : valeur dans [1, 4]. Borne haute 4 = conséquence de Q2.
STATUT    : DESCRIPTIF. Aucune conclusion de preuve n'en découle.
```

### Q4 — fidélité collective

```text
MESURE    : Q4_MIDPOINT_MAJORANT_SUM_OVER_EXACT_ENERGY
            = (Σ_m UPP m) / (Σ_m EXACT m)
EXPECTED  : valeur dans [1, 4]  (théorèmes primeGapExactMellinEnergy_le_midpoint_majorant
            et midpoint_majorant_le_four_mul_primeGapExactMellinEnergy)
STATUT    : DESCRIPTIF.
```

### Q5 — `primeGapMidpointError_eq_residual`

```text
TEST      : | mid m − ( R m + p 0 − log(p m) + (b − a)/2 ) |  relatif
EXPECTED  : Q5_MIDPOINT_TO_RESIDUAL_IDENTITY_ERROR = 0 à TOL_REL près
            (identité exacte compilée, sans hypothèse)
```

### Q6 — `primeGapMidpointError_eq_gap_family_sum` (partition grammaticale)

```text
TEST      : reconstruire R m par familles d'écarts —
            Σ_{d ∈ image gnat sur range m} Σ_{n < m, gnat n = d} ((g n) − log(p n))
            puis comparer à R m.
EXPECTED  : Q6_GRAMMAR_PARTITION_RECONSTRUCTION_ERROR = 0 à TOL_REL près
            (theoremC, identité exacte compilée)
```

### Q7 — contributions exactes par classe / famille

```text
MESURE    : Q7_EXACT_CLASS_OR_FAMILY_CONTRIBUTIONS
            = pour m = 20000, la table exacte { d ↦ (card F_d, Σ_{n ∈ F_d} (g n − log p n)) }
EXPECTED  : Σ_d (contribution) = R 20000 à TOL_REL près.
STATUT    : DESCRIPTIF — inventaire exact, aucune inférence.
```

### Q8 — contribution de bord

```text
MESURE    : Q8_EXACT_BOUNDARY_CONTRIBUTION = p 0 − log(p m) + (b − a)/2  à m = 19999,
            et sa part relative dans mid m.
STATUT    : DESCRIPTIF — isole ce que la partition grammaticale NE couvre pas.
```

## 4. Critère de succès du contrôle

```text
SUCCÈS  : Q1 = Q2 = 0 violations, et Q5 = Q6 = 0 à TOL_REL près.
ÉCHEC   : toute violation ⇒ FINAL_STATUS = INVESTIGATION_REQUIRED,
          jamais une conclusion négative (CLAUDE.md §13.5).
```

Q3, Q4, Q7, Q8 sont descriptifs : aucun seuil, aucun verdict n'y est attaché.

## 5. Reproduction

```bash
./venv/bin/python research/tour10ac_full_sandwich_20260808/control_10ac.py
```
