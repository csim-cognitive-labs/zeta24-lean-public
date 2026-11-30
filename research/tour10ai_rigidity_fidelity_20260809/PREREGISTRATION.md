# Tour 10AI — PRÉ-ENREGISTREMENT — Localisation de la perte de fidélité par ÉTAGE

```text
STARTING_MAIN_SHA = 443860583f24d22af14ba909ff9b2da94bb98894
DATE              = 2026-08-09
PRE_REGISTERED    = true (écrit AVANT tout calcul de ce tour)
FORMULA_FROZEN    = true
WINDOWS_FROZEN    = true
METRICS_FROZEN    = true
PASS_FAIL_FROZEN  = true
DETERMINISTIC     = true
REPRODUCIBLE      = true
EXPERIMENT_IS_PROOF_PREMISE = false
```

## 0. Ce que l'expérience n'est PAS

Ce n'est pas un test de RH. Ce n'est pas un test de la force terminale.

C'est un test de **fidélité de représentation** : à quel étage de la chaîne
`ZeroSource → … → CompleteGrammarBlock` deux sources distinctes deviennent-elles
indiscernables ?

Aucune conclusion de ce fichier ne peut servir de prémisse à un théorème Lean.

## 1. Ce qui est DÉJÀ PROUVÉ ce tour (et ne sera donc pas testé)

Le module Lean `RhGapCriterion/ZeroSourceFidelityAudit.lean` établit, sans
hypothèse et sans axiome hors `propext, Classical.choice, Quot.sound` :

```text
sourceZeroChannel_not_injective        : ¬ Function.Injective sourceZeroChannel
encodeZeroGrammar_not_injective        : ∀ n k, ¬ Injective (encodeZeroGrammar · n k)
zeroConstellationWindow_blind_to_multiplicity : ∀ S g T n k, égalité (rfl)
```

La question « la projection est-elle injective ? » est donc **fermée par preuve,
négativement**, et n'a plus besoin d'expérience. L'expérience ci-dessous porte sur
la question restante, qui est quantitative et non close :

> Pour une perturbation qui DÉPLACE un zéro (et non qui adjoint un point nul),
> à quel étage la différence disparaît-elle, et cet étage est-il sensible
> spécifiquement à la ligne critique ?

## 2. Étages gelés (miroir exact de la chaîne Lean)

```text
L1  channel(x)          = Σ_ρ -mult(ρ)·x^ρ / (ρ(ρ+1))          ℂ
L2  smoothedFormula(x)  = background(x) + channel(x)            ℂ
L3  primitive(x)        = x · smoothedFormula(x)                ℂ
L4  psiRecovered(x)     = prim(⌊x⌋+1) − prim(⌊x⌋)               ℂ   ← 1er FLOOR
L5  piMangoldt(x)       = (log x)⁻¹·Re(psi) − ∫₂ˣ …·Re(psi)      ℝ   ← 1re projection ℂ→ℝ
L6  primeCountReal(x)   = Σ_m μ(m)/m · piMangoldt(x^{1/m})       ℝ
L7  primeCount(n)       = ⌊primeCountReal(n)⌋ si n≥2            ℕ   ← FLOOR ENTIER
L8  primePosition(n)                                             ℕ
L9  primeGap(n)                                                  ℕ
L10 CompleteGrammarBlock(n,k)
```

`background` est indépendant de la source : il s'annule dans toute différence.
Donc **Δ_L2 ≡ Δ_L1** et **Δ_L3 ≡ x·Δ_L1** analytiquement. Ces deux identités sont
prédites AVANT calcul ; si le calcul les contredit, le script est faux, pas la
théorie.

## 3. Domaine numérique honnête (gelé)

Repris de Tour 10AH, `stage0_results.json` :

```text
EXACT_EVALUABLE_DOMAIN_5_ZEROS   = x ≤ 53
EXACT_EVALUABLE_DOMAIN_100_ZEROS = x ≤ 211
```

Aucun résultat ne sera annoncé sur 10k / 100k / 1M. La grille est

```text
X_GRID = {2.0, 2.5, 3.0, …, 211.0}  (pas 0.5)
N_GRID = {2, 3, …, 211}             (étages entiers)
```

## 4. Perturbations OFF (gelées)

Règle d'injection identique à Tour 10K (`members_for`) :

```text
β = 0.5  → membres [(0.5, γ), (0.5, −γ)]                              (2 membres)
β ≠ 0.5  → membres [(β,γ), (β,−γ), (1−β,γ), (1−β,−γ)]                 (4 membres)
```

```text
OFF_BETAS  = {0.501, 0.51, 0.55, 0.65, 0.75}
OFF_GAMMAS = {14.134725, 25.010858, 100.0}
```

soit 15 configurations OFF, chacune à 4 membres.

## 5. Contrôles ON appariés (gelés) — ON1 multiplicity-matched

Pour chaque `(β, γ)` OFF, le contrôle ON apparié est

```text
membres [(0.5, γ), (0.5, −γ)] avec multiplicité 2 chacun
```

soit **4 membres avec multiplicité**, conjugué, symétrique par réflexion
(la réflexion fixe la ligne), à la même hauteur γ, et de même nombre de
modifications. C'est l'appariement `ON1` de la doctrine.

Justification de l'appariement : le quartet OFF a 4 membres comptés avec
multiplicité ; le contrôle ON a 4 membres comptés avec multiplicité, à la même
hauteur. La seule différence structurelle est **la position horizontale**.

## 6. Métriques gelées

Pour chaque perturbation `P` et chaque étage `L` :

```text
Δ_L(P)        = sup sur la grille de |valeur(base+P) − valeur(base)|
SURVIVES_L(P) = Δ_L(P) > TOL_L
```

Tolérances gelées :

```text
TOL_L1..L6 = 1e-12   (étages réels/complexes)
TOL_L7..L10 = 0      (étages entiers : égalité exacte)
```

Vocabulaire imposé : pour L1–L6 on n'écrit jamais « égalité exacte » mais

```text
NUMERICALLY_INDISTINGUISHABLE_AT_PRECISION 1e-12
```

Grandeur principale :

```text
FIRST_LEVEL_WHERE_DIFFERENCE_DISAPPEARS(P)
  = le plus petit L tel que ¬SURVIVES_L(P)
  = ∞ si la différence survit jusqu'à L10
```

## 7. Mesure critique — spécificité ligne, PAR ÉTAGE

C'est la nouveauté du tour par rapport à 10AH, qui n'a mesuré qu'au niveau projeté.

```text
LSD(L) = #{paires (OFF, ON1 apparié) : SURVIVES_L(OFF) ∧ ¬SURVIVES_L(ON1)}
         ────────────────────────────────────────────────────────────────
                              #paires (= 15)
```

```text
PASS(L) : LSD(L) ≥ 0.80  → l'étage L est line-specific
FAIL(L) : LSD(L) ≤ 0.20  → l'étage L détecte la non-canonicité, pas la ligne
AMBIGU  : sinon
```

Contrôle de symétrie obligatoire (détecte un biais du critère) :

```text
REVERSE_LSD(L) = #{ON1 survit ∧ OFF ne survit pas} / 15
```

Si `REVERSE_LSD(L) > 0`, le critère est déclaré non concluant à cet étage.

## 8. Ce que chaque issue signifierait

```text
LSD(L1) élevé  → le canal porte une information de ligne ; H-F1 devient
                 le porteur fidèle prioritaire.
LSD(L1) ≈ 0    → même AVANT tout arrondi, le canal ne sépare pas OFF de ON
                 apparié. Ce serait un résultat NÉGATIF fort : la perte de
                 spécificité ne viendrait PAS de la compression, et H-F1/H-F2
                 perdraient leur motivation principale.
```

Les deux issues sont publiables. Aucune ne prouve ni ne réfute RH.

## 9. Étages L7–L10

Ils ne sont pas recalculés : Tour 10K les a déjà mesurés
(`intruder_first_differences.csv`, 26 configurations,
`DETECTED_BEFORE_BASELINE_BREAK`), et Tour 10AH les a réanalysés
(`LSD = 0` pour |β−1/2| ≤ 0.15, 888 paires). Ces valeurs sont **reprises**, pas
refaites, conformément à l'obligation de réutilisation.

## 10. Interdits de ce tour

```text
SIGNED_CROSS_UPPER_BOUND_TOUCHED = false
NEW_ENERGY_THEOREM               = forbidden
EXPERIMENT_AS_PROOF              = forbidden
```
