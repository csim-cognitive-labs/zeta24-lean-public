/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M58MarkedStateGram

/-!
# Tour 10E — comparaison bidirectionnelle B4 ↔ énergie d'état marqué, CONDITIONNELLE

## Objet sémantique réalisé

La **compensation** entre deux lectures de la même voix : l'énergie B4 et l'énergie de l'état
marqué.

## Contenu — TOUT EST CONDITIONNEL À `hmax`

Les deux comparaisons portent **toutes** les hypothèses suivantes, jamais cachées :

```text
hU   : Real.log 12 ≤ U
hmax : ∀ i ∈ range (canonicalTHorizon (U + log 2)),
       ∀ j ∈ range (canonicalTHorizon U),
         scaleSubBreak U i (j+1) − scaleSubBreak U i j ≤ L
```

* `thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder` :
  `B4 ≤ 2·(énergie d'état marqué) + (27/64)·L²·exp(−U)` ;
* `weightedMarkedStateEnergy_le_two_B4_plus_remainder` :
  `(énergie d'état marqué) ≤ 2·B4 + (9/32)·L²·exp(−U)`.

## VERROU EXACT — le reste n'est PAS sous-exponentiel

`cellLength_le_four_prime_gap` donne `L ≤ 4·(p(j+2) − p(j+1))`. Inconditionnellement, le seul
majorant disponible du gap premier est de type Bertrand, soit `L ≲ exp U`, d'où

```text
L² · exp(−U)  ≲  exp U      — TAUX 1.
```

Pour que le reste soit sous-exponentiel il faudrait `L ≲ exp(U/2 + ε)`, c'est-à-dire une borne
sur les écarts premiers de force RH. Par conséquent :

```text
ALGEBRAIC_TWO_SIDED_COMPARISON_PROVED            = true
TWO_SIDED_COMPARISON_HAS_EXPLICIT_HMAX           = true
REMAINDER_SUBEXPONENTIAL_FROM_AVAILABLE_THEOREMS = false
SUBEXPONENTIAL_B4_IFF_SUBEXPONENTIAL_MARKED_STATE = false
MARKED_STATE_EQUIVALENCE_CONDITIONED_BY_RH_STRENGTH_CELL_BOUND = true
```

**INTERDICTION** : ne jamais employer cette comparaison bidirectionnelle comme une réduction
terminale, ni annoncer `B4 ≍ énergie d'état marqué` sans son hypothèse `hmax` et sans dire que
le reste est de taux `1`.

## Provenance et discipline

Contenu **DÉPLACÉ** (non dupliqué) depuis `Round26B4TerminalArithmeticClosurePrototype.lean`,
qui n'était pas dans le graphe racine. Le prototype importe désormais ce module ; aucune
définition n'est dupliquée, aucun objet canonique n'est réimplémenté.

Inconditionnel sauf mention explicite d'hypothèse dans la signature. Zéro `sorry`, zéro
`admit`, aucun nouvel axiome.
-/

noncomputable section

open Finset Filter Complex Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace RhGap

/-! ## §22 — strict gain on the geometric contribution alone, conditioned on an explicit
maximal cell length / maximal prime gap (master §20bis).

**Scope discipline (mission §4): this section bounds `Σ G/w`, the geometric contribution
only.** It is not a bound on B4: the centered-mean contribution `Σ d²/w` remains entirely
open. `L` (resp. `G`) below is an explicit hypothesis supplied by the caller, never an
asserted estimate on the true distribution of prime gaps; no gap-distribution fact is
introduced as an axiom or admitted lemma. -/

/-- **Every cell length is at most `4` times the corresponding prime gap.** The clamp
(`scaleSubBreak` built from `max`/`min` against `windowBreak`) is nonexpansive, so the cell
can only be shorter than the raw `4·gap` prime spacing. -/
theorem cellLength_le_four_prime_gap (U : ℝ) (i j : ℕ) :
    scaleSubBreak U i (j + 1) - scaleSubBreak U i j
      ≤ 4 * ((p (j + 2) : ℝ) - (p (j + 1) : ℝ)) := by
  have hle : (4 : ℝ) * (p (j + 1) : ℝ) ≤ 4 * (p (j + 1 + 1) : ℝ) := by
    have : (p (j + 1) : ℝ) ≤ (p (j + 1 + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 1 + 1)
    linarith
  have hX : windowBreak U i ≤ windowBreak U (i + 1) := windowBreak_step_nonneg U i
  have hclamp := max_min_clamp_diff (4 * (p (j + 1) : ℝ)) (4 * (p (j + 1 + 1) : ℝ))
    (windowBreak U i) (windowBreak U (i + 1)) hle hX
  have hj2 : j + 1 + 1 = j + 2 := by omega
  rw [hj2] at hclamp
  unfold scaleSubBreak
  rw [show j + 1 + 1 = j + 2 from by omega] at *
  rw [hclamp]
  have h1 : min (4 * (p (j + 2) : ℝ)) (windowBreak U (i + 1)) ≤ 4 * (p (j + 2) : ℝ) :=
    min_le_left _ _
  have h2 : (4 : ℝ) * (p (j + 1) : ℝ) ≤ max (4 * (p (j + 1) : ℝ)) (windowBreak U i) :=
    le_max_left _ _
  have hgap : (0:ℝ) ≤ 4 * ((p (j + 2) : ℝ) - (p (j + 1) : ℝ)) := by linarith
  exact max_le hgap (by linarith)

/-- **The left endpoint of every cell is at least `exp U`.** Direct consequence of
`windowBreak_ge` and the outer `max` in `scaleSubBreak`'s definition. -/
theorem scaleSubBreak_ge_exp (U : ℝ) (i j : ℕ) :
    Real.exp U ≤ scaleSubBreak U i j :=
  le_trans (windowBreak_ge U i) (le_max_left _ _)

/-- **Cubic single-cell bound rewritten against the uniform lower endpoint `exp U`.** Same
constant `9/64` as `geometricCellVariance_div_le_cubic`, with the cell-dependent denominator
`a^2` replaced by the uniform, row/column-independent `exp(2U)` via `a ≥ exp U`. -/
theorem geometricCellVariance_div_le_cubic_uniform (U : ℝ) (i j : ℕ) :
    geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      ≤ (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
          / Real.exp (2 * U) := by
  have hexp : (0:ℝ) < Real.exp U := Real.exp_pos U
  have ha : (0:ℝ) < scaleSubBreak U i j :=
    lt_of_lt_of_le hexp (scaleSubBreak_ge_exp U i j)
  have hstep := scaleSubBreak_step_nonneg U i j
  rcases lt_or_eq_of_le hstep with hlt | heq
  · have hcub := geometricCellVariance_div_le_cubic ha hlt
    have hnum : (0:ℝ) ≤ (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 := by
      have hnn : (0:ℝ) ≤ scaleSubBreak U i (j + 1) - scaleSubBreak U i j := by linarith
      positivity
    have hsq : Real.exp (2 * U) ≤ (scaleSubBreak U i j) ^ 2 := by
      have h1 := scaleSubBreak_ge_exp U i j
      have hEq2 : Real.exp (2 * U) = (Real.exp U) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hEq2]
      nlinarith [hexp.le, h1]
    have hstep2 :
        (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 / (scaleSubBreak U i j) ^ 2
          ≤ (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 / Real.exp (2 * U) :=
      div_le_div_of_nonneg_left hnum (Real.exp_pos (2 * U)) hsq
    calc geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
        ≤ (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / (scaleSubBreak U i j) ^ 2 := hcub
      _ = (9 / 64) * ((scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / (scaleSubBreak U i j) ^ 2) := by ring
      _ ≤ (9 / 64) * ((scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / Real.exp (2 * U)) := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ = (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / Real.exp (2 * U) := by ring
  · rw [← heq]
    simp [geometricCellVariance]

/-- **`GEOMETRIC_SUM_LE_MAXCELLLENGTH` — the geometric contribution alone, bounded by an
explicit uniform maximal cell length `L`.** Not a bound on B4: the centered-mean contribution
`Σ d²/w` is untouched. `L` is an explicit hypothesis (`hmax`), not an asserted estimate; no
prime-gap-distribution fact is used. Proof: `G/w ≤ (9/64) ℓ³/exp(2U) ≤ (9/64) L² ℓ/exp(2U)`
cellwise (using `0 ≤ ℓ ≤ L`), sum via `Finset.sum_le_sum`, then close with the exact total
length telescoping `scaleSubBreak_length_total_telescopes`. -/
theorem geometricContribution_sum_le_of_maxCellLength
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ (9 / 64) * L ^ 2 * Real.exp (-U) := by
  have hcell : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          ≤ (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
              / Real.exp (2 * U) := by
    intro i hi j hj
    have hcubU := geometricCellVariance_div_le_cubic_uniform U i j
    have hell0 : (0:ℝ) ≤ scaleSubBreak U i (j + 1) - scaleSubBreak U i j :=
      sub_nonneg.mpr (scaleSubBreak_step_nonneg U i j)
    have hellL : scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L := hmax i hi j hj
    have hcube_le :
        (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
          ≤ L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
      have h1 : (0:ℝ) ≤ L - (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by linarith
      have h2 : (0:ℝ) ≤ L + (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by linarith
      nlinarith [mul_nonneg (mul_nonneg hell0 h1) h2]
    have hexp2pos : (0:ℝ) < Real.exp (2 * U) := Real.exp_pos _
    have hstep3 :
        (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 / Real.exp (2 * U)
          ≤ (9 / 64) * (L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j))
              / Real.exp (2 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube_le (by norm_num)) hexp2pos.le
    calc geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
        ≤ (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / Real.exp (2 * U) := hcubU
      _ ≤ (9 / 64) * (L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j))
            / Real.exp (2 * U) := hstep3
      _ = (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
            / Real.exp (2 * U) := by ring
  calc
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
              / Real.exp (2 * U) :=
      Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => hcell i hi j hj))
    _ = (9 / 64) * L ^ 2 / Real.exp (2 * U) *
        ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = (9 / 64) * L ^ 2 / Real.exp (2 * U) * Real.exp U := by
      rw [scaleSubBreak_length_total_telescopes hU]
    _ = (9 / 64) * L ^ 2 * Real.exp (-U) := by
      have hUne : Real.exp U ≠ 0 := (Real.exp_pos U).ne'
      have hsplit : Real.exp (2 * U) = Real.exp U * Real.exp U := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.exp_neg, hsplit]
      field_simp

/-- **`GEOMETRIC_SUM_LE_MAXPRIMEGAP` — corollary in terms of an explicit maximal prime
gap `G`.** Combines `cellLength_le_four_prime_gap` with
`geometricContribution_sum_le_of_maxCellLength` at `L := G`. As above, `G` is an explicit
hypothesis (`hgap`), never an asserted prime-gap estimate; this remains a bound on the
geometric contribution alone, not on B4. -/
theorem geometricContribution_sum_le_of_maxPrimeGap
    {U G : ℝ} (hU : Real.log 12 ≤ U)
    (hgap : ∀ j ∈ Finset.range (canonicalTHorizon U),
      4 * ((p (j + 2) : ℝ) - (p (j + 1) : ℝ)) ≤ G) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ (9 / 64) * G ^ 2 * Real.exp (-U) :=
  geometricContribution_sum_le_of_maxCellLength hU
    (fun i _ j hj => le_trans (cellLength_le_four_prime_gap U i j) (hgap j hj))

/-! ## §10 — checkpoint 27: the full B4 energy reduced to the marked-state term alone
(mission §20ter). Mirrors §7–§9 exactly: uniform cubic drift bound, drift-sum bound with an
explicit maximal cell length `L`, per-cell reduction of the whole centered square to twice the
weighted marked-state square plus twice the drift energy, summed reduction, and finally the
whole `thetaScaleFourMellinEnergy` bounded by `2·Σ w·state²` plus an explicit remainder
`(27/64)·L²·exp(-U)`. This is NOT a bound on B4 — `Σ w·state²` itself is not bounded here, so
the exponent stays at rate `1` and B4 remains open; only the reduction to the single term
`Σ w·state²` is established. -/

/-- **`DRIFT_CUBIC_UNIFORM`** (checkpoint 27, T1). Same uniform-endpoint rewriting as
`geometricCellVariance_div_le_cubic_uniform`, applied to the drift term instead of the
geometric term: `cellStateDrift(a,b)²/w ≤ (9/64)(b-a)³/exp(2U)`, using only `a ≥ exp U`
(`scaleSubBreak_ge_exp`) and the already-proved cell-independent cubic bound
`cellStateDrift_sq_div_le_cubic`. Degenerate cells (`a = b`) give `0 ≤ 0`. -/
theorem cellStateDrift_sq_div_le_cubic_uniform (U : ℝ) (i j : ℕ) :
    cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      ≤ (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
          / Real.exp (2 * U) := by
  have hexp : (0:ℝ) < Real.exp U := Real.exp_pos U
  have ha : (0:ℝ) < scaleSubBreak U i j := lt_of_lt_of_le hexp (scaleSubBreak_ge_exp U i j)
  have hstep := scaleSubBreak_step_nonneg U i j
  rcases lt_or_eq_of_le hstep with hlt | heq
  · refine le_trans (cellStateDrift_sq_div_le_cubic ha hlt) ?_
    have hnum : (0:ℝ) ≤ (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 := by
      have : (0:ℝ) ≤ scaleSubBreak U i (j + 1) - scaleSubBreak U i j := by linarith
      positivity
    have hsq : Real.exp (2 * U) ≤ (scaleSubBreak U i j) ^ 2 := by
      have h1 := scaleSubBreak_ge_exp U i j
      have he : Real.exp (2 * U) = Real.exp U * Real.exp U := by rw [← Real.exp_add]; ring_nf
      rw [he]; nlinarith [hexp.le, h1]
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hsq
  · rw [← heq]
    simp [cellStateDrift]

/-- **`DRIFT_SUM_LE_MAXCELLLENGTH`** (checkpoint 27, T2). Exact mirror of
`geometricContribution_sum_le_of_maxCellLength`, replacing the geometric cubic bound by the
drift cubic bound `cellStateDrift_sq_div_le_cubic_uniform`. `hmax` is restricted to the exact
double range `Finset.range (canonicalTHorizon (U + log 2)) ×ˢ Finset.range (canonicalTHorizon U)`
— a universal, unrestricted hypothesis would be unsatisfiable and make the theorem vacuous. -/
theorem driftContribution_sum_le_of_maxCellLength
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ (9 / 64) * L ^ 2 * Real.exp (-U) := by
  have hcell : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          ≤ (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
              / Real.exp (2 * U) := by
    intro i hi j hj
    have hcubU := cellStateDrift_sq_div_le_cubic_uniform U i j
    have hell0 : (0:ℝ) ≤ scaleSubBreak U i (j + 1) - scaleSubBreak U i j :=
      sub_nonneg.mpr (scaleSubBreak_step_nonneg U i j)
    have hellL : scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L := hmax i hi j hj
    have hcube_le :
        (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
          ≤ L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
      have h1 : (0:ℝ) ≤ L - (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by linarith
      have h2 : (0:ℝ) ≤ L + (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by linarith
      nlinarith [mul_nonneg (mul_nonneg hell0 h1) h2]
    have hexp2pos : (0:ℝ) < Real.exp (2 * U) := Real.exp_pos _
    have hstep3 :
        (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3 / Real.exp (2 * U)
          ≤ (9 / 64) * (L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j))
              / Real.exp (2 * U) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube_le (by norm_num)) hexp2pos.le
    calc cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
        ≤ (9 / 64) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) ^ 3
            / Real.exp (2 * U) := hcubU
      _ ≤ (9 / 64) * (L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j))
            / Real.exp (2 * U) := hstep3
      _ = (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
            / Real.exp (2 * U) := by ring
  calc
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (9 / 64) * L ^ 2 * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
              / Real.exp (2 * U) :=
      Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => hcell i hi j hj))
    _ = (9 / 64) * L ^ 2 / Real.exp (2 * U) *
        ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = (9 / 64) * L ^ 2 / Real.exp (2 * U) * Real.exp U := by
      rw [scaleSubBreak_length_total_telescopes hU]
    _ = (9 / 64) * L ^ 2 * Real.exp (-U) := by
      have hUne : Real.exp U ≠ 0 := (Real.exp_pos U).ne'
      have hsplit : Real.exp (2 * U) = Real.exp U * Real.exp U := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.exp_neg, hsplit]
      field_simp

/-- **`CENTERED_CELL_REDUCTION`** (checkpoint 27, T3). Per-cell elementary bound: the whole
centered-discrepancy square `d²/w` is at most twice the weighted marked-state square `w·state²`
plus twice the drift energy `D²/w`. Derived from the exact identity
`staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le` (`d²/w = W·x² + 2xD + D²/w`) by
completing the square: `2Wx² + 2(D²/w) - (Wx² + 2xD + D²/w) = (Wx - D)²/W ≥ 0`. Degenerate cells
(`a = b`) give `W = 0`, `D = 0`, both sides `0`. -/
theorem centeredCell_le_two_weighted_plus_two_drift (U : ℝ) (i j : ℕ) :
    staircaseCellDiscrepancy
        (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
      / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      ≤ 2 * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
            * (cellAffineState U i j) ^ 2
        + 2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  have hstep := scaleSubBreak_step_nonneg U i j
  have hid := staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le hstep
  rw [hid]
  set W := 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) with hW
  set x := cellAffineState U i j with hx
  set D := cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) with hD
  rcases lt_or_eq_of_le hstep with hlt | heq
  · have hWpos : (0:ℝ) < W := by
      have ha : (0:ℝ) < scaleSubBreak U i j :=
        lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_ge_exp U i j)
      exact cellWeight_pos_of_active ha hlt
    have hkey : (0:ℝ) ≤ (W * x - D) ^ 2 := sq_nonneg _
    have hnn : (0:ℝ) ≤ (W * x - D) ^ 2 / W := div_nonneg hkey hWpos.le
    have hsplit : 2 * W * x ^ 2 + 2 * (D ^ 2 / W) - (W * x ^ 2 + 2 * x * D + D ^ 2 / W)
        = (W * x - D) ^ 2 / W := by
      field_simp
      ring
    linarith
  · have hW0 : W = 0 := by rw [hW, ← heq]; ring
    have hD0 : D = 0 := by rw [hD, ← heq]; simp [cellStateDrift]
    rw [hW0, hD0]; simp

/-- **`CENTERED_SUM_REDUCTION`** (checkpoint 27, T4). Sums `centeredCell_le_two_weighted_plus_two_drift`
over the exact double staircase index range via `Finset.sum_le_sum`, splits the resulting sum via
`Finset.sum_add_distrib`/`Finset.mul_sum`, then closes the drift remainder with
`driftContribution_sum_le_of_maxCellLength`. -/
theorem centeredContribution_sum_le_two_weighted_plus_drift
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
          (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2)
        + 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) := by
  have hdrift := driftContribution_sum_le_of_maxCellLength hU hmax
  calc
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
          (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (2 * (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                * (cellAffineState U i j) ^ 2
            + 2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) :=
      Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj =>
          centeredCell_le_two_weighted_plus_two_drift U i j))
    _ = (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            2 * ((1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2))
        + (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            ∑ j ∈ Finset.range (canonicalTHorizon U),
              2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2)
        + 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
                ∑ j ∈ Finset.range (canonicalTHorizon U),
                  cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                    / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
      simp only [Finset.mul_sum]
    _ ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2)
        + 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) := by
      have h2 : (0:ℝ) ≤ (2:ℝ) := by norm_num
      linarith [mul_le_mul_of_nonneg_left hdrift h2]

/-- **`TOTAL_B4_REDUCTION`** (checkpoint 27, T5, mission's phare target). The ENTIRE
`thetaScaleFourMellinEnergy` is bounded by twice the single marked-state term
`Σ w · cellAffineState²` plus an explicit remainder `(27/64)·L²·exp(-U)`. Route:
`thetaScaleFourMellinEnergy_eq_global_mean_variance_sum` splits the energy into centered +
geometric; `centeredContribution_sum_le_two_weighted_plus_drift` bounds the centered part;
`geometricContribution_sum_le_of_maxCellLength` bounds the geometric part;
`2·(9/64) + (9/64) = 27/64`. **This is a reduction, not a closure of B4**: no bound exists here
on `Σ w · cellAffineState²` itself, so the exponent stays at rate `1` and B4 remains open. -/
theorem thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    thetaScaleFourMellinEnergy U
      ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2)
        + (27 / 64) * L ^ 2 * Real.exp (-U) := by
  have hcentered := centeredContribution_sum_le_two_weighted_plus_drift hU hmax
  have hgeom := geometricContribution_sum_le_of_maxCellLength hU hmax
  rw [thetaScaleFourMellinEnergy_eq_global_mean_variance_sum hU]
  have hbound :
      (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      +
      (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
                  * (cellAffineState U i j) ^ 2)
        + (27 / 64) * L ^ 2 * Real.exp (-U) := by
    have heq : (27:ℝ) / 64 * L ^ 2 * Real.exp (-U)
        = 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) + (9 / 64) * L ^ 2 * Real.exp (-U) := by
      ring
    rw [heq]
    linarith [hcentered, hgeom]
  linarith [hbound]

/-! ## §8 — checkpoint 28 : converse and equivalence with `thetaScaleFourMellinEnergy`

Mission checkpoint 28 asks for the CONVERSE of `centeredCell_le_two_weighted_plus_two_drift` /
`centeredContribution_sum_le_two_weighted_plus_drift`: the weighted marked-state term
`w · cellAffineState²` is itself controlled by the centered-discrepancy energy `d²/w` plus the
drift. Combined with checkpoint 27's `thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder`,
this shows the marked-state term and the full B4 Mellin energy are EQUIVALENT up to a constant
factor and an explicit drift remainder — **not** that either is bounded: `L` stays an explicit
free parameter, no prime-distribution estimate is used, and the exponent stays at rate `1`. -/

/-- **`WEIGHTED_CELL_CONVERSE`** (checkpoint 28, T1). Per-cell elementary bound, the exact mirror
of `centeredCell_le_two_weighted_plus_two_drift`: the weighted marked-state square `W·x²` is at
most twice the centered-discrepancy square `d²/w` plus twice the drift energy `D²/w`. Derived from
the same exact identity `staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le`
(`d²/w = W·x² + 2xD + D²/w`) by completing the square on the other side:
`2(Wx² + 2xD + D²/w) + 2(D²/w) - Wx² = (Wx + 2D)²/W ≥ 0`. Degenerate cells (`a = b`) give
`W = 0`, `D = 0`, both sides `0`. -/
theorem weightedMarkedState_cell_le_two_centered_plus_two_drift (U : ℝ) (i j : ℕ) :
    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      ≤ 2 * (staircaseCellDiscrepancy
              (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
              (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  have hstep := scaleSubBreak_step_nonneg U i j
  have hid := staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le hstep
  rw [hid]
  set W := 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) with hW
  set x := cellAffineState U i j with hx
  set D := cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) with hD
  rcases lt_or_eq_of_le hstep with hlt | heq
  · have hWpos : (0:ℝ) < W := by
      have ha : (0:ℝ) < scaleSubBreak U i j :=
        lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_ge_exp U i j)
      exact cellWeight_pos_of_active ha hlt
    have hkey : (0:ℝ) ≤ (W * x + 2 * D) ^ 2 := sq_nonneg _
    have hnn : (0:ℝ) ≤ (W * x + 2 * D) ^ 2 / W := div_nonneg hkey hWpos.le
    have hsplit :
        2 * (W * x ^ 2 + 2 * x * D + D ^ 2 / W) + 2 * (D ^ 2 / W) - W * x ^ 2
          = (W * x + 2 * D) ^ 2 / W := by
      field_simp
      ring
    linarith
  · have hW0 : W = 0 := by rw [hW, ← heq]; ring
    have hD0 : D = 0 := by rw [hD, ← heq]; simp [cellStateDrift]
    rw [hW0, hD0]; simp

/-- **`WEIGHTED_SUM_CONVERSE`** (checkpoint 28, T2). Sums
`weightedMarkedState_cell_le_two_centered_plus_two_drift` over the exact double staircase index
range via `Finset.sum_le_sum`, splits the resulting sum via
`Finset.sum_add_distrib`/`Finset.mul_sum`, then closes the drift remainder with
`driftContribution_sum_le_of_maxCellLength`, exactly mirroring
`centeredContribution_sum_le_two_weighted_plus_drift`. -/
theorem weightedMarkedStateEnergy_sum_le_two_centered_plus_drift
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          * (cellAffineState U i j) ^ 2)
      ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                staircaseCellDiscrepancy
                  (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                  (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) := by
  have hdrift := driftContribution_sum_le_of_maxCellLength hU hmax
  calc
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          * (cellAffineState U i j) ^ 2)
        ≤
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (2 * (staircaseCellDiscrepancy
                  (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                  (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
            + 2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) :=
      Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj =>
          weightedMarkedState_cell_le_two_centered_plus_two_drift U i j))
    _ = (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            2 * (staircaseCellDiscrepancy
                  (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                  (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            ∑ j ∈ Finset.range (canonicalTHorizon U),
              2 * (cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
    _ = 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                staircaseCellDiscrepancy
                  (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                  (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
                ∑ j ∈ Finset.range (canonicalTHorizon U),
                  cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
                    / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
      simp only [Finset.mul_sum]
    _ ≤ 2 * (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              ∑ j ∈ Finset.range (canonicalTHorizon U),
                staircaseCellDiscrepancy
                  (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                  (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
                  / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) := by
      have h2 : (0:ℝ) ≤ (2:ℝ) := by norm_num
      linarith [mul_le_mul_of_nonneg_left hdrift h2]

/-- **`WEIGHTED_MARKED_STATE_B4_EQUIVALENCE`** (checkpoint 28, T3, mission's phare target). The
single marked-state term `Σ w · cellAffineState²` is bounded by twice the full
`thetaScaleFourMellinEnergy` plus an explicit remainder `(9/32)·L²·exp(-U)`. Route:
`thetaScaleFourMellinEnergy_eq_global_mean_variance_sum` splits B4 into CENTERED + GEOMETRIC;
`geometricCellVariance_nonneg` (together with the nonnegativity of the cell weight) shows the
geometric contribution is termwise `≥ 0`, hence CENTERED ≤ B4;
`weightedMarkedStateEnergy_sum_le_two_centered_plus_drift` bounds the marked-state sum by
`2·CENTERED + 2·((9/64)L²exp(-U))`; substituting `CENTERED ≤ B4` gives
`2·B4 + (9/32)·L²·exp(-U)` (`2·(9/64) = 9/32`). **This is a converse/equivalence, not a bound on
either object**: combined with checkpoint 27's
`thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder`, the marked-state term and B4 are
shown equivalent up to constants and the explicit drift remainder, but neither is shown bounded;
the exponent stays at rate `1` and B4 remains open. -/
theorem weightedMarkedStateEnergy_le_two_B4_plus_remainder
    {U L : ℝ} (hU : Real.log 12 ≤ U)
    (hmax : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        scaleSubBreak U i (j + 1) - scaleSubBreak U i j ≤ L) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          * (cellAffineState U i j) ^ 2)
      ≤ 2 * thetaScaleFourMellinEnergy U + (9 / 32) * L ^ 2 * Real.exp (-U) := by
  have hsum := weightedMarkedStateEnergy_sum_le_two_centered_plus_drift hU hmax
  have hgeom_nonneg :
      (0:ℝ) ≤ ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    have ha : 0 < scaleSubBreak U i j :=
      lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_ge_exp U i j)
    have hab : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := scaleSubBreak_step_nonneg U i j
    have hGnn : (0:ℝ) ≤ geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) :=
      geometricCellVariance_nonneg ha hab
    have hwnn : (0:ℝ) ≤ 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) := by
      have h1 : 1 / scaleSubBreak U i (j + 1) ≤ 1 / scaleSubBreak U i j :=
        one_div_le_one_div_of_le ha hab
      linarith
    exact div_nonneg hGnn hwnn
  have hcentered_le_B4 :
      (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤ thetaScaleFourMellinEnergy U := by
    rw [thetaScaleFourMellinEnergy_eq_global_mean_variance_sum hU]
    linarith [hgeom_nonneg]
  have heq : (9:ℝ) / 32 * L ^ 2 * Real.exp (-U)
      = 2 * ((9 / 64) * L ^ 2 * Real.exp (-U)) := by ring
  rw [heq]
  linarith [hsum, hcentered_le_B4]
end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.cellLength_le_four_prime_gap
#print axioms RhGap.geometricContribution_sum_le_of_maxCellLength
#print axioms RhGap.geometricContribution_sum_le_of_maxPrimeGap
#print axioms RhGap.driftContribution_sum_le_of_maxCellLength
#print axioms RhGap.centeredContribution_sum_le_two_weighted_plus_drift
#print axioms RhGap.thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder
#print axioms RhGap.weightedMarkedStateEnergy_sum_le_two_centered_plus_drift
#print axioms RhGap.weightedMarkedStateEnergy_le_two_B4_plus_remainder
