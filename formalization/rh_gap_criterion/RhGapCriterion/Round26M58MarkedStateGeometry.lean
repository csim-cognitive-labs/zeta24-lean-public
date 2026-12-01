/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26Round27RHClosure
import RhGapCriterion.Round26B4ProjectedAnnularAccumulation

/-!
# Tour 10E — géométrie de l'état marqué

## Objet sémantique réalisé

L'objet sémantique est l'**état d'une voix à une rupture d'échelle** : la valeur du défaut
scale-four lue exactement au bord gauche d'une cellule. `cellAffineState U i j` est
littéralement `thetaScaleFourDefectReal (scaleSubBreak U i j)` — **ce n'est PAS un second
objet défaut**, c'est le défaut canonique évalué en un point de rupture.

## Contenu

* carré complété déhomogénéisé, valable aussi sur cellule dégénérée
  (`scaleCellQuadraticForm_completed_square_le`) ;
* **décomposition moyenne/variance globale exacte** de `thetaScaleFourMellinEnergy`
  (`thetaScaleFourMellinEnergy_eq_global_mean_variance_sum`, hypothèse `Real.log 12 ≤ U`) ;
* **la contribution géométrique est CLOSE, exactement et inconditionnellement**, au taux `1` :
  `geometricContribution_sum_le_exp` donne `≤ (9/16)·exp U`. Elle ne dépend d'AUCUNE entrée
  arithmétique. Tout le verrou B4 restant porte donc sur la contribution centrée `Σ d²/w` ;
* formule affine ponctuelle sur la cellule, état marqué, ses incréments exacts en coordonnées
  Chebyshev / log-premier / `R` / innovation, et la loi de Chasles de ligne ;
* la dérive `cellStateDrift` est **purement géométrique** : elle ne dépend que des bords de
  cellule, jamais de la constante arithmétique.

## LIMITATION

`geometricContribution_sum_le_exp` est de **taux 1** — exactement l'ordre de la borne triviale
déjà connue. Aucun gain d'exposant n'est obtenu ni revendiqué.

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

/-! ## §1F — the exact discrete CELL kernel difference (mission §9)

`K(U,T,n)` here is realised concretely by the discrete index `k ↦ thetaScaleFourCellConstant m
k`: this is the finite arithmetic kernel that the double sum is built from.  Its exact forward
difference is a *single* `log p`, with sign, and with no approximation: this is the genuine
prime/index content the previous prototype lost by collapsing to `canonicalThetaZeroMode`
before ever computing this difference. -/

/-- **Exact CELL kernel difference.**  `C_{m,k+1} - C_{m,k} = log p_{k+1}`, entirely inside the
valid CELL range (`1 ≤ k`, `k + 1 ≤ m`). Only the entering prime `p (k+1)` survives; every
other index is persistent and cancels. -/
theorem thetaScaleFourCellConstant_succ_sub
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k + 1 ≤ m) :
    thetaScaleFourCellConstant m (k + 1) - thetaScaleFourCellConstant m k
      = Real.log (p (k + 1)) := by
  rw [thetaScaleFourCellConstant_eq_neg_sum_log_primes (by omega : 1 ≤ k + 1) hkm,
      thetaScaleFourCellConstant_eq_neg_sum_log_primes hk (by omega : k ≤ m)]
  have hsplit : ∑ n ∈ Finset.Ico (k + 1) (m + 1), Real.log (p n)
      = Real.log (p (k + 1)) + ∑ n ∈ Finset.Ico (k + 2) (m + 1), Real.log (p n) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : k + 1 < m + 1) _
  linarith [hsplit]

/-- **Endpoint absorption on the trailing (degenerate) tail** (mission §10 E).  Beyond the
diagonal `j = i`, `scaleSubBreak` is exactly constant: the outer/inner clamp has already
saturated, so the log-window increment vanishes identically, with *no* estimate. -/
theorem scaleSubBreak_succ_eq_of_ge {U : ℝ} {i j : ℕ} (hij : i + 1 ≤ j) :
    scaleSubBreak U i (j + 1) = scaleSubBreak U i j := by
  by_contra hne
  have hle := scaleSubBreak_step_nonneg U i j
  have hlt : scaleSubBreak U i j < scaleSubBreak U i (j + 1) :=
    lt_of_le_of_ne hle (fun h => hne h.symm)
  have := scaleSubBreak_nontrivial_inner_index_le_outer_index hlt
  omega

/-- The individual-index prime-clamp endpoint, `d(m)` in the mission's notation. -/
noncomputable def primeClampEndpoint (U : ℝ) (m : ℕ) : ℝ :=
  4 * (p (min (canonicalTHorizon U) m + 1) : ℝ)

/-- The individual-index right endpoint (`R_U(m)` in the mission's notation): the
prime-clamp endpoint further clamped by the constant horizon `2*exp U`. -/
noncomputable def dynamicFibreRight (U : ℝ) (m : ℕ) : ℝ :=
  min (primeClampEndpoint U m) (2 * Real.exp U)

/-- The individual-index left endpoint (`L_U(m)`): exactly `windowBreak U m`. -/
noncomputable def dynamicFibreLeft (U : ℝ) (m : ℕ) : ℝ := windowBreak U m

/-! ## G9.3–G9.4 — exact endpoint-pair cell and staircase block weight

Master-doc §4: since `activeLowerIndex`/`activeUpperIndex` are each monotone step functions of
`t` (G9), the pair `(activeLowerIndex U t, activeUpperIndex U t)` is constant on an explicit
cell for each `t`, and that cell's exact boundary is the intersection of the two breakpoint
intervals already characterized. `blockWeight` is the Mellin mass `∫ dt/t²` of that cell —
not heuristic, the literal `1/a - 1/b` antiderivative value. -/

/-- Left endpoint of the `(i, j)` cell: the later of the two individual left breakpoints. -/
noncomputable def blockCellLeft (U : ℝ) (i j : ℕ) : ℝ :=
  max (dynamicFibreLeft U i) (dynamicFibreRight U j)

/-- Right endpoint of the `(i, j)` cell: the earlier of the two individual right breakpoints. -/
noncomputable def blockCellRight (U : ℝ) (i j : ℕ) : ℝ :=
  min (dynamicFibreLeft U (i + 1)) (dynamicFibreRight U (j + 1))

/-- The exact Mellin mass of the `(i, j)` cell; `0` exactly when the cell is empty/inverted. -/
noncomputable def blockWeight (U : ℝ) (i j : ℕ) : ℝ :=
  if blockCellLeft U i j < blockCellRight U i j
    then 1 / blockCellLeft U i j - 1 / blockCellRight U i j
    else 0

/-! ## Mission item B — the three `scaleSubBreak` cell moments telescope exactly by row

Master-doc §5.1/§10.B. `scaleSubBreak U i ·` is itself a monotone chain from
`windowBreak U i` (at `j = 0`) to `windowBreak U (i+1)` (at `j = canonicalTHorizon U`), already
compiled (`scaleSubBreak_left_eq`, `scaleSubBreak_right_eq`). Summing any of the three cell
moments (length, log-mass, inverse-mass) over a full row `j` therefore telescopes exactly to
the row's own outer window difference — no new estimate, a direct telescoping sum. -/

/-- Generic real telescoping sum, reused for all three moments below. -/
theorem telescope_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (f (j + 1) - f j) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Row telescoping, cell length.** -/
theorem scaleSubBreak_length_row_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
      = windowBreak U (i + 1) - windowBreak U i := by
  have h := telescope_range (fun j => scaleSubBreak U i j) (canonicalTHorizon U)
  rw [scaleSubBreak_left_eq hU i, scaleSubBreak_right_eq U i] at h
  exact h

/-- **Total (row-and-column) telescoping of the cell length**, summing
`scaleSubBreak_length_row_telescopes` over all `i` and using `windowBreak_zero_eq`/
`windowBreak_horizon_eq`. -/
theorem scaleSubBreak_length_total_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) :
    ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
      = Real.exp U := by
  have hstep : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
          (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        = windowBreak U (i + 1) - windowBreak U i :=
    fun i _ => scaleSubBreak_length_row_telescopes hU i
  rw [Finset.sum_congr rfl hstep]
  have h := telescope_range (fun i => windowBreak U i) (canonicalTHorizon (U + Real.log 2))
  rw [windowBreak_zero_eq (by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 12)] : Real.log 3 ≤ U),
    windowBreak_horizon_eq] at h
  linarith

/-! ## Mission item C — reconciling `scaleSubBreak` (B4's row/subcell partition) with
`blockCellLeft`/`blockCellRight` (the global fibre-pair cell), boundary cases included

**Indexical warning taken seriously, not glossed over**: `scaleSubBreak U i j` clamps its inner
prime breakpoint `4·p(j+1)` by the ROW's own outer bound `windowBreak U (i+1)`, whereas
`dynamicFibreRight U j` clamps the same breakpoint by the GLOBAL window ceiling `2·exp U`.
Since `windowBreak U (i+1) ≤ 2·exp U` always (`windowBreak_le_two`), but is generally NOT equal
(only at the saturated/last row), these two constructions do **not** coincide unconditionally
— not even on the generic, non-boundary range `j < canonicalTHorizon U`. An explicit overlap
hypothesis is genuinely required, precisely as its name states; this is not weakened to the
"unclamped-only" regime the primeCounting bridge needed. -/

/-- **Left endpoint reconciliation.** `scaleSubBreak U i j = blockCellLeft U i j` exactly when
either the sub-cell breakpoint stays within the row (`4·p(j+1) ≤ windowBreak U (i+1)`) or the
row is already saturated at the global ceiling (`windowBreak U (i+1) = 2·exp U`, e.g. the last
row). Both disjuncts make the row-clamp and the global-clamp agree; outside them the two
constructions genuinely differ (degenerate cells are handled separately, see
`scaleSubBreak_length_zero_iff_not_overlap` below). -/
theorem scaleSubBreak_eq_blockCellLeft_of_overlap (U : ℝ) (i j : ℕ) (hj : j < canonicalTHorizon U)
    (hoverlap : 4 * (p (j + 1) : ℝ) ≤ windowBreak U (i + 1)
      ∨ windowBreak U (i + 1) = 2 * Real.exp U) :
    scaleSubBreak U i j = blockCellLeft U i j := by
  unfold blockCellLeft dynamicFibreLeft dynamicFibreRight primeClampEndpoint scaleSubBreak
  rw [min_eq_right hj.le]
  rcases hoverlap with h | h
  · have h2 : 4 * (p (j + 1) : ℝ) ≤ 2 * Real.exp U := le_trans h (windowBreak_le_two U (i + 1))
    rw [min_eq_left h, min_eq_left h2]
  · rw [h]

/-- **Right endpoint reconciliation.** `scaleSubBreak U i (j+1) = blockCellRight U i j`
unconditionally reduces the global `2·exp U` clamp (it is always dominated by
`windowBreak U (i+1) ≤ 2·exp U`); the genuine overlap condition needed is that the sub-cell's
prime breakpoint does not fall to the left of the row's own start,
`windowBreak U i ≤ 4·p(j+2)` — otherwise the sub-cell is degenerate (collapsed to
`windowBreak U i`) on the `scaleSubBreak` side while `blockCellRight` still reports the
(now-irrelevant) prime breakpoint. -/
theorem scaleSubBreak_succ_eq_blockCellRight_of_overlap (U : ℝ) (i j : ℕ)
    (hj : j < canonicalTHorizon U) (hoverlap : windowBreak U i ≤ 4 * (p (j + 2) : ℝ)) :
    scaleSubBreak U i (j + 1) = blockCellRight U i j := by
  unfold blockCellRight dynamicFibreLeft dynamicFibreRight primeClampEndpoint scaleSubBreak
  have hminhorizon : min (canonicalTHorizon U) (j + 1) = j + 1 := min_eq_right hj
  rw [hminhorizon]
  have hw2' : windowBreak U (i + 1) ≤ 2 * Real.exp U := windowBreak_le_two U (i + 1)
  have hRHS : min (windowBreak U (i + 1)) (min (4 * (p (j + 1 + 1) : ℝ)) (2 * Real.exp U))
      = min (4 * (p (j + 1 + 1) : ℝ)) (windowBreak U (i + 1)) := by
    by_cases h : 4 * (p (j + 1 + 1) : ℝ) ≤ 2 * Real.exp U
    · rw [min_eq_left h, min_comm]
    · push_neg at h
      rw [min_eq_right h.le, min_eq_left hw2']
      exact (min_eq_right (le_trans hw2' h.le)).symm
  rw [hRHS, max_eq_right (le_min hoverlap (windowBreak_step_nonneg U i))]

/-- **Degenerate-cell matching, right-overlap failure.** When
`windowBreak U i > 4 * p (j+2)` (the negation of `scaleSubBreak_succ_eq_blockCellRight_of_overlap`'s
hypothesis), the `scaleSubBreak` cell collapses to a single point (`windowBreak U i` on both
ends) AND `blockWeight` independently vanishes — the two constructions agree on giving zero,
even though their raw endpoint values differ (`scaleSubBreak` collapses to `windowBreak U i`;
`blockCellLeft`/`blockCellRight` need not literally equal it). -/
theorem scaleSubBreak_cell_degenerate_of_not_right_overlap (U : ℝ) (i j : ℕ)
    (hj : j < canonicalTHorizon U) (hnot : 4 * (p (j + 2) : ℝ) < windowBreak U i) :
    scaleSubBreak U i j = windowBreak U i
      ∧ scaleSubBreak U i (j + 1) = windowBreak U i
      ∧ blockWeight U i j = 0 := by
  have hp12 : (p (j + 1) : ℝ) < (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono (by omega : j + 1 < j + 2)
  have h1 : 4 * (p (j + 1) : ℝ) < windowBreak U i := by linarith
  have hle : windowBreak U i ≤ windowBreak U (i + 1) := windowBreak_step_nonneg U i
  have heqj : scaleSubBreak U i j = windowBreak U i := by
    unfold scaleSubBreak
    rw [min_eq_left (le_trans h1.le hle)]
    exact max_eq_left h1.le
  have heqj1 : scaleSubBreak U i (j + 1) = windowBreak U i := by
    unfold scaleSubBreak
    rw [min_eq_left (le_trans hnot.le hle)]
    exact max_eq_left hnot.le
  refine ⟨heqj, heqj1, ?_⟩
  unfold blockWeight
  apply if_neg
  intro hcon
  have hL : windowBreak U i ≤ blockCellLeft U i j := by
    unfold blockCellLeft dynamicFibreLeft; exact le_max_left _ _
  have hminhorizon : min (canonicalTHorizon U) (j + 1) = j + 1 := min_eq_right hj
  have hR : blockCellRight U i j ≤ 4 * (p (j + 2) : ℝ) := by
    unfold blockCellRight dynamicFibreRight primeClampEndpoint
    rw [hminhorizon]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  linarith

/-- **Degenerate-cell matching, left-overlap failure.** When neither disjunct of
`scaleSubBreak_eq_blockCellLeft_of_overlap`'s hypothesis holds (`4·p(j+1) > windowBreak U(i+1)`
and `windowBreak U (i+1) < 2·exp U`), the `scaleSubBreak` cell again collapses to a single
point (`windowBreak U (i+1)` on both ends) AND `blockWeight` vanishes. -/
theorem scaleSubBreak_cell_degenerate_of_not_left_overlap (U : ℝ) (i j : ℕ)
    (hj : j < canonicalTHorizon U)
    (hnot1 : windowBreak U (i + 1) < 4 * (p (j + 1) : ℝ))
    (hnot2 : windowBreak U (i + 1) < 2 * Real.exp U) :
    scaleSubBreak U i j = windowBreak U (i + 1)
      ∧ scaleSubBreak U i (j + 1) = windowBreak U (i + 1)
      ∧ blockWeight U i j = 0 := by
  have hp12 : (p (j + 1) : ℝ) < (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono (by omega : j + 1 < j + 2)
  have hle : windowBreak U i ≤ windowBreak U (i + 1) := windowBreak_step_nonneg U i
  have heqj : scaleSubBreak U i j = windowBreak U (i + 1) := by
    unfold scaleSubBreak
    rw [min_eq_right hnot1.le]
    exact max_eq_right hle
  have heqj1 : scaleSubBreak U i (j + 1) = windowBreak U (i + 1) := by
    unfold scaleSubBreak
    rw [min_eq_right (by linarith : windowBreak U (i + 1) ≤ 4 * (p (j + 1 + 1) : ℝ))]
    exact max_eq_right hle
  refine ⟨heqj, heqj1, ?_⟩
  unfold blockWeight
  apply if_neg
  intro hcon
  have hminhorizon : min (canonicalTHorizon U) j = j := min_eq_right hj.le
  have hL : windowBreak U (i + 1) < blockCellLeft U i j := by
    unfold blockCellLeft dynamicFibreLeft dynamicFibreRight primeClampEndpoint
    rw [hminhorizon]
    have : windowBreak U (i + 1) < 4 * (p (j + 1) : ℝ) := hnot1
    have hlt2 : windowBreak U (i + 1) < min (4 * (p (j + 1) : ℝ)) (2 * Real.exp U) :=
      lt_min hnot1 hnot2
    exact lt_of_lt_of_le hlt2 (le_max_right _ _)
  have hR : blockCellRight U i j ≤ windowBreak U (i + 1) := min_le_left _ _
  linarith

/-- Helper for `cellInverseMass_eq_blockWeight`: the case where both overlap hypotheses hold. -/
theorem cellInverseMass_eq_blockWeight_of_overlaps (U : ℝ) (i j : ℕ) (hj : j < canonicalTHorizon U)
    (hoverlapL : 4 * (p (j + 1) : ℝ) ≤ windowBreak U (i + 1) ∨ windowBreak U (i + 1) = 2 * Real.exp U)
    (hoverlapR : windowBreak U i ≤ 4 * (p (j + 2) : ℝ)) :
    1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) = blockWeight U i j := by
  rw [scaleSubBreak_eq_blockCellLeft_of_overlap U i j hj hoverlapL,
    scaleSubBreak_succ_eq_blockCellRight_of_overlap U i j hj hoverlapR]
  unfold blockWeight
  by_cases hlt : blockCellLeft U i j < blockCellRight U i j
  · rw [if_pos hlt]
  · rw [if_neg hlt]
    have hle : blockCellLeft U i j ≤ blockCellRight U i j := by
      rw [← scaleSubBreak_eq_blockCellLeft_of_overlap U i j hj hoverlapL,
        ← scaleSubBreak_succ_eq_blockCellRight_of_overlap U i j hj hoverlapR]
      exact scaleSubBreak_step_nonneg U i j
    rw [le_antisymm hle (not_lt.mp hlt)]; ring

/-- **Item C headline result, fully closed: `cellInverseMass = blockWeight` unconditionally**,
boundary/degenerate cases included, not merely on the generic overlap regime. Case split on
whether each overlap hypothesis holds; the two degenerate branches use
`scaleSubBreak_cell_degenerate_of_not_right_overlap`/`_not_left_overlap` (both sides vanish
together), and the two overlap-holding branches use `cellInverseMass_eq_blockWeight_of_overlaps`
above. -/
theorem cellInverseMass_eq_blockWeight (U : ℝ) (i j : ℕ) (hj : j < canonicalTHorizon U) :
    1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) = blockWeight U i j := by
  by_cases hright : windowBreak U i ≤ 4 * (p (j + 2) : ℝ)
  · by_cases hleft1 : 4 * (p (j + 1) : ℝ) ≤ windowBreak U (i + 1)
    · exact cellInverseMass_eq_blockWeight_of_overlaps U i j hj (Or.inl hleft1) hright
    · push_neg at hleft1
      by_cases hleft2 : windowBreak U (i + 1) = 2 * Real.exp U
      · exact cellInverseMass_eq_blockWeight_of_overlaps U i j hj (Or.inr hleft2) hright
      · have hlt2 : windowBreak U (i + 1) < 2 * Real.exp U :=
          lt_of_le_of_ne (windowBreak_le_two U (i + 1)) hleft2
        obtain ⟨h1, h2, h3⟩ :=
          scaleSubBreak_cell_degenerate_of_not_left_overlap U i j hj hleft1 hlt2
        rw [h1, h2, h3]; ring
  · push_neg at hright
    obtain ⟨h1, h2, h3⟩ := scaleSubBreak_cell_degenerate_of_not_right_overlap U i j hj hright
    rw [h1, h2, h3]; ring

/-! ## Minimal completed-square bricks (audit prerequisite)

Master-doc §5.3, homogeneous (division-free) form. `staircaseCellDiscrepancy` is the quantity
whose square, plus `geometricCellVariance`, gives `w * scaleCellQuadraticForm` exactly — a pure
algebraic identity (`ring`), true for every `a b C`, no positivity or ordering hypothesis
needed at all. This is deliberately the *only* new formalization before the quantitative
viability audit below. -/

/-- The centered discrepancy of a cell, in homogeneous (`w`-scaled, division-free) form. -/
noncomputable def staircaseCellDiscrepancy (a b C : ℝ) : ℝ :=
  (1 / a - 1 / b) * C + (3 / 4) * (Real.log b - Real.log a)

/-- The geometric (Cauchy–Schwarz-type) variance of a cell, in homogeneous form. -/
noncomputable def geometricCellVariance (a b : ℝ) : ℝ :=
  (9 / 16) * ((1 / a - 1 / b) * (b - a) - (Real.log b - Real.log a) ^ 2)

/-- **Homogeneous completed square, unconditional.** Pure algebra: expand both sides and the
`(3/4)λ` cross-term cancels exactly against the negated `λ²` term in `geometricCellVariance`,
leaving `w²C² + (3/2)wCλ + (9/16)wℓ`, matching `w * scaleCellQuadraticForm a b C` termwise. No
hypothesis on `a`, `b`, `C` is needed — this holds even at `a = 0` or `a = b` (both sides
degenerate consistently, since `ring` treats `1/a` as the formal field inverse). -/
theorem scaleCellQuadraticForm_completed_square_homogeneous (a b C : ℝ) :
    (1 / a - 1 / b) * scaleCellQuadraticForm a b C
      = (staircaseCellDiscrepancy a b C) ^ 2 + geometricCellVariance a b := by
  unfold scaleCellQuadraticForm staircaseCellDiscrepancy geometricCellVariance
  ring

/-! ## §4 — the real (dehomogenized) B4 decomposition

The homogeneous identity above is not yet the B4 decomposition: B4 itself contains
`scaleCellQuadraticForm`, not `w * scaleCellQuadraticForm`. Dividing through by `w = 1/a - 1/b`
requires `w > 0`, proved first. -/

/-- **§4.1: the cell weight is strictly positive on an active cell** (`0 < a < b`). -/
theorem cellWeight_pos_of_active {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < 1 / a - 1 / b := by
  have hb : 0 < b := lt_trans ha hab
  rw [sub_pos]
  exact one_div_lt_one_div_of_lt ha hab

/-- **§4.2: the real, dehomogenized completed square.** `Q = d²/w + G/w` exactly on an active
cell, division now legitimate since `w > 0` is proved, not assumed. -/
theorem scaleCellQuadraticForm_completed_square {a b C : ℝ} (ha : 0 < a) (hab : a < b) :
    scaleCellQuadraticForm a b C
      = staircaseCellDiscrepancy a b C ^ 2 / (1 / a - 1 / b)
        + geometricCellVariance a b / (1 / a - 1 / b) := by
  have hw : (1 / a - 1 / b) ≠ 0 := ne_of_gt (cellWeight_pos_of_active ha hab)
  rw [← add_div, eq_div_iff hw]
  have h := scaleCellQuadraticForm_completed_square_homogeneous a b C
  linarith

/-! ## §5 — the geometric term: EXACT unconditional nonnegativity (corrects the previous audit)

The earlier (informal) audit incorrectly estimated `geometricCellVariance` via an asymptotic
Taylor expansion valid only for narrow cells, and separately claimed a cubic upper bound would
need an imported prime-gap estimate. Both claims are superseded: the classical
"geometric mean ≤ logarithmic mean" inequality gives `geometricCellVariance a b ≥ 0`
**exactly, unconditionally**, for every `0 < a ≤ b` — no smallness of `(b-a)/a`, no gap bound,
no external input. Proved from scratch via `g(s) := s - 1/s - 2 log s` being monotone on
`[1,∞)` (its derivative `(1 - 1/s)² ≥ 0`), applied at `s := √(b/a)`. -/

/-- Auxiliary function whose monotonicity on `[1,∞)` drives the whole inequality. -/
noncomputable def logSqAuxFn (s : ℝ) : ℝ := s - 1 / s - 2 * Real.log s

theorem logSqAuxFn_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logSqAuxFn (1 + x⁻¹ ^ 2 - 2 * x⁻¹) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => -(1 : ℝ) / t) (x ^ 2)⁻¹ x := by
    have := (hasDerivAt_inv hx).const_mul (-1 : ℝ)
    simpa [neg_div] using this
  have h3 : HasDerivAt (fun t : ℝ => -(2 * Real.log t)) (-(2 * x⁻¹)) x :=
    ((Real.hasDerivAt_log hx).const_mul 2).neg
  have hadd : HasDerivAt (fun t : ℝ => t + -(1 : ℝ) / t + -(2 * Real.log t))
      (1 + (x ^ 2)⁻¹ + -(2 * x⁻¹)) x := (h1.add h2).add h3
  have heq : logSqAuxFn = (fun t : ℝ => t + -(1 : ℝ) / t + -(2 * Real.log t)) := by
    funext t; unfold logSqAuxFn; ring
  have hval : (1 : ℝ) + (x ^ 2)⁻¹ + -(2 * x⁻¹) = 1 + x⁻¹ ^ 2 - 2 * x⁻¹ := by ring
  rw [heq, ← hval]
  exact hadd

theorem logSqAuxFn_deriv_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ 1 + x⁻¹ ^ 2 - 2 * x⁻¹ := by
  have heq : 1 + x⁻¹ ^ 2 - 2 * x⁻¹ = (1 - x⁻¹) ^ 2 := by ring
  rw [heq]; positivity

theorem logSqAuxFn_continuousOn : ContinuousOn logSqAuxFn (Set.Ici (1 : ℝ)) := by
  have hne : ∀ x ∈ Set.Ici (1 : ℝ), x ≠ 0 := fun x hx => by
    have : (1 : ℝ) ≤ x := hx; linarith
  unfold logSqAuxFn
  fun_prop (disch := intro x hx; exact hne x hx)

/-- **Core real-analysis lemma**: `2 log s ≤ s - 1/s` for `s ≥ 1`, proved via monotonicity of
`logSqAuxFn` on `[1,∞)` (no positivity/convexity import, direct derivative computation). -/
theorem two_mul_log_le_of_ge_one {s : ℝ} (hs : 1 ≤ s) : (2 : ℝ) * Real.log s ≤ s - 1 / s := by
  have hgmono : MonotoneOn logSqAuxFn (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) logSqAuxFn_continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : (0 : ℝ) < x := lt_trans one_pos hx
      exact (logSqAuxFn_hasDerivAt hxpos.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : (0 : ℝ) < x := lt_trans one_pos hx
      rw [(logSqAuxFn_hasDerivAt hxpos.ne').deriv]
      exact logSqAuxFn_deriv_nonneg hx
  have h1 := hgmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simp only [logSqAuxFn, Real.log_one, one_div] at h1
  rw [one_div]; linarith [h1]

theorem log_le_sqrt_sub_inv_sqrt {s : ℝ} (hs : 1 ≤ s) :
    Real.log s ≤ Real.sqrt s - 1 / Real.sqrt s := by
  have hspos : (0 : ℝ) ≤ s := le_trans zero_le_one hs
  have hsqrt1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  have h := two_mul_log_le_of_ge_one hsqrt1
  rw [Real.log_sqrt hspos] at h
  linarith

/-- **`geometricCellVariance` is exactly nonnegative, unconditionally** — the classical
geometric-mean-≤-logarithmic-mean inequality `(log b - log a)² ≤ (1/a - 1/b)(b-a)`, proved from
scratch above, not imported and not merely asymptotic. -/
theorem log_ratio_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.log b - Real.log a) ^ 2 ≤ (1 / a - 1 / b) * (b - a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set s := b / a with hsdef
  have hs1 : 1 ≤ s := (le_div_iff₀ ha).mpr (by linarith)
  have hlogs : Real.log s = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
  have hkey := log_le_sqrt_sub_inv_sqrt hs1
  rw [hlogs] at hkey
  have hspos : 0 < s := lt_of_lt_of_le one_pos hs1
  have hnn : 0 ≤ Real.log b - Real.log a := by rw [← hlogs]; exact Real.log_nonneg hs1
  have hsq : (Real.log b - Real.log a) ^ 2 ≤ (Real.sqrt s - 1 / Real.sqrt s) ^ 2 := by
    apply sq_le_sq'
    · linarith [Real.sqrt_nonneg s, hnn]
    · exact hkey
  have hexpand : (Real.sqrt s - 1 / Real.sqrt s) ^ 2 = (s - 1) ^ 2 / s := by
    have hsqrtsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hspos.le
    field_simp
    rw [hsqrtsq]; ring
  rw [hexpand] at hsq
  have hfinal : (s - 1) ^ 2 / s = (1 / a - 1 / b) * (b - a) := by rw [hsdef]; field_simp
  linarith [hfinal ▸ hsq]

/-- **Headline: `geometricCellVariance a b ≥ 0` for every `0 < a ≤ b`.** -/
theorem geometricCellVariance_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ geometricCellVariance a b := by
  unfold geometricCellVariance
  have h := log_ratio_sq_le ha hab
  nlinarith [h]

/-! ## §6 — global mean/variance decomposition (mission §7, item C)

Sums the per-cell dehomogenized completed square (`scaleCellQuadraticForm_completed_square`)
over the exact double staircase index range already used by
`thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum`. Degenerate cells (`a = b`) contribute `0`
to both sides automatically: `staircaseCellDiscrepancy a a C = 0` and
`geometricCellVariance a a = 0`, and Lean's total division sends `x / 0` to `0` — the same
convention `scale_subcell_energy_exact_indexed_or_degenerate` already relies on. No cell,
endpoint, or degenerate contribution is dropped or estimated. -/

/-- **Unconditional (active-or-degenerate) dehomogenized completed square**, extending
`scaleCellQuadraticForm_completed_square` from `a < b` to `a ≤ b`: at `a = b` both sides are `0`
for the same reason `scaleCellQuadraticForm_same` holds. -/
theorem scaleCellQuadraticForm_completed_square_le {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    scaleCellQuadraticForm a b C
      = staircaseCellDiscrepancy a b C ^ 2 / (1 / a - 1 / b)
        + geometricCellVariance a b / (1 / a - 1 / b) := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact scaleCellQuadraticForm_completed_square ha hlt
  · subst heq
    simp [scaleCellQuadraticForm_same]

/-- **Global mean/variance decomposition of the full B4 Mellin energy** (mission §7, item C):
`thetaScaleFourMellinEnergy` recomposed as the sum, over every staircase cell in the double
index range, of the centered-discrepancy energy `d²/w` plus the geometric variance `G/w` —
no cell dropped, no absolute value taken, no separate estimation of either contribution. -/
theorem thetaScaleFourMellinEnergy_eq_global_mean_variance_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      =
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
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have ha : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1
  have hab : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := scaleSubBreak_step_nonneg U i j
  exact scaleCellQuadraticForm_completed_square_le ha hab

/-! ## §7 — complete, exact bound on the geometric contribution alone (mission §9, checkpoint 4)

`geometricCellVariance a b / w` is a function of the cell endpoints `(a,b)` ONLY — it does not
depend on the arithmetic constant `C` (the signed prime discrepancy). It therefore requires no
prime-distribution input beyond the already-compiled total-length moment
(`scaleSubBreak_length_total_telescopes`). This closes the geometric contribution completely and
exactly; it does **not** close B4, since the centered-mean contribution `Σ d²/w` remains open and
is the true, honestly-identified remaining lock. -/

/-- **Single-cell geometric bound.** `G/w ≤ (9/16)(b-a)`: dropping the nonnegative term
`(log b - log a)²/w` (nonneg since the square is nonneg and `w > 0`) from the exact identity
`G/w = (9/16)(b-a) - (9/16)(log b-log a)²/w`. Degenerate cells (`a = b`) give `0 ≤ 0`. -/
theorem geometricCellVariance_div_le_cellLength {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    geometricCellVariance a b / (1 / a - 1 / b) ≤ (9 / 16) * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hw : 0 < (1 / a - 1 / b) := cellWeight_pos_of_active ha hlt
    have hlog_sq_nonneg : 0 ≤ (Real.log b - Real.log a) ^ 2 := sq_nonneg _
    unfold geometricCellVariance
    rw [div_le_iff₀ hw]
    nlinarith [hlog_sq_nonneg]
  · subst heq
    simp [geometricCellVariance]

/-- **Complete, exact bound on the full geometric contribution to B4.** Combines the single-cell
bound above with the already-compiled exact total-length moment
`scaleSubBreak_length_total_telescopes` — no prime-distribution estimate is used, no cell is
dropped. This is order `exp U` (rate 1), the same order as the previously known trivial bound:
**no subexponential gain is claimed or obtained here.** The value of this theorem is that the
geometric contribution is now completely and exactly closed, isolating the entire remaining B4
lock onto the centered-mean contribution `Σ d²/w`. -/
theorem geometricContribution_sum_le_exp
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      ≤ (9 / 16) * Real.exp U := by
  have hcell : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∀ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          ≤ (9 / 16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
    intro i _ j _
    have ha : 0 < scaleSubBreak U i j :=
      lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1
    have hab : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := scaleSubBreak_step_nonneg U i j
    exact geometricCellVariance_div_le_cellLength ha hab
  calc
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (9 / 16) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) :=
      Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => hcell i hi j hj))
    _ = (9 / 16) *
        ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            (scaleSubBreak U i (j + 1) - scaleSubBreak U i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    _ = (9 / 16) * Real.exp U := by
      rw [scaleSubBreak_length_total_telescopes hU]

/-! ## §8 — dimensionless normalization of B4 (mission "état marqué" §10, obligation 2)

Pure rescaling of `thetaScaleFourMellinEnergy_eq_global_mean_variance_sum` by `exp(-U)`. This is
not a competing energy: it exposes the rate-`1` direction already present in the physical units
as the SAME identity divided through by the cell-length total `exp U`. No new arithmetic content
is introduced. -/

/-- Normalized centered-mean contribution: `exp(-U)` times `CENTERED_MEAN_ENERGY(U)`. -/
noncomputable def normalizedCenteredStaircaseEnergy (U : ℝ) : ℝ :=
  Real.exp (-U) *
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
          (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))

/-- Normalized geometric contribution: `exp(-U)` times `GEOMETRIC_ENERGY(U)`. -/
noncomputable def normalizedGeometricStaircaseEnergy (U : ℝ) : ℝ :=
  Real.exp (-U) *
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))

/-- **Exact dimensionless B4 identity.** Pure algebraic rescaling of
`thetaScaleFourMellinEnergy_eq_global_mean_variance_sum` by `exp(-U)` (distributing the scalar
over the sum). -/
theorem thetaScaleFourMellinEnergy_normalized_identity
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    Real.exp (-U) * thetaScaleFourMellinEnergy U
      = normalizedCenteredStaircaseEnergy U + normalizedGeometricStaircaseEnergy U := by
  rw [thetaScaleFourMellinEnergy_eq_global_mean_variance_sum hU]
  unfold normalizedCenteredStaircaseEnergy normalizedGeometricStaircaseEnergy
  ring

/-- Immediate corollary in the normalized geometric bound (§7): the geometric rate-`1` bound
becomes an honest, bounded (not growing) constant after normalization — confirming the rate-`1`
direction is now visible exactly at the level exposed by `Real.exp U` cancelling. -/
theorem normalizedGeometricStaircaseEnergy_le
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    normalizedGeometricStaircaseEnergy U ≤ 9 / 16 := by
  unfold normalizedGeometricStaircaseEnergy
  have hS := geometricContribution_sum_le_exp hU
  have hexp : 0 < Real.exp (-U) := Real.exp_pos _
  have hstep :
      Real.exp (-U) *
          (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            ∑ j ∈ Finset.range (canonicalTHorizon U),
              geometricCellVariance (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
                / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        ≤ Real.exp (-U) * ((9 / 16) * Real.exp U) :=
    mul_le_mul_of_nonneg_left hS hexp.le
  have hcancel : Real.exp (-U) * ((9 / 16) * Real.exp U) = 9 / 16 := by
    rw [← mul_assoc, mul_comm (Real.exp (-U)) (9 / 16), mul_assoc, ← Real.exp_add]
    simp
  linarith [hstep, hcancel]

/-! ## §9 — marked affine staircase state (mission §9, obligations 4–5)

Reuses `thetaScaleFourDefectReal_on_prime_scale_cell` (`Round26Round27RHClosure.lean`) — already
the exact pointwise mechanism inside `scale_subcell_energy_exact`'s congruence step — to expose
the SAME affine formula on the half-open cell `Ico a b`, not just as an intermediate step buried
inside an integral computation. No second defect object, no new `p`/`R`/CELL implementation. -/

/-- **Pointwise affine formula on the full half-open cell.** For every `t` with
`a ≤ t < b` (`a,b` the cell endpoints `scaleSubBreak U i j`, `scaleSubBreak U i (j+1)`), the raw
scale-four defect is exactly affine with the SAME constant `thetaScaleFourCellConstant (i+1)
(j+1)` used throughout the B4 energy sum. This is the mechanism already used inside
`scale_subcell_energy_exact`, exposed here as a standalone pointwise fact. -/
theorem thetaScaleFourDefectReal_eq_affine_on_cell
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    {t : ℝ} (ht : t ∈ Set.Ico (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))) :
    thetaScaleFourDefectReal t
      = (3 / 4) * t + thetaScaleFourCellConstant (i + 1) (j + 1) := by
  have houter : windowBreak U i < windowBreak U (i + 1) := by
    have hbounds := scaleSubBreak_nontrivial_bounds hcell
    linarith
  have houterPrime := windowBreak_nontrivial_prime_bounds houter
  have hinnerPrime := scaleSubBreak_nontrivial_prime_bounds hcell
  have hma : (p (i + 1) : ℝ) ≤ scaleSubBreak U i j :=
    le_trans houterPrime.1 (scaleSubBreak_bounds U i j).1
  have hmb : scaleSubBreak U i (j + 1) ≤ (p (i + 1 + 1) : ℝ) :=
    le_trans (scaleSubBreak_bounds U i (j + 1)).2
      (by simpa [Nat.add_assoc] using houterPrime.2)
  have hja : (p (j + 1) : ℝ) ≤ scaleSubBreak U i j / 4 := by nlinarith [hinnerPrime.1]
  have hjb : scaleSubBreak U i (j + 1) / 4 ≤ (p (j + 1 + 1) : ℝ) := by nlinarith [hinnerPrime.2]
  have htma : (p (i + 1) : ℝ) ≤ t := le_trans hma ht.1
  have htmb : t < (p (i + 1 + 1) : ℝ) := lt_of_lt_of_le ht.2 hmb
  have htja : (p (j + 1) : ℝ) ≤ t / 4 :=
    le_trans hja ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.1)
  have htjb : t / 4 < (p (j + 1 + 1) : ℝ) :=
    lt_of_lt_of_le ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.2) hjb
  exact thetaScaleFourDefectReal_on_prime_scale_cell (m := i + 1) (j := j + 1)
    (by omega) (by omega) htma htmb htja htjb

/-- **Marked affine staircase state**: the raw scale-four defect evaluated at the LEFT endpoint
of cell `(i,j)`. This is the physical state whose trajectory across the escalier the mission
requires kept marked (not projected to a moment or a grammatical class). No second defect
object: it is literally `thetaScaleFourDefectReal` at a `scaleSubBreak` point. -/
noncomputable def cellAffineState (U : ℝ) (i j : ℕ) : ℝ :=
  thetaScaleFourDefectReal (scaleSubBreak U i j)

/-- **Cell formula for the marked state itself** (`t = a`, the left endpoint, always in
`Ico a b` when the cell is nontrivial). -/
theorem cellAffineState_eq_affine
    {U : ℝ} {i j : ℕ} (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    cellAffineState U i j
      = (3 / 4) * scaleSubBreak U i j + thetaScaleFourCellConstant (i + 1) (j + 1) :=
  thetaScaleFourDefectReal_eq_affine_on_cell hcell
    (Set.left_mem_Ico.mpr hcell)

/-- **Interior/endpoint formula relative to the marked state**: for every `t` in the cell, the
defect is the marked state plus the exact affine drift `(3/4)(t-a)`. Consumes the CELL formula
above; introduces no estimate. -/
theorem thetaScaleFourDefectReal_eq_cellAffineState_add_drift
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    {t : ℝ} (ht : t ∈ Set.Ico (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))) :
    thetaScaleFourDefectReal t
      = cellAffineState U i j + (3 / 4) * (t - scaleSubBreak U i j) := by
  rw [thetaScaleFourDefectReal_eq_affine_on_cell hcell ht, cellAffineState_eq_affine hcell]
  ring

/-- **Exact increment of the marked state across one column step, in Chebyshev coordinates.**
Both `cellAffineState U i j` and `cellAffineState U i (j+1)` are evaluated using
`cellAffineState_eq_affine`, in the two adjacent (possibly different) nontrivial cells
`(i,j)` and `(i,j+1)`. The increment splits exactly into the affine drift across the cell plus
the jump in the Chebyshev-block constant `thetaScaleFourCellConstant` — no estimate, no
diagonalization, no term dropped. -/
theorem cellAffineState_step_eq_chebyshev
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hcell' : scaleSubBreak U i (j + 1) < scaleSubBreak U i (j + 1 + 1)) :
    cellAffineState U i (j + 1) - cellAffineState U i j
      = (3 / 4) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        + (thetaScaleFourCellConstant (i + 1) (j + 1 + 1)
            - thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  rw [cellAffineState_eq_affine hcell', cellAffineState_eq_affine hcell]
  ring

/-- **Same increment, collapsed to a single entering prime log** (mission §9 target
`cellAffineState_step_eq_chebyshev`/prime form). Reuses the already-compiled exact CELL kernel
difference `thetaScaleFourCellConstant_succ_sub` — no new arithmetic content, only within the
valid CELL range `j + 1 ≤ i`. -/
theorem cellAffineState_step_eq_prime_log
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hcell' : scaleSubBreak U i (j + 1) < scaleSubBreak U i (j + 1 + 1))
    (hjm : j + 1 ≤ i) :
    cellAffineState U i (j + 1) - cellAffineState U i j
      = (3 / 4) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        + Real.log (p (j + 1 + 1)) := by
  rw [cellAffineState_step_eq_chebyshev hcell hcell',
    thetaScaleFourCellConstant_succ_sub (by omega) (by omega)]

/-- **Same increment, rewritten in `R`/Chebyshev-correction coordinates** (mission §9 target
`cellAffineState_step_eq_R`). Reuses the already-compiled `thetaScaleFourCellConstant_eq_R_difference`
at the two adjacent column indices `j` and `j+1`; the shared `R (i+1)`, `RChebyshevCorrection
(i+1)` and `p (i+1)` terms cancel identically (pure algebra, `ring`), leaving a difference of `R`
and `RChebyshevCorrection` at consecutive prime indices, with sign flipped relative to the
`m`-side difference since `C(m,·)` decreases in its second (column) argument — no new object,
no estimate. -/
theorem cellAffineState_step_eq_R
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hcell' : scaleSubBreak U i (j + 1) < scaleSubBreak U i (j + 1 + 1)) :
    cellAffineState U i (j + 1) - cellAffineState U i j
      = (3 / 4) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        + (-(R (j + 1 + 1) - R (j + 1))
            - (RChebyshevCorrection (j + 1 + 1) - RChebyshevCorrection (j + 1))
            + ((p (j + 1 + 1) : ℝ) - (p (j + 1) : ℝ))) := by
  rw [cellAffineState_step_eq_chebyshev hcell hcell',
    thetaScaleFourCellConstant_eq_R_difference (i := i) (j := j + 1),
    thetaScaleFourCellConstant_eq_R_difference (i := i) (j := j)]
  ring

/-! ## §10 — Chasles telescoping of the marked state along a row (mission §10, obligation 6,
first half)

Combines the unconditional telescoping identity `telescope_range` with the per-step increment
formula `cellAffineState_step_eq_chebyshev`, active for every step in range. This is the exact
cumulative representation `state(N) = state(0) + Σ_{k<N} localIncrement(k)` the mission requires
— no coefficient chosen after the fact, every increment is the one already proved above. -/

/-- **Row-wise Chasles/cumulative identity for the marked state.** Given that every cell from
column `0` to column `N` (inclusive of the right endpoint used by the last increment) is
nontrivial, the marked state at column `N` is exactly its value at column `0` plus the sum of the
exact per-step increments (`cellAffineState_step_eq_chebyshev`). No estimate, no term dropped,
no coefficient introduced. -/
theorem cellAffineState_row_chasles
    {U : ℝ} {i N : ℕ}
    (hactive : ∀ k ≤ N, scaleSubBreak U i k < scaleSubBreak U i (k + 1)) :
    cellAffineState U i N - cellAffineState U i 0
      = ∑ k ∈ Finset.range N,
          ((3 / 4) * (scaleSubBreak U i (k + 1) - scaleSubBreak U i k)
            + (thetaScaleFourCellConstant (i + 1) (k + 1 + 1)
                - thetaScaleFourCellConstant (i + 1) (k + 1))) := by
  rw [← telescope_range (fun k => cellAffineState U i k) N]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k < N := Finset.mem_range.mp hk
  exact cellAffineState_step_eq_chebyshev
    (hactive k hk'.le) (hactive (k + 1) hk')

/-- **Chebyshev-constant increment in `innovationJ` coordinates** (mission §9 target
`cellAffineState_step_eq_innovation`). Reuses the already-compiled
`thetaScaleFourCellConstant_eq_innovation_block_plus_explicit` at the two adjacent column
indices `j+1` and `j+2`, and peels exactly the bottom term `n = j+1` from both `Finset.Ico` sums
via the already-used `Finset.sum_eq_sum_Ico_succ_bot` — no new sum manipulation beyond the one
already employed by `thetaScaleFourCellConstant_succ_sub`. -/
theorem thetaScaleFourCellConstant_succ_sub_eq_innovation
    {i j : ℕ} (hij : j + 1 ≤ i) :
    thetaScaleFourCellConstant (i + 1) (j + 1 + 1) - thetaScaleFourCellConstant (i + 1) (j + 1)
      = -innovationJ (j + 1)
        - (phiOf (j + 1 + 1) - phiOf (j + 1))
        + (Real.log (p (j + 1 + 1)) - Real.log (p (j + 1)))
        + ((p (j + 1 + 1) : ℝ) - (p (j + 1) : ℝ)) := by
  rw [thetaScaleFourCellConstant_eq_innovation_block_plus_explicit
        (j := j + 1 + 1) (m := i + 1) (by omega) (by omega),
      thetaScaleFourCellConstant_eq_innovation_block_plus_explicit
        (j := j + 1) (m := i + 1) (by omega) (by omega)]
  have hsplitJ :
      ∑ n ∈ Finset.Ico (j + 1) (i + 1), innovationJ n
        = innovationJ (j + 1) + ∑ n ∈ Finset.Ico (j + 1 + 1) (i + 1), innovationJ n :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hsplitLog :
      ∑ n ∈ Finset.Ico (j + 1) (i + 1), (Real.log (p (n + 1)) - Real.log (p n))
        = (Real.log (p (j + 1 + 1)) - Real.log (p (j + 1)))
          + ∑ n ∈ Finset.Ico (j + 1 + 1) (i + 1), (Real.log (p (n + 1)) - Real.log (p n)) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  rw [hsplitJ, hsplitLog]
  ring

/-- **Chebyshev-constant increment in `innovationJ` coordinates, direct step form** — the same
identity restated with the increment index in the natural `j+1 → j+2` orientation matching
`cellAffineState_step_eq_R`, `cellAffineState_step_eq_prime_log`. -/
theorem cellAffineState_step_eq_innovation
    {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hcell' : scaleSubBreak U i (j + 1) < scaleSubBreak U i (j + 1 + 1))
    (hij : j + 1 ≤ i) :
    cellAffineState U i (j + 1) - cellAffineState U i j
      = (3 / 4) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
        + (-innovationJ (j + 1)
            - (phiOf (j + 1 + 1) - phiOf (j + 1))
            + (Real.log (p (j + 1 + 1)) - Real.log (p (j + 1)))
            + ((p (j + 1 + 1) : ℝ) - (p (j + 1) : ℝ))) := by
  rw [cellAffineState_step_eq_chebyshev hcell hcell',
    thetaScaleFourCellConstant_succ_sub_eq_innovation hij]

/-! ## §11 — the centered discrepancy IS a weighted marked state, plus a purely geometric drift
(mission §10, obligation 6, second half: exposing `CENTERED_MEAN_ENERGY` as built from the marked
state, not from `C` in isolation)

`staircaseCellDiscrepancy a b C = w*C + (3/4)(log b - log a)` and `cellAffineState = (3/4)a + C`
on an active cell (`cellAffineState_eq_affine`), so `C = cellAffineState - (3/4)a`. Substituting
gives the discrepancy as `w` times the marked state plus a term depending only on the cell
endpoints `(a,b)` — no arithmetic content beyond the marked state remains unaccounted for. -/

/-- **Purely geometric drift term** appearing once the discrepancy is rewritten in terms of the
marked state: depends only on the cell endpoints, never on the prime-arithmetic constant. -/
noncomputable def cellStateDrift (a b : ℝ) : ℝ :=
  (3 / 4) * ((Real.log b - Real.log a) - a * (1 / a - 1 / b))

/-- **The centered discrepancy is exactly `w` times the marked state plus the geometric drift.**
No estimate: pure algebraic substitution of `cellAffineState_eq_affine` into the definition of
`staircaseCellDiscrepancy`. -/
theorem staircaseCellDiscrepancy_eq_weighted_state_add_drift
    {U : ℝ} {i j : ℕ} (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    staircaseCellDiscrepancy
        (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        (thetaScaleFourCellConstant (i + 1) (j + 1))
      = (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * cellAffineState U i j
        + cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) := by
  have hC : thetaScaleFourCellConstant (i + 1) (j + 1)
      = cellAffineState U i j - (3 / 4) * scaleSubBreak U i j := by
    rw [cellAffineState_eq_affine hcell]; ring
  unfold staircaseCellDiscrepancy cellStateDrift
  rw [hC]
  ring

/-- **`CENTERED_MEAN_ENERGY` in weighted-state form, on each active cell.** Squaring and
dividing by `w` the previous identity: the per-cell centered energy `d²/w` is exactly
`w*state² + 2*state*drift + drift²/w` — the marked state now appears explicitly, with a weight
`w` that is exactly the same weight used throughout the B4 decomposition. No term dropped, no
cross term discarded. -/
theorem staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy
    {U : ℝ} {i j : ℕ} (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    staircaseCellDiscrepancy
        (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * cellAffineState U i j ^ 2
        + 2 * cellAffineState U i j
            * cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        + cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
  have hw : (0:ℝ) < 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) :=
    cellWeight_pos_of_active
      (lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1) hcell
  rw [staircaseCellDiscrepancy_eq_weighted_state_add_drift hcell]
  field_simp
  ring

/-- **Unconditional (active-or-degenerate) weighted-state form**, extending the previous theorem
from `a < b` to `a ≤ b`: at `a = b` every term is `0` (`w = 0`, `cellStateDrift a a = 0`), on
both sides, matching the degenerate convention already used by
`scaleCellQuadraticForm_completed_square_le`. -/
theorem staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le
    {U : ℝ} {i j : ℕ} (hcell : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1)) :
    staircaseCellDiscrepancy
        (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * cellAffineState U i j ^ 2
        + 2 * cellAffineState U i j
            * cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        + cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
            / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
  rcases lt_or_eq_of_le hcell with hlt | heq
  · exact staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy hlt
  · simp [staircaseCellDiscrepancy, cellStateDrift, ← heq]
end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.scaleCellQuadraticForm_completed_square_le
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_global_mean_variance_sum
#print axioms RhGap.geometricCellVariance_div_le_cellLength
#print axioms RhGap.geometricContribution_sum_le_exp
#print axioms RhGap.thetaScaleFourDefectReal_eq_affine_on_cell
#print axioms RhGap.cellAffineState_eq_affine
#print axioms RhGap.thetaScaleFourDefectReal_eq_cellAffineState_add_drift
#print axioms RhGap.cellAffineState_step_eq_chebyshev
#print axioms RhGap.cellAffineState_step_eq_prime_log
#print axioms RhGap.cellAffineState_step_eq_R
#print axioms RhGap.cellAffineState_step_eq_innovation
#print axioms RhGap.cellAffineState_row_chasles
#print axioms RhGap.staircaseCellDiscrepancy_eq_weighted_state_add_drift
