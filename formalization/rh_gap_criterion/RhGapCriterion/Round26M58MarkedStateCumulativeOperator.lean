/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M58MarkedStateGeometry

/-!
# Tour 10E — énergie centrée en forme d'état marqué, et opérateur cumulatif

## Objet sémantique réalisé

Le **transfert de charge d'un porteur vers un autre** : l'énergie centrée, écrite sur la
constante arithmétique, est réécrite sur l'état marqué et ses incréments.

## Contenu

* `centeredMeanEnergy_eq_global_weighted_state_energy` : l'énergie centrée globale = énergie
  pondérée de l'état marqué + double produit avec la dérive + énergie de dérive. Identité
  EXACTE, aucun terme croisé jeté, aucune valeur absolue ;
* `row_energy_expansion` : identité de Fubini/Abel **générique** (aucun contenu B4), valable
  pour toute suite vérifiant une récursion de Chasles ;
* `cellAffineState_row_energy_eq_cumulative_operator_plus_quadratic_remainder` : l'énergie
  pondérée d'une ligne active EST un terme constant + un **opérateur cumulatif linéaire**
  appliqué aux incréments, à noyau explicite de somme de queue, + un reste quadratique ;
* restriction au support diagonal et caractérisations de la positivité du poids.

## LIMITATION — statut exact de l'opérateur cumulatif

L'opérateur cumulatif est **explicite** et son noyau de queue est **positif** (somme de poids
cellulaires positifs). Il n'est **NI uniformément borné NI coercif** : ce n'est qu'une
IDENTITÉ. Aucune majoration n'en découle.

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

/-- **Global `CENTERED_MEAN_ENERGY` in weighted-marked-state form** (mission §10, obligation 6
second half — the centered contribution exposed as built from the marked state, not `C` in
isolation). Sums the previous cell-wise identity over the exact double staircase index range
already used by `thetaScaleFourMellinEnergy_eq_global_mean_variance_sum`. No cell dropped, no
absolute value taken, no cross term discarded. -/
theorem centeredMeanEnergy_eq_global_weighted_state_energy
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
          (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      =
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * cellAffineState U i j ^ 2)
      +
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        2 * cellAffineState U i j
          * cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)))
      +
    (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
        cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le
    (scaleSubBreak_step_nonneg U i j)

/-! ## §12 — the weighted marked-state row energy as a cumulative operator applied to the
increments (mission §10, obligation 6, second half — the real substitution)

Pure finite-sum Fubini/Abel identity (`sum_weight_mul_partial_sum_eq_tail_bilinear`, proved by
induction on the horizon, no B4-specific content) applied to
`cellAffineState_row_chasles`: on an active row, `Σ_j w(j)*state(j)²` splits into a constant
term, a genuine LINEAR cumulative operator applied to the increments (weighted by the exact
tail-sum kernel `rowTailWeight`), and a remaining quadratic term in the partial increment sums.
The linear term is the "cumulative operator applied to `localIncrement`" the mission requires;
the quadratic remainder is named but not further expanded this session — the next concrete
target. -/

/-- **General finite Abel/Fubini identity**, independent of any B4 object: swapping the order
of summation in `Σ_j w(j) * Σ_{k<j} inc(k)` replaces the triangular double sum with the
tail-weight kernel `Σ_{j>k} w(j)`. Proved by induction on the horizon: adding index `M` adds
`w(M)*S(M)` to the left exactly once, and adds `w(M)*inc(k)` to every existing `k<M` term on the
right (via `Finset.sum_Ico_succ_top`), which sum to the same quantity. -/
theorem sum_weight_mul_partial_sum_eq_tail_bilinear
    (w inc : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, w j * (∑ k ∈ Finset.range j, inc k)
      = ∑ k ∈ Finset.range M, inc k * (∑ j ∈ Finset.Ico (k + 1) M, w j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hrw : ∀ k ∈ Finset.range M,
        inc k * (∑ j ∈ Finset.Ico (k + 1) (M + 1), w j)
          = inc k * (∑ j ∈ Finset.Ico (k + 1) M, w j) + inc k * w M := by
      intro k hk
      have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
      rw [Finset.sum_Ico_succ_top hkM]
      ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib]
    have hz : (∑ j ∈ Finset.Ico (M + 1) (M + 1), w j) = 0 := by simp
    rw [hz]
    have hM0 : (inc M) * (0 : ℝ) = 0 := by ring
    have hSM : (∑ k ∈ Finset.range M, inc k * w M) = (∑ k ∈ Finset.range M, inc k) * w M := by
      rw [Finset.sum_mul]
    rw [hM0, add_zero, hSM]
    ring

/-- **General row-energy expansion**: for ANY sequence `state` satisfying the Chasles recursion
`state j = s0 + Σ_{k<j} inc k`, the weighted energy `Σ_j w(j)*state(j)²` splits exactly into a
constant term, the cumulative-operator linear term, and the quadratic remainder. Independent of
any B4 object; instantiated below for `cellAffineState`. -/
theorem row_energy_expansion
    (w inc : ℕ → ℝ) (s0 : ℝ) (Nrow : ℕ) (state : ℕ → ℝ)
    (hstate : ∀ j < Nrow, state j = s0 + ∑ k ∈ Finset.range j, inc k) :
    ∑ j ∈ Finset.range Nrow, w j * (state j) ^ 2
      = s0 ^ 2 * (∑ j ∈ Finset.range Nrow, w j)
        + 2 * s0 * (∑ k ∈ Finset.range Nrow, inc k * (∑ j ∈ Finset.Ico (k + 1) Nrow, w j))
        + ∑ j ∈ Finset.range Nrow, w j * (∑ k ∈ Finset.range j, inc k) ^ 2 := by
  have hexpand : ∀ j ∈ Finset.range Nrow,
      w j * (state j) ^ 2
        = w j * s0 ^ 2
          + 2 * s0 * (w j * (∑ k ∈ Finset.range j, inc k))
          + w j * (∑ k ∈ Finset.range j, inc k) ^ 2 := by
    intro j hj
    rw [hstate j (Finset.mem_range.mp hj)]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← sum_weight_mul_partial_sum_eq_tail_bilinear w inc Nrow]
  ring

/-- One-step local increment of the marked state, named for reuse
(matches the summand of `cellAffineState_row_chasles`). -/
noncomputable def rowLocalIncrement (U : ℝ) (i k : ℕ) : ℝ :=
  (3 / 4) * (scaleSubBreak U i (k + 1) - scaleSubBreak U i k)
    + (thetaScaleFourCellConstant (i + 1) (k + 1 + 1) - thetaScaleFourCellConstant (i + 1) (k + 1))

/-- **Row-level instantiation: the weighted marked-state energy on an active row IS a cumulative
operator applied to the exact increments, plus a constant term and a quadratic remainder.** The
middle term — `Σ_k rowLocalIncrement(k) * (tail-sum of the weight beyond k)` — is exactly the
"cumulative operator applied to `localIncrement`" the mission requires: a genuine bounded linear
functional of the increments with an explicit, computable kernel. The last term (the quadratic
remainder `Σ_j w(j)*(partial increment sum)²`) is the next object to expand into a full Gram
kernel — not attempted this session. -/
theorem cellAffineState_row_energy_eq_cumulative_operator_plus_quadratic_remainder
    {U : ℝ} {i Nrow : ℕ}
    (hactive : ∀ k ≤ Nrow, scaleSubBreak U i k < scaleSubBreak U i (k + 1)) :
    ∑ j ∈ Finset.range Nrow,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      = (cellAffineState U i 0) ^ 2
          * (∑ j ∈ Finset.range Nrow, (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * cellAffineState U i 0
            * (∑ k ∈ Finset.range Nrow,
                rowLocalIncrement U i k
                  * (∑ j ∈ Finset.Ico (k + 1) Nrow,
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ j ∈ Finset.range Nrow,
            (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
              * (∑ k ∈ Finset.range j, rowLocalIncrement U i k) ^ 2 := by
  refine row_energy_expansion
    (fun j => 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
    (rowLocalIncrement U i) (cellAffineState U i 0) Nrow (cellAffineState U i) (fun j hj => ?_)
  have := cellAffineState_row_chasles (U := U) (i := i) (N := j)
    (fun k hk => hactive k (hk.trans hj.le))
  unfold rowLocalIncrement
  linarith [this]

/-! ## §13 — exact active support of a row (mission "SUPPORT ACTIF RÉEL", obligations B–D)

**Inventory (obligation A):** searched exhaustively for an existing row-interval-support
theorem; none exists under any name. The trailing (right) boundary of the active support is
already fully closed and unconditional via `scaleSubBreak_succ_eq_of_ge` (§10 E, prior session):
beyond `j = i`, `scaleSubBreak` is constant, hence the cell weight vanishes identically — no
estimate, no case split needed. This is used below to prove an UNCONDITIONAL support-restriction
theorem (no `hactive` hypothesis at all) that cuts every row down to `j < min (i+1) Horizon`,
regardless of what happens inside that shorter range.

The LEFT boundary of the active support (the smallest `j` for which the cell becomes nonempty)
depends on `U` and `i` through the prime-counting threshold `4·p(j+2) ≥ windowBreak U i`
(`scaleSubBreak_cell_degenerate_of_not_right_overlap`), a genuine real-valued index-inversion
problem analogous to `activeLowerIndex`/`activeUpperIndex`. Closing it as a full
`blockWeight U i j > 0 ↔ j ∈ Ico (rowActiveStart U i) (rowActiveStop U i)` theorem — handling
both overlap disjuncts, the boundary-equality case, and proving no gaps strictly between the two
thresholds — is a genuine standalone combinatorial-geometric proof not completed this session;
see the honest residual recorded in `docs/RH_MASTER_SOLUTION.md`. `ROW_POSITIVE_SUPPORT_INTERVAL_PROVED`
therefore remains `false`; what IS proved below is real, unconditional progress on the same
target: the row support is contained in `Ico 0 (i+1)`, closing the right/trailing half exactly. -/

/-- **Cell weight vanishes past the diagonal, unconditionally.** Direct consequence of
`scaleSubBreak_succ_eq_of_ge`: no case split, no estimate. -/
theorem cellWeight_eq_zero_of_ge {U : ℝ} {i j : ℕ} (hij : i + 1 ≤ j) :
    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) = 0 := by
  rw [scaleSubBreak_succ_eq_of_ge hij]; ring

/-- **Unconditional trailing-support restriction of the row energy** (obligation D, right/trailing
half, fully closed, no `hactive` hypothesis anywhere): every row's weighted marked-state energy
already equals its restriction to `j < min (i+1) Horizon`, regardless of activity — handles empty
and singleton rows automatically via `Finset.sum_subset`, no case split imposed on the caller. -/
theorem centeredMeanEnergyRow_eq_restricted_to_diagonal
    {U : ℝ} {i Horizon : ℕ} :
    ∑ j ∈ Finset.range Horizon,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      =
    ∑ j ∈ Finset.range (min (i + 1) Horizon),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right (i + 1) Horizon)) ?_).symm
  intro j hjH hjmin
  have hjH' : j < Horizon := Finset.mem_range.mp hjH
  have hjmin' : ¬ j < min (i + 1) Horizon := by
    simpa [Finset.mem_range] using hjmin
  have hij : i + 1 ≤ j := by
    by_contra hcon
    push_neg at hcon
    exact hjmin' (lt_min hcon hjH')
  rw [cellWeight_eq_zero_of_ge hij]
  ring

/-- **Shifted Chasles on an arbitrary starting index** (mission obligation C). Direct
generalization of `cellAffineState_row_chasles` from start index `0` to an arbitrary `q ≤ j`:
same proof technique (`telescope_range`-style unconditional telescoping combined with the
per-step increment formula), only the base point of the telescoping sum changes. No new
arithmetic content beyond what `cellAffineState_step_eq_chebyshev` already supplies. -/
theorem cellAffineState_shifted_chasles
    {U : ℝ} {i q j : ℕ} (hqj : q ≤ j)
    (hactive : ∀ k, q ≤ k → k ≤ j → scaleSubBreak U i k < scaleSubBreak U i (k + 1)) :
    cellAffineState U i j
      = cellAffineState U i q + ∑ k ∈ Finset.Ico q j, rowLocalIncrement U i k := by
  have htel := sum_Ico_forward_difference (fun k => cellAffineState U i k) hqj
  have hcongr : ∀ k ∈ Finset.Ico q j,
      cellAffineState U i (k + 1) - cellAffineState U i k = rowLocalIncrement U i k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    unfold rowLocalIncrement
    linarith [cellAffineState_step_eq_chebyshev
      (hactive k hk1 hk2.le) (hactive (k + 1) (by omega) hk2)]
  rw [Finset.sum_congr rfl hcongr] at htel
  linarith [htel]

/-- **Global (both-index) trailing-support restriction of the weighted marked-state energy**
(obligation D, right/trailing half, unconditional). Direct `Finset.sum_congr` lift of
`centeredMeanEnergyRow_eq_restricted_to_diagonal` over the outer row index — no cell, no row,
no multiplicity lost or assumed active. -/
theorem globalWeightedStateEnergy_eq_diagonal_restricted
    {U : ℝ} {HorizonOuter HorizonInner : ℕ} :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range HorizonInner,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2)
      =
    ∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range (min (i + 1) HorizonInner),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 :=
  Finset.sum_congr rfl (fun _ _ => centeredMeanEnergyRow_eq_restricted_to_diagonal)


/-! ## §14 — the exact row-nondegeneracy gate, and the unconditional weight-positivity criterion
(mission §0B.1–§0B.3, §4–§8: SUPPORT ACTIF RÉEL, corrected)

The plan's original target `0 < blockWeight U i j ↔ 4p(j+1) < W(i+1) ∧ W(i) < 4p(j+2)` is FALSE
as written: it omits the row-nondegeneracy gate `W(i) < W(i+1)`. On a saturated row
(`W(i) = W(i+1)`) the cell weight is identically zero for every `j`, yet the two prime
conditions can both hold. The exact criterion below carries the gate explicitly, and is proved
for the object the energy actually uses — the inverse-mass weight
`1/scaleSubBreak U i j - 1/scaleSubBreak U i (j+1)` — completely unconditionally: no `hj`, no
`hi`, no clamp hypothesis anywhere. -/

/-- **The weight is positive iff the underlying `scaleSubBreak` step is strict.** Fully
unconditional: uses only `scaleSubBreak_step_nonneg` (weak monotonicity, always true) and
`windowBreak_ge`/`Real.exp_pos` for positivity of `scaleSubBreak U i j`. -/
theorem scaleSubBreak_weight_pos_iff_step_pos (U : ℝ) (i j : ℕ) :
    0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) ↔
      scaleSubBreak U i j < scaleSubBreak U i (j + 1) := by
  have hpos : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (le_trans (windowBreak_ge U i) (le_max_left _ _))
  have hstep := scaleSubBreak_step_nonneg U i j
  have hpos' : 0 < scaleSubBreak U i (j + 1) := lt_of_lt_of_le hpos hstep
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have heq : scaleSubBreak U i j = scaleSubBreak U i (j + 1) := le_antisymm hstep hcon
    rw [heq] at h; simp at h
  · intro h
    have := one_div_lt_one_div_of_lt hpos h
    linarith

/-- **The exact clamp form of the strict step condition.** `scaleSubBreak` is a `max`-of-`min`
clamp (`max_min_clamp_diff`, already compiled), so the step is strict exactly when the clamp
window `[max(4p(j+1), W(i)), min(4p(j+2), W(i+1)))` is nonempty. -/
theorem scaleSubBreak_step_pos_iff_maxmin (U : ℝ) (i j : ℕ) :
    scaleSubBreak U i j < scaleSubBreak U i (j + 1) ↔
      max (4 * (p (j + 1) : ℝ)) (windowBreak U i)
        < min (4 * (p (j + 2) : ℝ)) (windowBreak U (i + 1)) := by
  have hle : (4 : ℝ) * (p (j + 1) : ℝ) ≤ 4 * (p (j + 1 + 1) : ℝ) := by
    have : (p (j + 1) : ℝ) ≤ (p (j + 1 + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 1 + 1)
    linarith
  have hX : windowBreak U i ≤ windowBreak U (i + 1) := windowBreak_step_nonneg U i
  have hclamp := max_min_clamp_diff (4 * (p (j + 1) : ℝ)) (4 * (p (j + 1 + 1) : ℝ))
    (windowBreak U i) (windowBreak U (i + 1)) hle hX
  unfold scaleSubBreak
  constructor
  · intro h
    have hpos : 0 < max (0 : ℝ)
        (min (4 * (p (j + 1 + 1) : ℝ)) (windowBreak U (i + 1))
          - max (4 * (p (j + 1) : ℝ)) (windowBreak U i)) := by
      rw [← hclamp]; linarith
    rcases max_cases (0 : ℝ)
        (min (4 * (p (j + 1 + 1) : ℝ)) (windowBreak U (i + 1))
          - max (4 * (p (j + 1) : ℝ)) (windowBreak U i)) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [he] at hpos
      have hj2 : (j + 1 + 1) = j + 2 := by omega
      rw [hj2] at hpos
      linarith
  · intro h
    have h' : max (4 * (p (j + 1) : ℝ)) (windowBreak U i)
        < min (4 * (p (j + 1 + 1) : ℝ)) (windowBreak U (i + 1)) := by
      have hj2 : (j + 1 + 1) = j + 2 := by omega
      rw [hj2]; exact h
    have hpos : 0 < max (0 : ℝ)
        (min (4 * (p (j + 1 + 1) : ℝ)) (windowBreak U (i + 1))
          - max (4 * (p (j + 1) : ℝ)) (windowBreak U i)) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [← hclamp] at hpos
    linarith

/-- **The four exact conditions, gate included** (mission §0B.1, corrected target). The first
condition (`4p(j+1) < 4p(j+2)`) is a tautology (`p` strictly increasing); the second is the exit
condition (a down-set in `j`); the third is the entry condition (an up-set in `j`); the fourth
is the row-nondegeneracy GATE (`W(i) < W(i+1)`), independent of `j`. -/
theorem scaleSubBreak_step_pos_iff_four_conditions (U : ℝ) (i j : ℕ) :
    scaleSubBreak U i j < scaleSubBreak U i (j + 1) ↔
      (4 * (p (j + 1) : ℝ) < 4 * (p (j + 2) : ℝ)
        ∧ 4 * (p (j + 1) : ℝ) < windowBreak U (i + 1)
        ∧ windowBreak U i < 4 * (p (j + 2) : ℝ)
        ∧ windowBreak U i < windowBreak U (i + 1)) := by
  rw [scaleSubBreak_step_pos_iff_maxmin]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [ (have := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_left _ _)));
        (have := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_right _ _)));
        (have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_left _ _)));
        (have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_right _ _)))] <;>
      linarith
  · rintro ⟨h1, h2, h3, h4⟩
    exact max_lt (lt_min h1 h2) (lt_min h3 h4)

/-- **BLOCKWEIGHT_POS_IFF_SCALESUBBREAK_STRICT, on the true weight object.** Combines the two
theorems above: the inverse-mass weight actually used by the energy is positive exactly under
the gated four-condition criterion. Fully unconditional. -/
theorem scaleSubBreak_weight_pos_iff_four_conditions (U : ℝ) (i j : ℕ) :
    0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) ↔
      (4 * (p (j + 1) : ℝ) < 4 * (p (j + 2) : ℝ)
        ∧ 4 * (p (j + 1) : ℝ) < windowBreak U (i + 1)
        ∧ windowBreak U i < 4 * (p (j + 2) : ℝ)
        ∧ windowBreak U i < windowBreak U (i + 1)) := by
  rw [scaleSubBreak_weight_pos_iff_step_pos, scaleSubBreak_step_pos_iff_four_conditions]

/-- **`blockWeight` version, as a corollary** (mission §0B.2: "fais la version blockWeight
ENSUITE"), via the already-compiled `cellInverseMass_eq_blockWeight` (which does need
`hj : j < canonicalTHorizon U`). -/
theorem blockWeight_pos_iff_scaleSubBreak_step_pos {U : ℝ} {i j : ℕ}
    (hj : j < canonicalTHorizon U) :
    0 < blockWeight U i j ↔ scaleSubBreak U i j < scaleSubBreak U i (j + 1) := by
  rw [← cellInverseMass_eq_blockWeight U i j hj, scaleSubBreak_weight_pos_iff_step_pos]

/-- **`blockWeight` version of the full gated criterion**, as a further corollary. -/
theorem blockWeight_pos_iff_strict_row_overlap {U : ℝ} {i j : ℕ}
    (hj : j < canonicalTHorizon U) :
    0 < blockWeight U i j ↔
      (4 * (p (j + 1) : ℝ) < 4 * (p (j + 2) : ℝ)
        ∧ 4 * (p (j + 1) : ℝ) < windowBreak U (i + 1)
        ∧ windowBreak U i < 4 * (p (j + 2) : ℝ)
        ∧ windowBreak U i < windowBreak U (i + 1)) := by
  rw [blockWeight_pos_iff_scaleSubBreak_step_pos hj, scaleSubBreak_step_pos_iff_four_conditions]
end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.centeredMeanEnergy_eq_global_weighted_state_energy
#print axioms RhGap.sum_weight_mul_partial_sum_eq_tail_bilinear
#print axioms RhGap.row_energy_expansion
#print axioms RhGap.cellAffineState_row_energy_eq_cumulative_operator_plus_quadratic_remainder
#print axioms RhGap.centeredMeanEnergyRow_eq_restricted_to_diagonal
#print axioms RhGap.cellAffineState_shifted_chasles
#print axioms RhGap.globalWeightedStateEnergy_eq_diagonal_restricted
