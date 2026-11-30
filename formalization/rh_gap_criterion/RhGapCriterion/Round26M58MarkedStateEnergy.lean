/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M58MarkedStateCumulativeOperator

/-!
# Tour 10E — support actif exact de l'énergie d'état marqué

## Objet sémantique réalisé

Le **porteur réel** de la ligne : les seules colonnes où la cellule est non dégénérée.

## Contenu

* `rowActiveStart` / `rowActiveStopRaw` / `rowActiveStop` : les bords exacts du support ;
* `row_positive_support_interval` : le poids est strictement positif **si et seulement si**
  `j ∈ Ico (rowActiveStart U i) (rowActiveStop U i)` — le support est un intervalle, cas vide
  et cas singleton inclus (`rowActiveStop` est défini de sorte que le support vide donne un
  `Ico` vide) ;
* restriction canonique de l'énergie de ligne et de l'énergie globale à ce support ;
* télescopage exact des masses de queue (`rowActiveTailWeight_telescopes`) ;
* bornes cubiques exactes sur la variance géométrique et sur la dérive, par cellule.

## LIMITATION

Ces énoncés sont des identités de support et des bornes **par cellule**. Aucun contrôle global
n'en découle sans une borne sur la longueur de cellule.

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

/-! ## §15 — the exact row-active-support interval (mission §4–§8, obligations A–D)

`rowActiveStart`/`rowActiveStop` are defined via `Nat.sInf`, exactly the technique already used
for `activeLowerIndex`/`activeUpperIndex` (§G4 above). The row-nondegeneracy GATE (§14) is
absorbed directly into the definition of `rowActiveStop` (plan option (b), the principal's
recommendation): when the gate fails, `rowActiveStop` collapses to `rowActiveStart`, so the
resulting `Finset.Ico` is forced empty, matching the true (identically-zero) weight row. This
keeps the headline theorem a clean `0 < w ↔ j ∈ Ico(start,stop)` with no separate side
condition for the caller to track. -/

/-- The prime-index entry threshold: the first `j` for which the cell's up-set condition
(`W(i) < 4p(j+2)`) holds. -/
noncomputable def rowActiveStart (U : ℝ) (i : ℕ) : ℕ :=
  sInf {j : ℕ | windowBreak U i < 4 * (p (j + 2) : ℝ)}

/-- The prime-index exit threshold (gate not yet applied): the first `j` for which the cell's
down-set condition (`4p(j+1) < W(i+1)`) FAILS. -/
noncomputable def rowActiveStopRaw (U : ℝ) (i : ℕ) : ℕ :=
  sInf {j : ℕ | ¬ (4 * (p (j + 1) : ℝ) < windowBreak U (i + 1))}

/-- **The exact right boundary, gate included** (plan option (b)): when the row is
nondegenerate (`W(i) < W(i+1)`), the right boundary is the genuine exit threshold; otherwise it
collapses to `rowActiveStart`, forcing the interval empty. -/
noncomputable def rowActiveStop (U : ℝ) (i : ℕ) : ℕ :=
  if windowBreak U i < windowBreak U (i + 1) then rowActiveStopRaw U i else rowActiveStart U i

/-- Witness used for both nonemptiness proofs below: `canonicalTHorizon U` already dominates
`exp U` in `p`-value (`canonicalTHorizon_dominates`), hence dominates any `windowBreak` value
(`≤ 2 exp U`) after one more step and a factor of `4`. -/
private theorem rowActiveThreshold_witness (U : ℝ) :
    Real.exp U ≤ (p (canonicalTHorizon U + 2) : ℝ) := by
  have h1 := canonicalTHorizon_dominates U
  have h2 : (p (canonicalTHorizon U + 1) : ℝ) ≤ (p (canonicalTHorizon U + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : canonicalTHorizon U + 1 ≤ canonicalTHorizon U + 2)
  linarith

theorem rowActiveStart_set_nonempty (U : ℝ) (i : ℕ) :
    {j : ℕ | windowBreak U i < 4 * (p (j + 2) : ℝ)}.Nonempty := by
  refine ⟨canonicalTHorizon U, ?_⟩
  show windowBreak U i < 4 * (p (canonicalTHorizon U + 2) : ℝ)
  have hw := windowBreak_le_two U i
  have hwit := rowActiveThreshold_witness U
  have hexp := Real.exp_pos U
  linarith

theorem rowActiveStopRaw_set_nonempty (U : ℝ) (i : ℕ) :
    {j : ℕ | ¬ (4 * (p (j + 1) : ℝ) < windowBreak U (i + 1))}.Nonempty := by
  refine ⟨canonicalTHorizon U, ?_⟩
  show ¬ (4 * (p (canonicalTHorizon U + 1) : ℝ) < windowBreak U (i + 1))
  have hw := windowBreak_le_two U (i + 1)
  have h1 := canonicalTHorizon_dominates U
  push_neg
  linarith

/-- **Entry condition is exactly `rowActiveStart ≤ j`** (up-set characterization). -/
theorem lt_four_p_succ_succ_iff_rowActiveStart_le (U : ℝ) (i j : ℕ) :
    windowBreak U i < 4 * (p (j + 2) : ℝ) ↔ rowActiveStart U i ≤ j := by
  have hne := rowActiveStart_set_nonempty U i
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro hle
    have hmem : rowActiveStart U i ∈ {j : ℕ | windowBreak U i < 4 * (p (j + 2) : ℝ)} :=
      Nat.sInf_mem hne
    have hmono : (p (rowActiveStart U i + 2) : ℝ) ≤ (p (j + 2) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : rowActiveStart U i + 2 ≤ j + 2)
    have hmem' : windowBreak U i < 4 * (p (rowActiveStart U i + 2) : ℝ) := hmem
    linarith

/-- **Exit condition is exactly `j < rowActiveStopRaw`** (down-set characterization). -/
theorem four_p_succ_lt_iff_lt_rowActiveStopRaw (U : ℝ) (i j : ℕ) :
    4 * (p (j + 1) : ℝ) < windowBreak U (i + 1) ↔ j < rowActiveStopRaw U i := by
  have hne := rowActiveStopRaw_set_nonempty U i
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have hmem : rowActiveStopRaw U i
        ∈ {j : ℕ | ¬ (4 * (p (j + 1) : ℝ) < windowBreak U (i + 1))} := Nat.sInf_mem hne
    have hmono : (p (rowActiveStopRaw U i + 1) : ℝ) ≤ (p (j + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : rowActiveStopRaw U i + 1 ≤ j + 1)
    exact hmem (by linarith)
  · intro hlt
    have hnmem : j ∉ {j : ℕ | ¬ (4 * (p (j + 1) : ℝ) < windowBreak U (i + 1))} :=
      Nat.notMem_of_lt_sInf hlt
    exact not_not.mp hnmem

/-- **`ROW_POSITIVE_SUPPORT_INTERVAL_PROVED`: the exact, unconditional positive-support
theorem.** The weight the energy actually uses is positive exactly on the closed interval
`Ico (rowActiveStart U i) (rowActiveStop U i)` — no hole, no external hypothesis, gate
included. This is the corrected replacement for the plan's originally-stated (false) target. -/
theorem row_positive_support_interval (U : ℝ) (i j : ℕ) :
    0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) ↔
      j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) := by
  rw [scaleSubBreak_weight_pos_iff_four_conditions, Finset.mem_Ico]
  have htaut : 4 * (p (j + 1) : ℝ) < 4 * (p (j + 2) : ℝ) := by
    have : (p (j + 1) : ℝ) < (p (j + 2) : ℝ) := by
      exact_mod_cast p_strictMono (by omega : j + 1 < j + 2)
    linarith
  unfold rowActiveStop
  by_cases hgate : windowBreak U i < windowBreak U (i + 1)
  · rw [if_pos hgate]
    rw [four_p_succ_lt_iff_lt_rowActiveStopRaw, lt_four_p_succ_succ_iff_rowActiveStart_le]
    constructor
    · rintro ⟨_, h2, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨htaut, h2, h3, hgate⟩
  · rw [if_neg hgate]
    constructor
    · rintro ⟨_, _, _, hg⟩; exact absurd hg hgate
    · rintro ⟨h1, h2⟩; exact absurd h2 (not_lt.mpr h1)

/-- **Regression check (mission §0B.10): the trailing bound `stop ≤ i+1` is a genuine
corollary**, not an independent assumption, whenever the row is actually nonempty. Uses the
already-compiled `scaleSubBreak_nontrivial_inner_index_le_outer_index`. -/
theorem rowActiveStop_le_i_succ_of_nonempty {U : ℝ} {i : ℕ}
    (hne : rowActiveStart U i < rowActiveStop U i) :
    rowActiveStop U i ≤ i + 1 := by
  have hmem : rowActiveStop U i - 1 ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) := by
    apply Finset.mem_Ico.mpr
    have hstop_pos : 1 ≤ rowActiveStop U i := by omega
    omega
  have hpos : 0 < (1 / scaleSubBreak U i (rowActiveStop U i - 1)
      - 1 / scaleSubBreak U i (rowActiveStop U i - 1 + 1)) :=
    (row_positive_support_interval U i (rowActiveStop U i - 1)).mpr hmem
  have hstep : scaleSubBreak U i (rowActiveStop U i - 1)
      < scaleSubBreak U i (rowActiveStop U i - 1 + 1) :=
    (scaleSubBreak_weight_pos_iff_step_pos U i (rowActiveStop U i - 1)).mp hpos
  have hji : (rowActiveStop U i - 1) ≤ i :=
    scaleSubBreak_nontrivial_inner_index_le_outer_index hstep
  omega

/-! **Obligation A (mission §0B.9), non-duplication note.** `activeLowerIndex`/`activeUpperIndex`
are indexed by a continuous outer variable `t` and carry two clamps not present in
`rowActiveStart`/`rowActiveStop` (`min (canonicalTHorizon U) ·` inside `primeClampEndpoint`, and
the constant `2 * exp U` inside `dynamicFibreRight`): they are genuinely different objects, not
definitionally the same threshold. The exact obstruction to a bridge lemma
`rowActiveStart U i + 1 = activeLowerIndex U (windowBreak U i)` is that `activeLowerIndex`'s
defining predicate is `t < dynamicFibreRight U m = min (4 p(m+1)) (2 exp U)`, which agrees with
`rowActiveStart`'s defining predicate `windowBreak U i < 4 p(m+2)` (after a shift `m ↦ m+1`) only
on the sub-domain where the `2 exp U` clamp is not yet active, i.e. `4 p(m+1) ≤ 2 exp U`; no such
bridge lemma is proved here (the obstruction is the clamp, not a missing calculation), per the
mission's explicit "either prove or document" alternative. -/

/-! ## §16 — the trailing-support restriction sharpens to the exact support (mission §9) -/

/-- **`GLOBAL_EXACT_SUPPORT_RECOMPOSITION_PROVED`: the row energy restricted to its true exact
support**, sharper than the previously-compiled `centeredMeanEnergyRow_eq_restricted_to_diagonal`
(which only used the gross `j < i+1` bound). Requires `rowActiveStop U i ≤ Horizon` so the exact
support fits inside the summation range; degenerate (`start ≥ stop`) rows are handled
automatically since `Finset.Ico` is then empty. -/
theorem centeredMeanEnergyRow_eq_rowActiveSupport
    {U : ℝ} {i Horizon : ℕ} (hstop : rowActiveStop U i ≤ Horizon) :
    ∑ j ∈ Finset.range Horizon,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      =
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 := by
  refine (Finset.sum_subset ?_ ?_).symm
  · intro j hj
    have hj' : j < rowActiveStop U i := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (lt_of_lt_of_le hj' hstop)
  · intro j _ hjnot
    have hjnot' : j ∉ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) := hjnot
    have hw0 : ¬ 0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
      rw [row_positive_support_interval]; exact hjnot'
    have hwnn : 0 ≤ (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le
        (lt_of_lt_of_le (Real.exp_pos U) (le_trans (windowBreak_ge U i) (le_max_left _ _)))
        (scaleSubBreak_step_nonneg U i j))
    have hw0' : (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) = 0 :=
      le_antisymm (not_lt.mp hw0) hwnn
    rw [hw0']; ring

/-- **`GLOBAL_TRAILING_SUPPORT_RESTRICTION_PROVED`, global (both-index) exact-support version.**
Direct lift over the outer row index, paralleling `globalWeightedStateEnergy_eq_diagonal_restricted`. -/
theorem globalWeightedStateEnergy_eq_rowActiveSupport
    {U : ℝ} {HorizonOuter HorizonInner : ℕ}
    (hstop : ∀ i < HorizonOuter, rowActiveStop U i ≤ HorizonInner) :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range HorizonInner,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2)
      =
    ∑ i ∈ Finset.range HorizonOuter,
      ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 :=
  Finset.sum_congr rfl (fun i hi =>
    centeredMeanEnergyRow_eq_rowActiveSupport (hstop i (Finset.mem_range.mp hi)))

/-! ## §17 — Chasles on the true positive support, with `hactive` DERIVED, not assumed
(mission §10, "instancie sans hypothèse externe") -/

/-- **`SHIFTED_ROW_CHASLES_ON_TRUE_POSITIVE_SUPPORT_PROVED`.** Specializes the already-general
`cellAffineState_shifted_chasles` with `q := rowActiveStart U i`, deriving its `hactive`
hypothesis entirely from `row_positive_support_interval` — the caller supplies no activity
hypothesis at all, only that `j` lies (weakly) inside the support with a strict right margin
(`j < rowActiveStop U i`, needed since `hactive` must hold up to and including `k = j`). -/
theorem cellAffineState_eq_initial_plus_active_increments
    {U : ℝ} {i j : ℕ}
    (hj1 : rowActiveStart U i ≤ j) (hj2 : j < rowActiveStop U i) :
    cellAffineState U i j
      = cellAffineState U i (rowActiveStart U i)
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) j, rowLocalIncrement U i k := by
  apply cellAffineState_shifted_chasles hj1
  intro k hk1 hk2
  have hkmem : k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) :=
    Finset.mem_Ico.mpr ⟨hk1, lt_of_le_of_lt hk2 hj2⟩
  exact (scaleSubBreak_weight_pos_iff_step_pos U i k).mp
    ((row_positive_support_interval U i k).mpr hkmem)

/-! ## §18 — obligation H: exact tail-mass telescoping on an arbitrary index range
(mission §0B.4 — free, unconditional, done first) -/

/-- **`TAIL_WEIGHT_TELESCOPED_EXACTLY`.** The inverse-mass weight telescopes exactly over any
`Finset.Ico q r` (`q ≤ r`), with no activity/positivity hypothesis anywhere — a direct
application of `sum_Ico_forward_difference` to `F(j) := -(1/scaleSubBreak U i j)`. Covers the
empty (`q = r`) and singleton (`r = q+1`) cases automatically. -/
theorem rowActiveTailWeight_telescopes (U : ℝ) (i : ℕ) {q r : ℕ} (hqr : q ≤ r) :
    ∑ j ∈ Finset.Ico q r, (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = 1 / scaleSubBreak U i q - 1 / scaleSubBreak U i r := by
  have h := sum_Ico_forward_difference (fun n => -(1 / scaleSubBreak U i n)) hqr
  have hcongr : ∀ n ∈ Finset.Ico q r,
      (-(1 / scaleSubBreak U i (n + 1)) - -(1 / scaleSubBreak U i n))
        = (1 / scaleSubBreak U i n - 1 / scaleSubBreak U i (n + 1)) := by
    intro n _; ring
  rw [Finset.sum_congr rfl hcongr] at h
  linarith [h]

/-- **Specialization to the true active support**: the total mass of the row's positive support
is exactly `1/scaleSubBreak U i (rowActiveStart U i) - 1/scaleSubBreak U i (rowActiveStop U i)` —
no estimate, the exact telescoped value, whatever the (possibly empty) support turns out to be. -/
theorem rowActiveSupport_totalTailWeight_eq (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = 1 / scaleSubBreak U i (rowActiveStart U i) - 1 / scaleSubBreak U i (rowActiveStop U i) := by
  rcases lt_or_ge (rowActiveStart U i) (rowActiveStop U i) with hlt' | hle'
  · exact rowActiveTailWeight_telescopes U i hlt'.le
  · -- degenerate case (`stop ≤ start`): every weight strictly between `stop` and `start` is
    -- also `0` (outside the support), so `1/s(stop) = 1/s(start)` by the same telescoping.
    have hzero : ∑ j ∈ Finset.Ico (rowActiveStop U i) (rowActiveStart U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < rowActiveStart U i := (Finset.mem_Ico.mp hj).2
      have hnotmem : j ∉ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) := by
        intro hmem; exact absurd (Finset.mem_Ico.mp hmem).1 (not_le.mpr hj')
      have hw0 : ¬ 0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
        rw [row_positive_support_interval]; exact hnotmem
      have hwnn : 0 ≤ (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le
          (lt_of_lt_of_le (Real.exp_pos U) (le_trans (windowBreak_ge U i) (le_max_left _ _)))
          (scaleSubBreak_step_nonneg U i j))
      exact le_antisymm (not_lt.mp hw0) hwnn
    have htel := rowActiveTailWeight_telescopes U i hle'
    rw [hzero] at htel
    rw [Finset.Ico_eq_empty_of_le hle']
    simp only [Finset.sum_empty]
    linarith [htel]

/-! ## §19 — obligation I, first half: the drift-energy cubic bound, constant `9/64`
(mission §0B.5 — already proved by the principal; ported and canonically renamed here) -/

/-! **Second-order logarithmic upper bound** `2 log r ≤ r - 1/r` for `r ≥ 1`. This is exactly
`two_mul_log_le_of_ge_one`, already compiled above (§5); no new content, restated only to keep
the local naming self-contained for what follows. -/

/-- **The `(a,b)`-form second-order bound**: `log b - log a - 1 + a/b ≤ (b-a)²/(2ab)`, obtained
from `two_mul_log_le_of_ge_one` at `r := b/a`. -/
theorem log_ratio_second_order_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a - 1 + a / b ≤ (b - a) ^ 2 / (2 * a * b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hr : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hlog : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
  have h := two_mul_log_le_of_ge_one hr
  rw [hlog] at h
  have hinv : 1 / (b / a) = a / b := by field_simp
  rw [hinv] at h
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos ha hb))
  have e4 : a * b * (b / a - a / b) = b ^ 2 - a ^ 2 := by field_simp
  rw [e4] at hmul
  have e5 : (Real.log b - Real.log a - 1 + a / b) * (2 * a * b)
      = a * b * (2 * (Real.log b - Real.log a)) - 2 * a * b + 2 * a ^ 2 := by
    field_simp
  rw [e5]
  nlinarith [hmul]

/-- **`CELL_STATE_DRIFT_WEIGHTED_ENERGY_PROVED`, constant `9/64`.** The weighted drift-energy
`cellStateDrift(a,b)²/w` is bounded by `(9/64)(b-a)³/a²`, unconditionally for `0 < a < b` — no
`b ≤ 2a` hypothesis required (better than the mission's originally-targeted 9/32, and holds on
the full domain, not merely the true cells with `b ≤ 2a`). -/
theorem cellStateDrift_sq_div_le_cubic {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    cellStateDrift a b ^ 2 / (1 / a - 1 / b) ≤ (9 / 64) * (b - a) ^ 3 / a ^ 2 := by
  have hb : 0 < b := lt_trans ha hab
  have hw : 0 < 1 / a - 1 / b := by
    have := one_div_lt_one_div_of_lt ha hab
    linarith
  have hL := log_ratio_second_order_upper ha hab.le
  have hLnn : 0 ≤ Real.log b - Real.log a - 1 + a / b := by
    have h1 : 1 - a / b ≤ Real.log (b / a) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < b / a by positivity)
      have hinv : (b / a)⁻¹ = a / b := by field_simp
      rw [hinv] at this; exact this
    rw [Real.log_div hb.ne' ha.ne'] at h1
    linarith
  have hdrift : cellStateDrift a b = (3 / 4) * (Real.log b - Real.log a - 1 + a / b) := by
    unfold cellStateDrift
    have : a * (1 / a - 1 / b) = 1 - a / b := by field_simp
    rw [this]; ring
  rw [hdrift, div_le_div_iff₀ hw (by positivity)]
  set L := Real.log b - Real.log a - 1 + a / b with hLdef
  have hsq : L ^ 2 ≤ ((b - a) ^ 2 / (2 * a * b)) ^ 2 :=
    sq_le_sq' (by nlinarith [hLnn, sq_nonneg (b - a)]) hL
  have hwval : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  rw [hwval]
  have key : ((3:ℝ) / 4 * L) ^ 2 * a ^ 2 ≤ 9 / 64 * (b - a) ^ 3 * ((b - a) / (a * b)) := by
    have h1 : ((3:ℝ) / 4 * L) ^ 2 * a ^ 2 = (9 / 16) * L ^ 2 * a ^ 2 := by ring
    rw [h1]
    have h2 : (9:ℝ) / 16 * L ^ 2 * a ^ 2
        ≤ 9 / 16 * ((b - a) ^ 2 / (2 * a * b)) ^ 2 * a ^ 2 := by
      nlinarith [hsq, sq_nonneg a]
    refine le_trans h2 ?_
    have hexp : (9:ℝ) / 16 * ((b - a) ^ 2 / (2 * a * b)) ^ 2 * a ^ 2
        = (9 / 64) * (b - a) ^ 4 / (a ^ 0 * b ^ 2) * (1 / 1) := by
      field_simp; ring
    rw [hexp]
    have hgoal : (9:ℝ) / 64 * (b - a) ^ 3 * ((b - a) / (a * b))
        = (9 / 64) * (b - a) ^ 4 / (a * b) := by field_simp
    rw [hgoal]
    simp only [pow_zero, one_mul, div_one, mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) 4)
      (mul_nonneg hb.le (sub_nonneg.mpr hab.le))]
  exact key

/-! ## §20 — obligation I, second half: the geometric-variance twin cubic bound
(mission §0B.6 — the principal's un-verified conjecture; verified here in Lean) -/

/-- Auxiliary function for the twin log-lower-bound: `log s - 2(s-1)/(s+1)`, rewritten in the
division-free-derivative form `log s - 2 + 4(s+1)⁻¹` (since `2(s-1)/(s+1) = 2 - 4/(s+1)`), whose
derivative is simply `s⁻¹ - 4(s+1)⁻²` — no quotient rule needed. -/
noncomputable def logLinFracAuxFn (s : ℝ) : ℝ := Real.log s - 2 + 4 * (s + 1)⁻¹

theorem logLinFracAuxFn_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logLinFracAuxFn (x⁻¹ - 4 * (x + 1)⁻¹ ^ 2) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hx1ne : (x + 1 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
  have h2 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have hg : HasDerivAt (fun t : ℝ => t + 1) (1:ℝ) x := by
    simpa using (hasDerivAt_id x).add_const (1:ℝ)
  have hf : HasDerivAt (fun u : ℝ => u⁻¹) (-((x + 1) ^ 2)⁻¹) (x + 1) := hasDerivAt_inv hx1ne
  have h3comp : HasDerivAt (fun t : ℝ => (t + 1)⁻¹) (-((x + 1) ^ 2)⁻¹ * 1) x := hf.comp x hg
  have h3 : HasDerivAt (fun t : ℝ => 4 * (t + 1)⁻¹) (4 * (-((x + 1) ^ 2)⁻¹ * 1)) x :=
    h3comp.const_mul 4
  have hsum := (h1.sub h2).add h3
  have heq : logLinFracAuxFn = (fun t : ℝ => Real.log t - 2 + 4 * (t + 1)⁻¹) := rfl
  have hval : x⁻¹ - 0 + 4 * (-((x + 1) ^ 2)⁻¹ * 1) = x⁻¹ - 4 * (x + 1)⁻¹ ^ 2 := by
    rw [inv_pow]; ring
  rw [heq, ← hval]
  exact hsum

theorem logLinFracAuxFn_deriv_nonneg {x : ℝ} (hx : 1 < x) :
    0 ≤ x⁻¹ - 4 * (x + 1)⁻¹ ^ 2 := by
  have hxpos : (0 : ℝ) < x := lt_trans one_pos hx
  have hx1pos : (0 : ℝ) < x + 1 := by linarith
  have expand : x⁻¹ - 4 * (x + 1)⁻¹ ^ 2 = ((x + 1) ^ 2 - 4 * x) / (x * (x + 1) ^ 2) := by
    rw [inv_pow]; field_simp
  rw [expand]
  have hnum : 0 ≤ (x + 1) ^ 2 - 4 * x := by nlinarith [sq_nonneg (x - 1)]
  have hden : 0 < x * (x + 1) ^ 2 := by positivity
  exact div_nonneg hnum hden.le

theorem logLinFracAuxFn_continuousOn : ContinuousOn logLinFracAuxFn (Set.Ici (1 : ℝ)) := by
  have hne : ∀ x ∈ Set.Ici (1 : ℝ), x ≠ 0 := fun x hx => by
    have hx1 : (1 : ℝ) ≤ x := hx; linarith
  have hne1 : ∀ x ∈ Set.Ici (1 : ℝ), x + 1 ≠ 0 := fun x hx => by
    have hx1 : (1 : ℝ) ≤ x := hx
    intro h; linarith
  unfold logLinFracAuxFn
  apply ContinuousOn.add
  · apply ContinuousOn.sub (Real.continuousOn_log.mono (fun x hx => hne x hx)) continuousOn_const
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx; exact hne1 x hx

/-- **Core real-analysis twin lemma**: `2(s-1)/(s+1) ≤ log s` for `s ≥ 1`, the log-lower bound
Mathlib does not provide (it only has `1 - 1/x ≤ log x`, a strictly weaker first-order estimate).
Proved via monotonicity of `logLinFracAuxFn` on `[1,∞)`, exactly paralleling
`two_mul_log_le_of_ge_one`. -/
theorem two_mul_ratio_sub_one_div_add_one_le_log {s : ℝ} (hs : 1 ≤ s) :
    2 * (s - 1) / (s + 1) ≤ Real.log s := by
  have hgmono : MonotoneOn logLinFracAuxFn (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) logLinFracAuxFn_continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : (0 : ℝ) < x := lt_trans one_pos hx
      exact (logLinFracAuxFn_hasDerivAt hxpos).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : (0 : ℝ) < x := lt_trans one_pos hx
      rw [(logLinFracAuxFn_hasDerivAt hxpos).deriv]
      exact logLinFracAuxFn_deriv_nonneg hx
  have h1 := hgmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simp only [logLinFracAuxFn, Real.log_one] at h1
  have hs1 : (0:ℝ) < s + 1 := by linarith
  have hval : (0:ℝ) - 2 + 4 * (1 + 1)⁻¹ = 0 := by norm_num
  rw [hval] at h1
  have hs1ne : (s + 1 : ℝ) ≠ 0 := hs1.ne'
  have hconv : 2 * (s - 1) / (s + 1) = 2 - 4 * (s + 1)⁻¹ := by
    field_simp
    ring
  linarith [h1, hconv]

/-- **`(a,b)`-form of the twin log-lower bound.** -/
theorem log_ratio_second_order_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (a + b) ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hr : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hlog : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
  have h := two_mul_ratio_sub_one_div_add_one_le_log hr
  rw [hlog] at h
  have hane : a ≠ 0 := ha.ne'
  have hconv : 2 * (b / a - 1) / (b / a + 1) = 2 * (b - a) / (a + b) := by
    field_simp; ring
  linarith [hconv ▸ h]

/-- **`GEOMETRIC_LOCAL_CUBIC_UPPER_BOUND_PROVED`, constant `9/64` — the exact symmetric twin of
`cellStateDrift_sq_div_le_cubic`**, confirming the principal's numerically-checked but
Lean-unverified conjecture (§0B.6). Unconditional for `0 < a < b`, same constant `9/64` as the
drift bound. The key polynomial fact making the constant match exactly is
`(a+b)^2 * (b-a)^2 - 4*a^2*(b-a)^2 = (b-a)^3 * (b + 3*a) ≥ 0`. -/
theorem geometricCellVariance_div_le_cubic {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    geometricCellVariance a b / (1 / a - 1 / b) ≤ (9 / 64) * (b - a) ^ 3 / a ^ 2 := by
  have hb : 0 < b := lt_trans ha hab
  have hw : 0 < 1 / a - 1 / b := by
    have := one_div_lt_one_div_of_lt ha hab
    linarith
  have hLlow := log_ratio_second_order_lower ha hab.le
  have hLlow_nn : 0 ≤ 2 * (b - a) / (a + b) := by positivity
  have hLsq : (2 * (b - a) / (a + b)) ^ 2 ≤ (Real.log b - Real.log a) ^ 2 :=
    sq_le_sq' (by nlinarith [hLlow_nn]) hLlow
  have hwval : (1:ℝ) / a - 1 / b = (b - a) / (a * b) := by field_simp
  unfold geometricCellVariance
  rw [div_le_iff₀ hw, hwval]
  have hab2pos : (0:ℝ) < a + b := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hLlowsq : ((2 * (b - a) / (a + b))) ^ 2 = 4 * (b - a) ^ 2 / (a + b) ^ 2 := by
    rw [div_pow]; ring
  have step1 :
      (9:ℝ) / 16 * ((b - a) / (a * b) * (b - a) - (Real.log b - Real.log a) ^ 2)
        ≤ 9 / 16 * ((b - a) / (a * b) * (b - a) - 4 * (b - a) ^ 2 / (a + b) ^ 2) := by
    rw [hLlowsq] at hLsq
    nlinarith [hLsq]
  have step2 :
      (9:ℝ) / 16 * ((b - a) / (a * b) * (b - a) - 4 * (b - a) ^ 2 / (a + b) ^ 2)
        ≤ 9 / 64 * (b - a) ^ 3 / a ^ 2 * ((b - a) / (a * b)) := by
    have expand :
        9 / 64 * (b - a) ^ 3 / a ^ 2 * ((b - a) / (a * b))
          - 9 / 16 * ((b - a) / (a * b) * (b - a) - 4 * (b - a) ^ 2 / (a + b) ^ 2)
          = 9 * (b - a) ^ 5 * (b + 3 * a) / (64 * a ^ 3 * b * (a + b) ^ 2) := by
      field_simp [ha.ne', hb.ne', hab2pos.ne']
      ring
    have hnum : 0 < 9 * (b - a) ^ 5 * (b + 3 * a) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hba 5)) (by linarith)
    have hden : 0 < 64 * a ^ 3 * b * (a + b) ^ 2 := by positivity
    have hfrac_nonneg :
        0 ≤ 9 * (b - a) ^ 5 * (b + 3 * a) / (64 * a ^ 3 * b * (a + b) ^ 2) :=
      div_nonneg hnum.le hden.le
    linarith [expand, hfrac_nonneg]
  calc (9:ℝ) / 16 * ((b - a) / (a * b) * (b - a) - (Real.log b - Real.log a) ^ 2)
      ≤ 9 / 16 * ((b - a) / (a * b) * (b - a) - 4 * (b - a) ^ 2 / (a + b) ^ 2) := step1
    _ ≤ 9 / 64 * (b - a) ^ 3 / a ^ 2 * ((b - a) / (a * b)) := step2

/-! **`GEOMETRIC_CUBIC_MOMENT_STATUS` (mission §0B.7, honest, non-closing): both cubic bounds
above convert the centered/geometric energy contributions into a third moment of prime gaps.**
With `X = exp U`, `a ≍ X`, `b - a ≤ 4·gap`, summing `(b-a)^3/a^2 ≍ X^{-2} Σ (4 gap)^3` over the
window `[X/4, X/2]`. The trivial bound (`gap ≤ 2X`) gives exponent `3` in `X`, insufficient for
subexponentiality. The literature route (Baker–Harman–Pintz `gap ≪ p^{0.525}` combined with
Heath-Brown `Σ gap² ≪ x^{23/18+ε}`) gives `Σ gap³ ≪ X^{1.80} ≪ X²`, which WOULD suffice — but
neither estimate is in Mathlib, and none is proved here. This is recorded as an explicit external
dependency, not a closure, per `CLAUDE.md` §B9 ("polynomial in N therefore subexponential in U"
is exactly the forbidden shortcut). `THIRD_GAP_MOMENT_EXPONENT_REQUIRED = 2` (in `X`),
`THIRD_GAP_MOMENT_EXPONENT_AVAILABLE_IN_MATHLIB = none` (no gap-moment estimate of any exponent
is present in Mathlib as of this session). -/

/-! ## §20 — obligation B4 steps 1-2: unconditional canonical-horizon bounds and global exact
recomposition (master §20.2). The route is exactly `Nat.sInf_le` applied to the witness already
present in `rowActiveStart_set_nonempty`/`rowActiveStopRaw_set_nonempty` (that witness IS
`canonicalTHorizon U`); no new inversion is constructed. The strong target holds, unweakened. -/

/-- **`rowActiveStart` is unconditionally bounded by the canonical horizon.** No hypothesis on
`U` or `i`. Direct `Nat.sInf_le` at the witness already used in `rowActiveStart_set_nonempty`. -/
theorem rowActiveStart_le_canonicalTHorizon (U : ℝ) (i : ℕ) :
    rowActiveStart U i ≤ canonicalTHorizon U := by
  apply Nat.sInf_le
  show windowBreak U i < 4 * (p (canonicalTHorizon U + 2) : ℝ)
  have hw := windowBreak_le_two U i
  have hwit : Real.exp U ≤ (p (canonicalTHorizon U + 2) : ℝ) := by
    have h1 := canonicalTHorizon_dominates U
    have h2 : (p (canonicalTHorizon U + 1) : ℝ) ≤ (p (canonicalTHorizon U + 2) : ℝ) := by
      exact_mod_cast p_strictMono.monotone
        (by omega : canonicalTHorizon U + 1 ≤ canonicalTHorizon U + 2)
    linarith
  have hexp := Real.exp_pos U
  linarith

/-- **`rowActiveStopRaw` is unconditionally bounded by the canonical horizon.** Same technique,
via the witness already used in `rowActiveStopRaw_set_nonempty`. -/
theorem rowActiveStopRaw_le_canonicalTHorizon (U : ℝ) (i : ℕ) :
    rowActiveStopRaw U i ≤ canonicalTHorizon U := by
  apply Nat.sInf_le
  show ¬ (4 * (p (canonicalTHorizon U + 1) : ℝ) < windowBreak U (i + 1))
  have hw := windowBreak_le_two U (i + 1)
  have h1 := canonicalTHorizon_dominates U
  push_neg
  linarith

/-- **`rowActiveStop` is unconditionally bounded by the canonical horizon.** `split_ifs` on the
gate (`rowActiveStop` is either `rowActiveStopRaw` or collapses to `rowActiveStart`); both
branches are covered by the two theorems above. -/
theorem rowActiveStop_le_canonicalTHorizon (U : ℝ) (i : ℕ) :
    rowActiveStop U i ≤ canonicalTHorizon U := by
  unfold rowActiveStop
  split_ifs with h
  · exact rowActiveStopRaw_le_canonicalTHorizon U i
  · exact rowActiveStart_le_canonicalTHorizon U i

/-- **Row-level exact-support recomposition, made unconditional at the canonical horizon**:
specializes `centeredMeanEnergyRow_eq_rowActiveSupport` with `Horizon := canonicalTHorizon U`,
discharging `hstop` entirely via `rowActiveStop_le_canonicalTHorizon`. No residual hypothesis. -/
theorem centeredMeanEnergyRow_eq_rowActiveSupport_canonical (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      =
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 :=
  centeredMeanEnergyRow_eq_rowActiveSupport (rowActiveStop_le_canonicalTHorizon U i)

/-- **Global exact-support recomposition, made unconditional at the canonical horizon**:
same specialization lifted over the outer row index via
`globalWeightedStateEnergy_eq_rowActiveSupport`. No residual hypothesis for any `HorizonOuter`. -/
theorem globalWeightedStateEnergy_eq_rowActiveSupport_canonical (U : ℝ) (HorizonOuter : ℕ) :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2)
      =
    ∑ i ∈ Finset.range HorizonOuter,
      ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2 :=
  globalWeightedStateEnergy_eq_rowActiveSupport
    (fun i _ => rowActiveStop_le_canonicalTHorizon U i)
end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.row_positive_support_interval
#print axioms RhGap.rowActiveStop_le_i_succ_of_nonempty
#print axioms RhGap.centeredMeanEnergyRow_eq_rowActiveSupport
#print axioms RhGap.globalWeightedStateEnergy_eq_rowActiveSupport
#print axioms RhGap.rowActiveTailWeight_telescopes
#print axioms RhGap.rowActiveSupport_totalTailWeight_eq
#print axioms RhGap.globalWeightedStateEnergy_eq_rowActiveSupport_canonical
