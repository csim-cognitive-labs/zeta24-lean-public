/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.PsiZeroChannel

/-!
# RHV2 Fresh — M9a step 3: the right-continuous recovery, proved

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (§51), then
`docs/RHV2_STRATEGIE_LEAN.md` (V4 §I).

Master §51 splits M9a in two, precisely because the explicit formula produces the
*midpoint* function while `Chebyshev.psi` is the *right-continuous* step
function:

```text
M9a-1     psi_{Z,0} = psi_0            (midpoint convention)
M9a-2     psi_Z     = psi              (right-continuous recovery)
```

`Prime/ExplicitFormula/PsiZeroChannel.lean` defines both channels and states both
identities without assuming either.  **This module proves the second one from
the first**, so only the analytic identity M9a-1 remains open.

The proof is elementary once one notices that `Chebyshev.psi x` depends on `x`
only through `⌊x⌋₊`:

* `psi` is constant on `[x, ⌊x⌋₊ + 1)`;
* every point strictly between two consecutive integers has `psi` constant on a
  neighbourhood, so its left limit is its own value and `psi_0 = psi` there;
* a right neighbourhood of any `x >= 0` consists of such points, so
  `lim_{eps -> 0+} psi_0 (x + eps) = psi x`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Filter Topology Set

/-! ## 1. `Chebyshev.psi` is a floor-indexed step function -/

/-- `Chebyshev.psi` only sees the natural floor of its argument. -/
theorem thm_chebyshevPsi_of_floor_eq
    {rLeft rRight : ℝ} (hFloor : ⌊rLeft⌋₊ = ⌊rRight⌋₊) :
    Chebyshev.psi rLeft = Chebyshev.psi rRight := by
  unfold Chebyshev.psi
  rw [hFloor]

/-- Between `x` and the next integer, the floor does not move. -/
theorem thm_floor_eq_on_step
    {rBase rPoint : ℝ} (hBase : 0 ≤ rBase)
    (hLow : rBase ≤ rPoint) (hHigh : rPoint < (⌊rBase⌋₊ : ℝ) + 1) :
    ⌊rPoint⌋₊ = ⌊rBase⌋₊ := by
  have hPointNonneg : 0 ≤ rPoint := le_trans hBase hLow
  refine Nat.floor_eq_iff hPointNonneg |>.mpr ⟨?_, ?_⟩
  · exact le_trans (Nat.floor_le hBase) hLow
  · push_cast
    exact hHigh

/-- **`psi` is constant on each step.** -/
theorem thm_chebyshevPsi_constant_on_step
    {rBase rPoint : ℝ} (hBase : 0 ≤ rBase)
    (hLow : rBase ≤ rPoint) (hHigh : rPoint < (⌊rBase⌋₊ : ℝ) + 1) :
    Chebyshev.psi rPoint = Chebyshev.psi rBase :=
  thm_chebyshevPsi_of_floor_eq (thm_floor_eq_on_step hBase hLow hHigh)

/-! ## 2. Off the integers, the left limit of `psi` is its own value -/

/-- At a point strictly above its own floor, `psi` is constant on a left
neighbourhood, hence continuous from the left there. -/
theorem thm_chebyshevPsi_tendsto_nhdsLT
    {rPoint : ℝ} (hNonneg : 0 ≤ rPoint) (hStrict : (⌊rPoint⌋₊ : ℝ) < rPoint) :
    Tendsto Chebyshev.psi (𝓝[<] rPoint) (𝓝 (Chebyshev.psi rPoint)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hStrict] with rY hY
  have hFloorY : ⌊rY⌋₊ = ⌊rPoint⌋₊ := by
    have hYNonneg : 0 ≤ rY :=
      le_trans (Nat.cast_nonneg _) hY.1.le
    refine Nat.floor_eq_iff hYNonneg |>.mpr ⟨hY.1.le, ?_⟩
    push_cast
    have := Nat.lt_floor_add_one rPoint
    linarith [hY.2]
  exact (thm_chebyshevPsi_of_floor_eq hFloorY).symm

/-- Consequently the left limit used by the master's midpoint convention is the
value itself, off the integers. -/
theorem thm_chebyshevPsi_limUnder_nhdsLT
    {rPoint : ℝ} (hNonneg : 0 ≤ rPoint) (hStrict : (⌊rPoint⌋₊ : ℝ) < rPoint) :
    limUnder (𝓝[<] rPoint) Chebyshev.psi = Chebyshev.psi rPoint :=
  (thm_chebyshevPsi_tendsto_nhdsLT hNonneg hStrict).limUnder_eq

/-- **`psi_0 = psi` off the integers.**  The midpoint convention only differs
from the step function at the jumps, which sit at the prime powers. -/
theorem thm_psi0_eq_psi_off_integers
    {rPoint : ℝ} (hNonneg : 0 ≤ rPoint) (hStrict : (⌊rPoint⌋₊ : ℝ) < rPoint) :
    (1 / 2) * (Chebyshev.psi rPoint +
        limUnder (𝓝[<] rPoint) Chebyshev.psi) =
      Chebyshev.psi rPoint := by
  rw [thm_chebyshevPsi_limUnder_nhdsLT hNonneg hStrict]
  ring

/-! ## 3. The right-continuous recovery -/

/-- A punctured right neighbourhood of a nonnegative point consists of
non-integer points of the same step. -/
theorem thm_rightNeighbourhood_in_same_step
    {rBase : ℝ} (hNonneg : 0 ≤ rBase) :
    ∀ᶠ rY in 𝓝[>] rBase,
      Chebyshev.psi rY = Chebyshev.psi rBase ∧
        (⌊rY⌋₊ : ℝ) < rY ∧ 0 ≤ rY := by
  have hLt : rBase < (⌊rBase⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one rBase
  filter_upwards [Ioo_mem_nhdsGT hLt] with rY hY
  have hYNonneg : 0 ≤ rY := le_trans hNonneg hY.1.le
  have hFloorY : ⌊rY⌋₊ = ⌊rBase⌋₊ :=
    thm_floor_eq_on_step hNonneg hY.1.le hY.2
  refine ⟨thm_chebyshevPsi_constant_on_step hNonneg hY.1.le hY.2, ?_, hYNonneg⟩
  rw [hFloorY]
  exact lt_of_le_of_lt (Nat.floor_le hNonneg) hY.1

/-- **`Chebyshev.psi` is right-continuous.**  This is what makes the master's
`psi_0(x) = (psi(x-0) + psi(x+0))/2` equal to `(psi(x-0) + psi(x))/2`, i.e. what
justifies the exact form of `PM9aMidpointIdentity`. -/
theorem thm_chebyshevPsi_rightContinuous
    {rPoint : ℝ} (hNonneg : 0 ≤ rPoint) :
    Tendsto Chebyshev.psi (𝓝[>] rPoint) (𝓝 (Chebyshev.psi rPoint)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [thm_rightNeighbourhood_in_same_step hNonneg] with rY hY
  exact hY.1.symm

/-- **M9a-2 from M9a-1.**  Once the explicit formula has produced the midpoint
identity, the right-continuous channel of master §51 is exactly
`Chebyshev.psi`.

This closes the second of the two master identities; only the analytic
identity M9a-1 remains. -/
theorem thm_M9a_rightContinuousRecovery
    (hMidpoint : PM9aMidpointIdentity) :
    PM9aChannelIdentityOnDomain := by
  intro rArgument hGt
  have hNonneg : (0 : ℝ) ≤ rArgument := by linarith
  have hTendsto :
      Tendsto rPsiZeroMidpointChannel (𝓝[>] rArgument)
        (𝓝 (Chebyshev.psi rArgument)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [thm_rightNeighbourhood_in_same_step hNonneg,
      self_mem_nhdsWithin] with rY hY hYGt
    have hYOne : 1 < rY := lt_trans hGt hYGt
    rw [hMidpoint rY hYOne, thm_psi0_eq_psi_off_integers hY.2.2 hY.2.1, hY.1]
  rw [rPsiZeroChannel, if_pos hGt]
  exact hTendsto.limUnder_eq

/-- **M9a-1 gives the total channel identity** consumed by the M9b functor. -/
theorem thm_M9a_total_of_midpoint
    (hMidpoint : PM9aMidpointIdentity) :
    PM9aChannelIdentity :=
  thm_M9a_total_of_domain (thm_M9a_rightContinuousRecovery hMidpoint)

/-- **M9a-1 already reconstructs the whole canonical prime history.**  The only
remaining input of the entire M9 block is therefore the analytic midpoint
explicit formula. -/
theorem thm_M9_from_midpointIdentity
    (hMidpoint : PM9aMidpointIdentity) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  thm_M9a_M9b_composition (thm_M9a_total_of_midpoint hMidpoint)

/-! Surface audit. -/

#check thm_chebyshevPsi_constant_on_step
#check thm_chebyshevPsi_limUnder_nhdsLT
#check thm_psi0_eq_psi_off_integers
#check thm_M9a_rightContinuousRecovery
#check thm_M9a_total_of_midpoint
#check thm_M9_from_midpointIdentity

end RHV2Fresh
