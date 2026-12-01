/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2TrueContacts

/-!
# RHV2 canonical prime cell (S27--S42)

The cell and its start rank are defined before von Mangoldt.  S29 is intentionally not stated as
a theorem here: the repository currently has no derivation of exact local count three for this
contact-derived cell.
-/

noncomputable section

namespace RiemannHypothesisProof

namespace CanonicalContactCell

def left (rho : TrueNontrivialZero) : ℝ := (CanonicalContactCell rho).1
def right (rho : TrueNontrivialZero) : ℝ := (CanonicalContactCell rho).2
def interval (rho : TrueNontrivialZero) : Set ℝ := Set.Ioo (left rho) (right rho)

theorem endpoint_convention_sound (rho : TrueNontrivialZero) : left rho < right rho := by
  exact trueContacts_ordered rho

/-- Internal metric readout requested by the contact geometry.  It is deliberately private:
S32 forbids using a midpoint (or any metric selector) as the public event axis or pivot. -/
private def metricMidpointReadout (rho : TrueNontrivialZero) : ℝ :=
  (left rho + right rho) / 2

private theorem metricMidpointReadout_strictly_inside (rho : TrueNontrivialZero) :
    left rho < metricMidpointReadout rho ∧ metricMidpointReadout rho < right rho := by
  have h := endpoint_convention_sound rho
  constructor <;> simp only [metricMidpointReadout] <;> linarith

theorem left_ge_two (rho : TrueNontrivialZero) : 2 ≤ left rho :=
  trueContacts_left_ge_two rho

private theorem metricMidpointReadout_ge_two (rho : TrueNontrivialZero) :
    2 ≤ metricMidpointReadout rho :=
  le_trans (left_ge_two rho) (metricMidpointReadout_strictly_inside rho).1.le

theorem right_ge_two (rho : TrueNontrivialZero) : 2 ≤ right rho :=
  trueContacts_right_ge_two rho

/-- The endpoint von-Mangoldt prime-count readings requested by the V2 geometry. -/
noncomputable def leftPrimeCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (left rho)

private noncomputable def midpointPrimeCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (metricMidpointReadout rho)

noncomputable def rightPrimeCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (right rho)

theorem vonMangoldt_left_count_lock (rho : TrueNontrivialZero) :
    leftPrimeCountFromZeros rho = RhGap.piReal (left rho) :=
  RhGap.zerosPrimeCountReal_eq_piReal (left_ge_two rho)

private theorem vonMangoldt_midpoint_count_lock (rho : TrueNontrivialZero) :
    midpointPrimeCountFromZeros rho = RhGap.piReal (metricMidpointReadout rho) :=
  RhGap.zerosPrimeCountReal_eq_piReal (metricMidpointReadout_ge_two rho)

theorem vonMangoldt_right_count_lock (rho : TrueNontrivialZero) :
    rightPrimeCountFromZeros rho = RhGap.piReal (right rho) :=
  RhGap.zerosPrimeCountReal_eq_piReal (right_ge_two rho)

noncomputable def localPrimeCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  rightPrimeCountFromZeros rho - leftPrimeCountFromZeros rho

noncomputable def localPrimeCountArithmetic (rho : TrueNontrivialZero) : ℝ :=
  RhGap.piReal (right rho) - RhGap.piReal (left rho)

theorem vonMangoldt_local_count_lock (rho : TrueNontrivialZero) :
    localPrimeCountFromZeros rho = localPrimeCountArithmetic rho := by
  rw [localPrimeCountFromZeros, localPrimeCountArithmetic,
    vonMangoldt_left_count_lock, vonMangoldt_right_count_lock]

theorem localPrimeCount_eq_three_iff_right_eq_left_add_three
    (rho : TrueNontrivialZero) :
    localPrimeCountArithmetic rho = 3 ↔
      RhGap.piReal (right rho) = RhGap.piReal (left rho) + 3 := by
  unfold localPrimeCountArithmetic
  constructor <;> intro h <;> linarith

/-- S39: computed from the left border; it is not stored in the cell. -/
noncomputable def startRank (rho : TrueNontrivialZero) : ℕ :=
  ⌊RhGap.piReal (left rho)⌋₊

@[simp] theorem startRank_eq_floor_piReal_left (rho : TrueNontrivialZero) :
    startRank rho = ⌊RhGap.piReal (left rho)⌋₊ := rfl

theorem left_zero_count_floor_eq_startRank (rho : TrueNontrivialZero) :
    ⌊leftPrimeCountFromZeros rho⌋₊ = startRank rho := by
  rw [vonMangoldt_left_count_lock]
  rfl

end CanonicalContactCell

end RiemannHypothesisProof
