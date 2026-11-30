/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2ZeroIdentity
import RiemannHypothesisProof.HarmonicTower
import RhGapCriterion.ScientificRebuild20260829.TrueContactCenterPrimeEvent

/-!
# RHV2 canonical true contacts (S13--S28, contact part)

The historical tangent parametrisation is hidden behind a member-computed address.  It is the
first nonnegative tangent address whose closed-form lower bound reaches the von-Mangoldt region
`x ≥ 2`; it is not selected by inspecting primes.  The stage is canonically one.
-/

noncomputable section

namespace RiemannHypothesisProof

/-- Closed-form threshold for entering the arithmetic counting region. -/
private noncomputable def canonicalContactThreshold (rho : TrueNontrivialZero) : ℝ :=
  (Gamma rho * Real.log 2 -
      RhGap.tangentPhase (Beta rho) (Gamma rho)) / Real.pi

/-- Least natural tangent address above the closed-form threshold. -/
private noncomputable def canonicalContactAddressNat (rho : TrueNontrivialZero) : ℕ :=
  ⌈max 0 (canonicalContactThreshold rho)⌉₊

private noncomputable def canonicalContactAddress (rho : TrueNontrivialZero) : ℤ :=
  canonicalContactAddressNat rho

/-- The canonical Tower realization used by V2.  Its address is computed from the member before
any prime-counting operation. -/
noncomputable def CanonicalHarmonicTower (rho : TrueNontrivialZero) :
    HarmonicTower (rho : ℂ) := by
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  refine {
    contacts :=
      (RhGap.trueZeroTangentContact z (canonicalContactAddress rho),
        RhGap.trueZeroTangentStageRight z (canonicalContactAddress rho) 1)
    stage := 1
    stage_pos := by norm_num
    width_law := ?_
    tangent_law := ?_
  }
  · simpa [z, Gamma, RhGap.trueZeroTangentContact,
      RhGap.trueZeroTangentStageRight] using
      (RhGap.e44Delta_tangentStage
        (beta := (rho : ℂ).re) (gamma := (rho : ℂ).im)
        (ne_of_gt rho.gamma_pos) (canonicalContactAddress rho) 1)
  · change RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact z (canonicalContactAddress rho))
      (RhGap.trueZeroTangentStageRight z (canonicalContactAddress rho) 1)
      1 (BetaForZero (rho : ℂ))
    simpa [z, Beta, Gamma] using
      (RhGap.trueZero_tangentStage_satisfies_corrected_E44
        z rho.gamma_pos (m := 1) (by norm_num) (canonicalContactAddress rho))

/-- The canonical two-contact reading of the same positive-height member. -/
noncomputable def CanonicalTrueContacts (rho : TrueNontrivialZero) : ℝ × ℝ :=
  (CanonicalHarmonicTower rho).contacts

def CanonicalTrueContactList (rho : TrueNontrivialZero) : List ℝ :=
  [(CanonicalTrueContacts rho).1, (CanonicalTrueContacts rho).2]

@[simp] theorem trueContacts_exactly_two (rho : TrueNontrivialZero) :
    (CanonicalTrueContactList rho).length = 2 := rfl

theorem trueContacts_ordered (rho : TrueNontrivialZero) :
    (CanonicalTrueContacts rho).1 < (CanonicalTrueContacts rho).2 := by
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  simpa [CanonicalTrueContacts, CanonicalHarmonicTower, z] using
    (RhGap.ScientificRebuild20260829.contact_lt_stageRight z rho.gamma_pos
      (m := 1) (by norm_num) (canonicalContactAddress rho))

/-- The computed address places the left contact in the von-Mangoldt counting region. -/
theorem trueContacts_left_ge_two (rho : TrueNontrivialZero) :
    2 ≤ (CanonicalTrueContacts rho).1 := by
  let t : ℝ := canonicalContactThreshold rho
  let n : ℕ := canonicalContactAddressNat rho
  have hmax : max 0 t ≤ (n : ℝ) := by
    exact Nat.le_ceil _
  have htn : t ≤ (n : ℝ) := le_trans (le_max_right 0 t) hmax
  have hscaled :
      Gamma rho * Real.log 2 - RhGap.tangentPhase (Beta rho) (Gamma rho)
        ≤ (n : ℝ) * Real.pi := by
    have := (div_le_iff₀ Real.pi_pos).mp htn
    simpa [t, canonicalContactThreshold, mul_comm] using this
  have hexponent :
      Real.log 2 ≤
        (RhGap.tangentPhase (Beta rho) (Gamma rho) + (n : ℝ) * Real.pi) /
          Gamma rho := by
    have hgamma : 0 < Gamma rho := rho.gamma_pos
    apply (le_div_iff₀ hgamma).2
    linarith
  rw [show (2 : ℝ) = Real.exp (Real.log 2) by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  apply Real.exp_le_exp.mpr
  simpa [CanonicalTrueContacts, CanonicalHarmonicTower,
    RhGap.trueZeroTangentContact, RhGap.tangentContact,
    canonicalContactAddress, n, Beta, Gamma] using hexponent

theorem trueContacts_right_ge_two (rho : TrueNontrivialZero) :
    2 ≤ (CanonicalTrueContacts rho).2 :=
  le_trans (trueContacts_left_ge_two rho) (trueContacts_ordered rho).le

theorem trueContacts_recover_gamma (rho : TrueNontrivialZero) :
    GammaFromContacts (CanonicalTrueContacts rho) 1 = Gamma rho := by
  simpa [CanonicalTrueContacts, Gamma, CanonicalHarmonicTower] using
    (CanonicalHarmonicTower rho).recoversGamma rho.isTrue

theorem trueContacts_recover_beta (rho : TrueNontrivialZero) :
    BetaFromContacts (CanonicalTrueContacts rho) 1 = Beta rho := by
  simpa [CanonicalTrueContacts, Beta, CanonicalHarmonicTower] using
    (CanonicalHarmonicTower rho).recoversBeta rho.isTrue

theorem trueContacts_recover_member (rho : TrueNontrivialZero) :
    ZeroFromContacts (CanonicalTrueContacts rho) 1 = (rho : ℂ) := by
  simpa [CanonicalTrueContacts, CanonicalHarmonicTower] using
    (CanonicalHarmonicTower rho).recoversZeroIdentity rho.isTrue

theorem trueContacts_member_injective : Function.Injective CanonicalTrueContacts := by
  intro rho sigma h
  apply no_member_substitution
  calc
    (rho : ℂ) = ZeroFromContacts (CanonicalTrueContacts rho) 1 :=
      (trueContacts_recover_member rho).symm
    _ = ZeroFromContacts (CanonicalTrueContacts sigma) 1 := by rw [h]
    _ = (sigma : ℂ) := trueContacts_recover_member sigma

theorem sameHeight_distinctBeta_contacts_ne
    (rho sigma : TrueNontrivialZero) (_hgamma : Gamma rho = Gamma sigma)
    (hbeta : Beta rho ≠ Beta sigma) :
    CanonicalTrueContacts rho ≠ CanonicalTrueContacts sigma := by
  intro h
  apply hbeta
  rw [← trueContacts_recover_beta rho, ← trueContacts_recover_beta sigma, h]

theorem sameHeight_not_contact_identity
    (rho sigma : TrueNontrivialZero) (hgamma : Gamma rho = Gamma sigma)
    (hbeta : Beta rho ≠ Beta sigma) :
    CanonicalTrueContacts rho ≠ CanonicalTrueContacts sigma :=
  sameHeight_distinctBeta_contacts_ne rho sigma hgamma hbeta

theorem tower_preserves_member (rho : TrueNontrivialZero) :
    ZeroFromContacts (CanonicalTrueContacts rho) 1 = (rho : ℂ) :=
  trueContacts_recover_member rho

theorem tower_preserves_gamma (rho : TrueNontrivialZero) :
    GammaFromContacts (CanonicalTrueContacts rho) 1 = Gamma rho :=
  trueContacts_recover_gamma rho

theorem tower_preserves_beta (rho : TrueNontrivialZero) :
    BetaFromContacts (CanonicalTrueContacts rho) 1 = Beta rho :=
  trueContacts_recover_beta rho

theorem tower_preserves_off_distinction (rho : TrueNontrivialZero)
    (hoff : Beta rho ≠ 1 / 2) :
    CanonicalTrueContacts rho ≠
      CanonicalTrueContacts (functionalMirror_trueNontrivialZero rho) := by
  apply sameHeight_distinctBeta_contacts_ne
  · exact functionalMirror_trueNontrivialZero_gamma rho |>.symm
  · intro h
    apply hoff
    rw [functionalMirror_trueNontrivialZero_beta] at h
    linarith

theorem tower_no_recentering (rho : TrueNontrivialZero)
    (hoff : Beta rho ≠ 1 / 2) :
    BetaFromContacts (CanonicalTrueContacts rho) 1 ≠ 1 / 2 := by
  simpa [trueContacts_recover_beta] using hoff

/-- The algebraic cell contains only its two contact-derived real borders. -/
noncomputable def CanonicalContactCell (rho : TrueNontrivialZero) : ℝ × ℝ :=
  CanonicalTrueContacts rho

theorem trueContactCell_unique (rho : TrueNontrivialZero) :
    CanonicalContactCell rho = CanonicalTrueContacts rho := rfl

end RiemannHypothesisProof
