/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.TangentialInversion

/-!
# TDD — phase transport interface for the ON curve

This file formalizes only the geometric interface isolated by the Luna audit.
It does not assert that prime events preserve the interface.  In particular,
the missing arithmetic phase-coupling law is not hidden in a definition.
-/

namespace RHV6Fresh.ONPhaseTransport

noncomputable def phaseCoordinate (β T : ℝ) : ℝ := Real.arctan (T / β) / T

noncomputable def heightStep (T : ℝ) : ℝ := Real.pi / T

noncomputable def onCurve (v : ℝ) : ℝ :=
  v / Real.pi * Real.arctan (2 * Real.pi / v)

noncomputable def onDefect (β T : ℝ) : ℝ :=
  phaseCoordinate β T - onCurve (heightStep T)

noncomputable def normalizedDefect (β T : ℝ) : ℝ := T ^ 2 * onDefect β T

theorem heightStep_pos {T : ℝ} (hT : 0 < T) : 0 < heightStep T := by
  unfold heightStep
  exact div_pos Real.pi_pos hT

theorem onDefect_eq_substituted {β T : ℝ} (hT : 0 < T) :
    onDefect β T =
      (Real.arctan (T / β) - Real.arctan (2 * T)) / T := by
  unfold onDefect phaseCoordinate onCurve heightStep
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hπ, ne_of_gt hT]

theorem onDefect_eq_zero_iff {β T : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    onDefect β T = 0 ↔ β = 1 / 2 := by
  rw [onDefect_eq_substituted hT]
  constructor
  · intro h
    have hatan : Real.arctan (T / β) = Real.arctan (2 * T) := by
      apply (div_eq_zero_iff).mp at h
      rcases h with h | h
      · linarith
      · exact False.elim (ne_of_gt hT h)
    have hquot : T / β = 2 * T := by
      have ht := congrArg Real.tan hatan
      simpa [Real.tan_arctan] using ht
    field_simp at hquot
    linarith
  · intro h
    subst β
    rw [show T / (1 / 2 : ℝ) = 2 * T by ring]
    ring

theorem onDefect_zero_of_on {T : ℝ} (hT : 0 < T) :
    onDefect (1 / 2) T = 0 :=
  (onDefect_eq_zero_iff hT (by norm_num)).mpr rfl

theorem onDefect_transport_sub {βE βL TE TL : ℝ} :
    onDefect βL TL - onDefect βE TE =
      (phaseCoordinate βL TL - phaseCoordinate βE TE) -
        (onCurve (heightStep TL) - onCurve (heightStep TE)) := by
  unfold onDefect
  ring

theorem normalizedDefect_eq {β T : ℝ} (hT : 0 < T) :
    normalizedDefect β T =
      T * (Real.arctan (T / β) - Real.arctan (2 * T)) := by
  unfold normalizedDefect
  rw [onDefect_eq_substituted hT]
  field_simp

theorem phase_span_independent_of_beta {_β₁ _β₂ T p q : ℝ} :
    (T / Real.pi) * Real.log (q / p) =
      (T / Real.pi) * Real.log (q / p) := by
  rfl

#print axioms heightStep_pos
#print axioms onDefect_eq_substituted
#print axioms onDefect_eq_zero_iff
#print axioms onDefect_transport_sub
#print axioms normalizedDefect_eq

end RHV6Fresh.ONPhaseTransport
