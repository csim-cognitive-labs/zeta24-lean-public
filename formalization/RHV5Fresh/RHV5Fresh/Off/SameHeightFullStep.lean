/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.MirrorFullStep

/-!
# RHV4 — obstruction analytique générale à même hauteur

Le calcul miroir est un cas particulier d'un fait plus général : à hauteur
positive commune, deux positions radiales positives distinctes ne peuvent pas
être séparées par exactement un pas logarithmique complet `pi/T`, quelles que
soient leurs adresses entières.

Cette couche ne contient aucun premier, rang, événement ou hypothèse RH. Elle
sera utilisable sur tout vrai passage de même hauteur produit depuis une
configuration OFF, sans exiger que les deux extrémités du passage extrait soient
littéralement le couple miroir initial.
-/

namespace RHV5Fresh

/-- Un déplacement inter-Tours de taille exactement `pi/T` à hauteur commune
force l'égalité des positions radiales. -/
theorem thm_sameHeightShift_eq_fullStep_implies_beta_eq
    {beta₁ beta₂ T : ℝ}
    (hbeta₁ : 0 < beta₁)
    (hbeta₂ : 0 < beta₂)
    (hT : 0 < T)
    (k₁ k₂ : ℤ)
    (hStep :
      (towerPhase beta₂ T - towerPhase beta₁ T +
        (((k₂ - k₁ : ℤ) : ℝ) * Real.pi)) / T =
          Real.pi / T) :
    beta₂ = beta₁ := by
  have hPhase₁Pos : 0 < towerPhase beta₁ T :=
    thm_towerPhase_positive hbeta₁ hT
  have hPhase₂Pos : 0 < towerPhase beta₂ T :=
    thm_towerPhase_positive hbeta₂ hT
  have hPhase₁Lt : towerPhase beta₁ T < Real.pi / 2 :=
    thm_towerPhase_lt_piDivTwo beta₁ T
  have hPhase₂Lt : towerPhase beta₂ T < Real.pi / 2 :=
    thm_towerPhase_lt_piDivTwo beta₂ T
  have hStepNumerator :
      towerPhase beta₂ T - towerPhase beta₁ T +
          (((k₂ - k₁ : ℤ) : ℝ) * Real.pi) = Real.pi :=
    (div_left_inj' hT.ne').mp hStep
  have hCastLower : (0 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by
    nlinarith [Real.pi_pos]
  have hCastUpper : ((k₂ - k₁ : ℤ) : ℝ) < 2 := by
    nlinarith [Real.pi_pos]
  have hIntLower : (0 : ℤ) < k₂ - k₁ := by
    exact_mod_cast hCastLower
  have hIntUpper : k₂ - k₁ < (2 : ℤ) := by
    exact_mod_cast hCastUpper
  have hAddress : k₂ - k₁ = 1 := by omega
  have hPhaseEq : towerPhase beta₂ T = towerPhase beta₁ T := by
    rw [hAddress] at hStepNumerator
    norm_num at hStepNumerator
    linarith
  have hRatioEq : T / beta₂ = T / beta₁ :=
    Real.arctan_inj.mp hPhaseEq
  have hCross : T * beta₁ = T * beta₂ :=
    (div_eq_div_iff hbeta₂.ne' hbeta₁.ne').mp hRatioEq
  exact (mul_left_cancel₀ hT.ne' hCross).symm

/-- Contraposée directement exploitable : positions radiales distinctes à même
hauteur impliquent que le déplacement réel n'est pas un pas complet. -/
theorem thm_sameHeightDistinctBeta_shift_ne_fullStep
    {beta₁ beta₂ T : ℝ}
    (hbeta₁ : 0 < beta₁)
    (hbeta₂ : 0 < beta₂)
    (hT : 0 < T)
    (hbetaNe : beta₂ ≠ beta₁)
    (k₁ k₂ : ℤ) :
    (towerPhase beta₂ T - towerPhase beta₁ T +
        (((k₂ - k₁ : ℤ) : ℝ) * Real.pi)) / T ≠
      Real.pi / T := by
  intro hStep
  exact hbetaNe
    (thm_sameHeightShift_eq_fullStep_implies_beta_eq
      hbeta₁ hbeta₂ hT k₁ k₂ hStep)

end RHV5Fresh
