/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.HardyCayley

namespace RhGap

/-!
# Round 14 — réduction arithmétique par différence d'échelle

Le défaut local à l'échelle quatre est

`D₄(x) = 3x/4 - (θ(x)-θ(x/4)) = Q(x)-Q(x/4)`.

Le fichier formalise les identités algébriques et la récurrence contractante
qui transportent une borne sur l'énergie de `D₄` vers l'énergie de `Q`.
La borne arithmétique asymptotique elle-même reste une obligation ouverte.
-/

/-- Reconstruction exacte de l'erreur cumulative depuis le défaut de masse
première sur `(x/4,x]` et l'erreur à l'échelle précédente. -/
theorem scale_four_discrepancy_reconstructs
    (x thetaX thetaQuarter : ℝ) :
    x - thetaX =
      (3 * x / 4 - (thetaX - thetaQuarter)) + (x / 4 - thetaQuarter) := by
  ring

/-- Inégalité scalaire qui produit le coefficient contractant `1/2` après
normalisation logarithmique et changement de variable `t=4s`. -/
theorem scale_four_square_contraction (d s : ℝ) :
    (d + s / 2) ^ 2 ≤ 2 * d ^ 2 + s ^ 2 / 2 := by
  nlinarith [sq_nonneg (d - s / 2)]

/-- Fermeture abstraite d'une récurrence énergétique contractante.

Si `E(n+1) ≤ 2 A(n+1) + E(n)/2`, si `A` est dominée par `C G`, et si
`G` est positive et croissante, alors `E` est dominée par `(B+4C)G`.
Cette forme est appliquée aux blocs multiplicatifs d'échelle quatre. -/
theorem contractive_energy_recurrence
    (E A G : ℕ → ℝ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hG0 : 1 ≤ G 0)
    (hGnonneg : ∀ n, 0 ≤ G n)
    (hGmono : Monotone G)
    (hE0 : E 0 ≤ B)
    (hA : ∀ n, A n ≤ C * G n)
    (hrec : ∀ n, E (n + 1) ≤ 2 * A (n + 1) + E n / 2) :
    ∀ n, E n ≤ (B + 4 * C) * G n := by
  intro n
  induction n with
  | zero =>
      have hBC : 0 ≤ B + 4 * C := by nlinarith
      calc
        E 0 ≤ B := hE0
        _ ≤ (B + 4 * C) * 1 := by nlinarith
        _ ≤ (B + 4 * C) * G 0 :=
          mul_le_mul_of_nonneg_left hG0 hBC
  | succ n ih =>
      have hBC : 0 ≤ B + 4 * C := by nlinarith
      have hGn : G n ≤ G (n + 1) := hGmono (Nat.le_succ n)
      have hEn : E n ≤ (B + 4 * C) * G (n + 1) :=
        le_trans ih (mul_le_mul_of_nonneg_left hGn hBC)
      have hA2 : 2 * A (n + 1) ≤ 2 * (C * G (n + 1)) := by
        nlinarith [hA (n + 1)]
      have hEhalf : E n / 2 ≤ ((B + 4 * C) * G (n + 1)) / 2 := by
        linarith
      have hBG : 0 ≤ B * G (n + 1) := mul_nonneg hB (hGnonneg (n + 1))
      calc
        E (n + 1) ≤ 2 * A (n + 1) + E n / 2 := hrec n
        _ ≤ 2 * (C * G (n + 1)) + ((B + 4 * C) * G (n + 1)) / 2 :=
          add_le_add hA2 hEhalf
        _ ≤ (B + 4 * C) * G (n + 1) := by
          nlinarith

/-- Un symbole multiplicatif de module strictement inférieur à un ne peut pas
annuler la différence d'échelle `1-z`.  Pour `z=4^{-ρ}`, l'hypothèse vient de
`0 < Re ρ`, car `|4^{-ρ}|=4^{-Re ρ}<1`. -/
theorem one_sub_ne_zero_of_norm_lt_one (z : ℂ) (hz : ‖z‖ < 1) :
    1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  subst z
  simpa using hz

end RhGap

#print axioms RhGap.scale_four_discrepancy_reconstructs
#print axioms RhGap.scale_four_square_contraction
#print axioms RhGap.contractive_energy_recurrence
#print axioms RhGap.one_sub_ne_zero_of_norm_lt_one
