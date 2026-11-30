/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26EQCoboundaryLocalUniform

/-!
# Round 26-ER — réduction explicite du canal cross

Ce module réduit la série de Dirichlet du canal cross grammatical
`grammarCrossPrimeDirichlet` à une correction initiale explicite (entière) plus
`1/2` de la queue globale moins `1/2` de la corrélation de caractère adjacente
(Round26B4GrammarSpectralSectors), puis exhibe la quantité arithmétique exacte
(le comptage de changements d'état mod 6) qui porte l'unique mécanisme de
continuation actuellement disponible dans le dépôt (bornes triviales
Abel-compatibles, valables seulement sur `Re s > 1`).

Aucune hypothèse `Re rho = 1/2`, `RiemannHypothesis`, `orientedFidelitySurface`,
normalité ou bornitude n'est utilisée. Aucune continuation méromorphe n'est
supposée : `crossInitialCorrection` est prouvée entière par un calcul direct,
et R4 se limite à des bornes triviales explicitement signalées comme
insuffisantes pour Abel au-delà de `Re s > 1`.
-/

open Finset BigOperators

namespace RhGap

/-! ## R1 — correction initiale finie, EXPLICITE -/

/-- Correction initiale EXACTE du canal cross : les deux transitions `2→3` et `3→5`,
hors du régime `p n % 6 ∈ {1,5}`. Les deux coefficients valent exactement `1`. -/
noncomputable def crossInitialCorrection (s : ℂ) : ℂ :=
  primeDirichletWeight s 0 + primeDirichletWeight s 1

theorem crossCoeff_zero : grammarCrossV2 (p 0 % 6) (p 1 % 6) = 1 := by
  rw [p_zero, p_one]; unfold grammarCrossV2; norm_num

theorem crossCoeff_one : grammarCrossV2 (p 1 % 6) (p 2 % 6) = 1 := by
  rw [p_one, p_two]; unfold grammarCrossV2; norm_num

theorem crossInitialCorrection_eq_explicit (s : ℂ) :
    crossInitialCorrection s
      = (Real.log 2 : ℂ) * (2 : ℂ) ^ (-s) + (Real.log 3 : ℂ) * (3 : ℂ) ^ (-s) := by
  unfold crossInitialCorrection primeDirichletWeight
  rw [p_zero, p_one]
  norm_num

/-- La correction initiale est ENTIÈRE (elle ne peut donc porter aucun pôle). -/
theorem crossInitialCorrection_differentiable :
    Differentiable ℂ crossInitialCorrection := by
  rw [show crossInitialCorrection
      = fun s => (Real.log 2 : ℂ) * (2 : ℂ) ^ (-s) + (Real.log 3 : ℂ) * (3 : ℂ) ^ (-s)
      from funext crossInitialCorrection_eq_explicit]
  apply Differentiable.add
  · apply Differentiable.const_mul
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact differentiable_id.neg.const_cpow (Or.inl h2)
  · apply Differentiable.const_mul
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    exact differentiable_id.neg.const_cpow (Or.inl h3)

/-! ## R2 — série cross COMPLÈTE = correction initiale + tail -/

theorem grammarCrossPrimeDirichlet_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ) * primeDirichletWeight s n) := by
  have htail := grammarCrossPrimeDirichletTail_summable_re_gt_one (s := s) hs
  have hshift :=
    (summable_nat_add_iff
      (f := fun n : ℕ =>
        ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ) * primeDirichletWeight s n) 2).mp
  apply hshift
  simpa using htail

theorem grammarCrossPrimeDirichlet_eq_initial_add_tail {s : ℂ} (hs : 1 < s.re) :
    grammarCrossPrimeDirichlet s
      = crossInitialCorrection s + grammarCrossPrimeDirichletTail s := by
  have hsum := grammarCrossPrimeDirichlet_summable_re_gt_one (s := s) hs
  unfold grammarCrossPrimeDirichlet crossInitialCorrection grammarCrossPrimeDirichletTail
  rw [← hsum.sum_add_tsum_nat_add 2]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ((grammarCrossV2 (p 0 % 6) (p 1 % 6) : ℝ) : ℂ) * primeDirichletWeight s 0
      = primeDirichletWeight s 0 := by
    rw [crossCoeff_zero]; norm_num
  have h1 : ((grammarCrossV2 (p 1 % 6) (p 2 % 6) : ℝ) : ℂ) * primeDirichletWeight s 1
      = primeDirichletWeight s 1 := by
    rw [crossCoeff_one]; norm_num
  rw [h0, h1]

/-! ## R3 — réduction complète de la série cross -/

theorem grammarCrossPrimeDirichlet_eq_initial_add_half_global_sub_half_correlation
    {s : ℂ} (hs : 1 < s.re) :
    grammarCrossPrimeDirichlet s
      = crossInitialCorrection s
        + (1 / 2 : ℂ) * globalPrimeDirichletTail s
        - (1 / 2 : ℂ) * consecutivePrimeCharacterCorrelationDirichlet s := by
  rw [grammarCrossPrimeDirichlet_eq_initial_add_tail hs,
    grammarCrossPrimeDirichletTail_eq_global_tail_sub_character_correlation_re_gt_one hs]
  ring

/-! ## R4 — le verrou réduit à une quantité ARITHMÉTIQUE explicite -/

/-- Somme partielle des coefficients du canal d'autocorrélation adjacente. -/
noncomputable def adjacentChi3CoeffSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3)

/-- Nombre de changements d'état mod 6 parmi les `N` premières transitions du régime. -/
noncomputable def crossCoeffSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℤ) : ℝ)

/-- IDENTITÉ EXACTE : l'autocorrélation adjacente EST le comptage des changements d'état. -/
theorem adjacentChi3CoeffSum_eq_sub_two_mul_crossCoeffSum (N : ℕ) :
    adjacentChi3CoeffSum N = (N : ℝ) - 2 * crossCoeffSum N := by
  unfold adjacentChi3CoeffSum crossCoeffSum
  have hterm : ∀ n ∈ Finset.range N,
      grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3)
        = 1 - 2 * ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℤ) : ℝ) := by
    intro n _
    have hs := prime_mod6_state (show 2 ≤ n + 2 by omega)
    have ht := prime_mod6_state (show 2 ≤ n + 3 by omega)
    rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.mul_sum]
  simp

theorem crossCoeffSum_nonneg (N : ℕ) : 0 ≤ crossCoeffSum N := by
  unfold crossCoeffSum
  apply Finset.sum_nonneg
  intro n _
  unfold grammarCrossV2
  split <;> norm_num

theorem crossCoeffSum_le (N : ℕ) : crossCoeffSum N ≤ (N : ℝ) := by
  unfold crossCoeffSum
  calc ∑ n ∈ Finset.range N, ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℤ) : ℝ)
      ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        unfold grammarCrossV2
        split <;> norm_num
    _ = (N : ℝ) := by rw [Finset.sum_const]; simp

theorem abs_adjacentChi3CoeffSum_le (N : ℕ) : |adjacentChi3CoeffSum N| ≤ (N : ℝ) := by
  rw [adjacentChi3CoeffSum_eq_sub_two_mul_crossCoeffSum]
  have h1 := crossCoeffSum_nonneg N
  have h2 := crossCoeffSum_le N
  rw [abs_le]
  constructor <;> linarith

/-! ## R5 — le décalage d'indice est un cobord (niveau coefficient ET niveau série) -/

/-- Identité de décalage : ELLE NE REQUIERT AUCUNE HYPOTHÈSE sur `n`. -/
theorem grammarPrimeStateChi3_succ_eq_sub_two_mul_coboundary (n : ℕ) :
    grammarPrimeStateChi3 (n + 1)
      = grammarPrimeStateChi3 n
        - 2 * ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
                - (grammarPotentialV2 (p n % 6) : ℝ)) := by
  unfold grammarPrimeStateChi3
  ring

/-- Canal chi3 ALIGNÉ : `chi3(p_n)` au poids d'indice `n`. -/
noncomputable def alignedChi3PrimeDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)

/-- Canal chi3 DÉCALÉ : `chi3(p_{n+1})` au poids d'indice `n`. -/
noncomputable def shiftedChi3PrimeDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)

theorem alignedChi3PrimeDirichletTail_summable_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)) := by
  have hnorm : Summable (fun n : ℕ => ‖primeDirichletWeight s n‖) :=
    (primeDirichletWeight_summable_re_gt_one hs).norm
  have hshift : Summable (fun n : ℕ => ‖primeDirichletWeight s (n + 2)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖primeDirichletWeight s n‖) 2).mpr hnorm
  refine Summable.of_norm_bounded_eventually_nat hshift ?_
  filter_upwards [] with n
  have hcoeff : ‖((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, grammarPrimeStateChi3_abs (n := n + 2) (by omega)]
  rw [norm_mul, hcoeff, one_mul]

theorem shiftedChi3PrimeDirichletTail_summable_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)) := by
  have hnorm : Summable (fun n : ℕ => ‖primeDirichletWeight s n‖) :=
    (primeDirichletWeight_summable_re_gt_one hs).norm
  have hshift : Summable (fun n : ℕ => ‖primeDirichletWeight s (n + 2)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖primeDirichletWeight s n‖) 2).mpr hnorm
  refine Summable.of_norm_bounded_eventually_nat hshift ?_
  filter_upwards [] with n
  have hcoeff : ‖((grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, grammarPrimeStateChi3_abs (n := n + 3) (by omega)]
  rw [norm_mul, hcoeff, one_mul]

/-- LE CANAL DÉCALÉ EST LE CANAL ALIGNÉ MOINS DEUX FOIS LE COBORD. -/
theorem shiftedChi3PrimeDirichletTail_eq_aligned_sub_two_mul_coboundary
    {s : ℂ} (hs : 1 < s.re) :
    shiftedChi3PrimeDirichletTail s
      = alignedChi3PrimeDirichletTail s
        - 2 * grammarPotentialCoboundaryDirichletTail s := by
  have haligned := alignedChi3PrimeDirichletTail_summable_re_gt_one (s := s) hs
  have hcob := grammarPotentialCoboundaryDirichletTail_summable_re_gt_one (s := s) hs
  unfold shiftedChi3PrimeDirichletTail alignedChi3PrimeDirichletTail
    grammarPotentialCoboundaryDirichletTail
  calc
    ∑' n : ℕ, ((grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)
        =
      ∑' n : ℕ,
        (((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ) * primeDirichletWeight s (n + 2)
          - (2 : ℂ)
              * ((((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
                    - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
                  * primeDirichletWeight s (n + 2))) := by
        apply tsum_congr
        intro n
        have hreal :
            grammarPrimeStateChi3 (n + 3)
              = grammarPrimeStateChi3 (n + 2)
                - 2 * ((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
                        - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) := by
          have h := grammarPrimeStateChi3_succ_eq_sub_two_mul_coboundary (n + 2)
          have e : n + 2 + 1 = n + 3 := by ring
          rwa [e] at h
        rw [hreal]
        push_cast
        ring
    _ =
      (∑' n : ℕ, ((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ) * primeDirichletWeight s (n + 2))
        -
      (∑' n : ℕ,
        (2 : ℂ)
          * ((((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
                - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
              * primeDirichletWeight s (n + 2))) :=
        haligned.tsum_sub (hcob.mul_left (2 : ℂ))
    _ =
      (∑' n : ℕ, ((grammarPrimeStateChi3 (n + 2) : ℝ) : ℂ) * primeDirichletWeight s (n + 2))
        -
      (2 : ℂ)
        * (∑' n : ℕ,
          (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
                - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
              * primeDirichletWeight s (n + 2)) := by
        rw [tsum_mul_left]

/-! ## R6 — le contraste quantifié : cobord borné vs cross non borné -/

/-- Sommes partielles des coefficients du cobord : elles TÉLESCOPENT. -/
theorem potentialCoboundaryCoeffSum_telescopes (N : ℕ) :
    ∑ n ∈ Finset.range N,
      ((grammarPotentialV2 (p (n + 3) % 6) : ℝ) - (grammarPotentialV2 (p (n + 2) % 6) : ℝ))
      = (grammarPotentialV2 (p (N + 2) % 6) : ℝ) - (grammarPotentialV2 (p 2 % 6) : ℝ) := by
  have h := Finset.sum_range_sub (fun n : ℕ => (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) N
  have e1 : ∀ n : ℕ, n + 1 + 2 = n + 3 := fun n => by omega
  simp only [e1] at h
  simpa using h

/-- ... donc elles sont BORNÉES PAR 1, uniformément en `N`. C'est exactement l'entrée
du mécanisme d'Abel qui donne l'holomorphie du cobord sur `Re s > 0` (Round26EQ).

CONTRASTE : la somme partielle homologue côté cross, `crossCoeffSum N` (R4), n'a pour
seule borne prouvée dans ce dépôt `crossCoeffSum_nonneg`/`crossCoeffSum_le`, à savoir
`0 ≤ crossCoeffSum N ≤ N` — une borne qui CROÎT avec `N`, non une borne uniforme comme
ici. Cela ne prouve PAS que la continuation du canal cross soit impossible ; cela montre
seulement que le mécanisme d'Abel du dépôt ne s'applique tel quel qu'au cobord, pas au
cross. -/
theorem abs_potentialCoboundaryCoeffSum_le_one (N : ℕ) :
    |∑ n ∈ Finset.range N,
      ((grammarPotentialV2 (p (n + 3) % 6) : ℝ) - (grammarPotentialV2 (p (n + 2) % 6) : ℝ))|
      ≤ 1 := by
  rw [potentialCoboundaryCoeffSum_telescopes]
  have hbound : ∀ x : ℕ, (grammarPotentialV2 x : ℝ) = 0 ∨ (grammarPotentialV2 x : ℝ) = 1 := by
    intro x
    unfold grammarPotentialV2
    split <;> norm_num
  rcases hbound (p (N + 2) % 6) with hA | hA <;> rcases hbound (p 2 % 6) with hB | hB <;>
    rw [hA, hB] <;> norm_num

#check @RhGap.grammarPrimeStateChi3_succ_eq_sub_two_mul_coboundary
#check @RhGap.alignedChi3PrimeDirichletTail
#check @RhGap.shiftedChi3PrimeDirichletTail
#check @RhGap.alignedChi3PrimeDirichletTail_summable_re_gt_one
#check @RhGap.shiftedChi3PrimeDirichletTail_summable_re_gt_one
#check @RhGap.shiftedChi3PrimeDirichletTail_eq_aligned_sub_two_mul_coboundary
#check @RhGap.potentialCoboundaryCoeffSum_telescopes
#check @RhGap.abs_potentialCoboundaryCoeffSum_le_one

#print axioms RhGap.grammarPrimeStateChi3_succ_eq_sub_two_mul_coboundary
#print axioms RhGap.alignedChi3PrimeDirichletTail_summable_re_gt_one
#print axioms RhGap.shiftedChi3PrimeDirichletTail_summable_re_gt_one
#print axioms RhGap.shiftedChi3PrimeDirichletTail_eq_aligned_sub_two_mul_coboundary
#print axioms RhGap.potentialCoboundaryCoeffSum_telescopes
#print axioms RhGap.abs_potentialCoboundaryCoeffSum_le_one

#check @RhGap.crossInitialCorrection
#check @RhGap.crossCoeff_zero
#check @RhGap.crossCoeff_one
#check @RhGap.crossInitialCorrection_eq_explicit
#check @RhGap.crossInitialCorrection_differentiable
#check @RhGap.grammarCrossPrimeDirichlet_eq_initial_add_tail
#check @RhGap.grammarCrossPrimeDirichlet_eq_initial_add_half_global_sub_half_correlation
#check @RhGap.adjacentChi3CoeffSum
#check @RhGap.crossCoeffSum
#check @RhGap.adjacentChi3CoeffSum_eq_sub_two_mul_crossCoeffSum
#check @RhGap.crossCoeffSum_nonneg
#check @RhGap.crossCoeffSum_le
#check @RhGap.abs_adjacentChi3CoeffSum_le

#print axioms RhGap.crossCoeff_zero
#print axioms RhGap.crossCoeff_one
#print axioms RhGap.crossInitialCorrection_eq_explicit
#print axioms RhGap.crossInitialCorrection_differentiable
#print axioms RhGap.grammarCrossPrimeDirichlet_eq_initial_add_tail
#print axioms RhGap.grammarCrossPrimeDirichlet_eq_initial_add_half_global_sub_half_correlation
#print axioms RhGap.adjacentChi3CoeffSum_eq_sub_two_mul_crossCoeffSum
#print axioms RhGap.crossCoeffSum_nonneg
#print axioms RhGap.crossCoeffSum_le
#print axioms RhGap.abs_adjacentChi3CoeffSum_le

end RhGap
