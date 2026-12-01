/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ScaleDifference

/-!
# Round 15 v2 — invariance quantitative du canal canonique T

Le module formalise les identités exactes qui retirent du canal `T` la partie
purement grammaticale. Pour les états premiers `1` et `5` modulo `6`, la
classe de transition est la somme d'une masse de changement d'état et d'un
cobord borné. Ce cobord télescope sur tout chemin et une perturbation bornée
ne change pas la sous-exponentialité.

La contribution non bornée restante est l'innovation arithmétique complète
(familles, ordre, densité, paires et cycles). Sa borne uniforme n'est pas
supposée dans ce fichier.
-/

open Finset BigOperators

namespace RhGap

/-- Potentiel borné des deux états premiers modulo 6. -/
def grammarPotentialV2 (s : ℕ) : ℤ := if s = 5 then 1 else 0

/-- Indicateur entier d'un changement d'état. -/
def grammarCrossV2 (s t : ℕ) : ℤ := if s = t then 0 else 1

/-- Résidu modulo 6 imposé par une transition entre les états 1 et 5. -/
def transitionResidueV2 (s t : ℕ) : ℤ :=
  if s = 1 ∧ t = 1 then 0
  else if s = 1 ∧ t = 5 then 4
  else if s = 5 ∧ t = 1 then 2
  else 0

/-- La classe de transition est exactement un cobord plus trois fois
l'indicateur de changement d'état. -/
theorem transition_residue_coboundary_v2
    (s t : ℕ) (hs : s = 1 ∨ s = 5) (ht : t = 1 ∨ t = 5) :
    transitionResidueV2 s t =
      3 * grammarCrossV2 s t + grammarPotentialV2 t - grammarPotentialV2 s := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [transitionResidueV2, grammarCrossV2, grammarPotentialV2]

/-- Décomposition exacte d'un gap relevé au-dessus de sa transition primitive. -/
theorem lifted_gap_coboundary_v2
    (g k : ℤ) (s t : ℕ)
    (hs : s = 1 ∨ s = 5) (ht : t = 1 ∨ t = 5)
    (hg : g = 6 * k + transitionResidueV2 s t) :
    g = 6 * k + 3 * grammarCrossV2 s t
      + grammarPotentialV2 t - grammarPotentialV2 s := by
  rw [hg, transition_residue_coboundary_v2 s t hs ht]
  ring

/-- L'incrément canonique `g-log p` est l'innovation arithmétique plus le
cobord grammatical. -/
theorem canonical_increment_coboundary_v2
    (g logp lift cross phi0 phi1 : ℝ)
    (hg : g = 6 * lift + 3 * cross + phi1 - phi0) :
    g - logp = (6 * lift + 3 * cross - logp) + (phi1 - phi0) := by
  rw [hg]
  ring

/-- Toute somme finie de cobords télescope exactement. -/
theorem path_coboundary_identity_v2
    (innovation phi : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, (innovation n + (phi (n + 1) - phi n)) =
      (∑ n ∈ range N, innovation n) + phi N - phi 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [sum_range_succ]
      rw [ih]
      ring

/-- Une différence de potentiels à valeurs dans `[0,1]` est bornée par un. -/
theorem unit_potential_difference_bound_v2
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |b - a| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

/-- La partie grammaticale d'un chemin ne peut contribuer qu'un terme borné. -/
theorem path_coboundary_bound_v2
    (innovation phi : ℕ → ℝ) (N : ℕ)
    (hphi : ∀ n, 0 ≤ phi n ∧ phi n ≤ 1) :
    |∑ n ∈ range N, (innovation n + (phi (n + 1) - phi n))| ≤
      |∑ n ∈ range N, innovation n| + 1 := by
  rw [path_coboundary_identity_v2]
  have hpot : |phi N - phi 0| ≤ 1 :=
    unit_potential_difference_bound_v2 (phi 0) (phi N)
      (hphi 0).1 (hphi 0).2 (hphi N).1 (hphi N).2
  rw [abs_le]
  constructor
  · have hsum := neg_abs_le (∑ n ∈ range N, innovation n)
    have hboundary := neg_abs_le (phi N - phi 0)
    linarith
  · have hsum := le_abs_self (∑ n ∈ range N, innovation n)
    have hboundary := le_abs_self (phi N - phi 0)
    linarith

/-- Une correction additive uniformément bornée ne change pas la
sous-exponentialité. C'est le transport formel qui permet de retirer le
cobord grammatical de la cible de rigidité. -/
theorem subexponential_of_bounded_additive_correction
    (F G : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hG : Subexponential G)
    (hFG : ∀ u ≥ 0, F u ≤ G u + K) :
    Subexponential F := by
  intro ε hε
  obtain ⟨C, hC, hGb⟩ := hG ε hε
  refine ⟨C + K, by positivity, ?_⟩
  intro u hu
  have hexp : 1 ≤ Real.exp (ε * u) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hε.le hu)
  have h1 : F u ≤ C * Real.exp (ε * u) + K := by
    linarith [hFG u hu, hGb u hu]
  have h2 : K ≤ K * Real.exp (ε * u) := by
    simpa using mul_le_mul_of_nonneg_left hexp hK
  calc
    F u ≤ C * Real.exp (ε * u) + K := h1
    _ ≤ C * Real.exp (ε * u) + K * Real.exp (ε * u) := by
      linarith
    _ = (C + K) * Real.exp (ε * u) := by ring

/-- Recomposition algébrique exacte d'une injection d'échelle à partir des
composantes déjà fixées du meta pattern. Cette identité ne borne aucune des
composantes : elle empêche seulement leur omission ou leur double comptage. -/
theorem full_meta_pattern_scale_recomposition
    (injection family order transition density pair cycle internal boundary : ℝ)
    (h : injection = family + order + transition + density + pair + cycle + internal + boundary) :
    injection =
      (((family + order) + transition) + density) + pair + cycle + internal + boundary := by
  rw [h]

/-- Identité quadratique exacte du passage d'échelle normalisé
`q = d + qPrevious/2`. -/
theorem normalized_scale_square_identity_v2
    (q d qPrevious : ℝ) (hscale : q = d + qPrevious / 2) :
    q ^ 2 = d ^ 2 + qPrevious ^ 2 / 4 + d * qPrevious := by
  rw [hscale]
  ring

/-- La contraction énergétique du Round 14, réutilisée sans nouvelle cible. -/
theorem normalized_scale_energy_contraction_v2
    (q d qPrevious : ℝ) (hscale : q = d + qPrevious / 2) :
    q ^ 2 ≤ 2 * d ^ 2 + qPrevious ^ 2 / 2 := by
  rw [hscale]
  exact scale_four_square_contraction d qPrevious

/-- Spécialisation de la fermeture contractante du Round 14 : une borne du
reste d'injection sur les blocs d'échelle transporte immédiatement la même
classe de majorant vers l'énergie du canal T. -/
theorem half_scale_recurrence_closure
    (E R G : ℕ → ℝ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hG0 : 1 ≤ G 0)
    (hGnonneg : ∀ n, 0 ≤ G n)
    (hGmono : Monotone G)
    (hE0 : E 0 ≤ B)
    (hR : ∀ n, R n ≤ C * G n)
    (hrec : ∀ n, E (n + 1) ≤ 2 * R (n + 1) + E n / 2) :
    ∀ n, E n ≤ (B + 4 * C) * G n :=
  contractive_energy_recurrence E R G B C hB hC hG0 hGnonneg hGmono hE0 hR hrec

end RhGap

#print axioms RhGap.transition_residue_coboundary_v2
#print axioms RhGap.lifted_gap_coboundary_v2
#print axioms RhGap.canonical_increment_coboundary_v2
#print axioms RhGap.path_coboundary_identity_v2
#print axioms RhGap.path_coboundary_bound_v2
#print axioms RhGap.subexponential_of_bounded_additive_correction
#print axioms RhGap.full_meta_pattern_scale_recomposition
#print axioms RhGap.normalized_scale_square_identity_v2
#print axioms RhGap.normalized_scale_energy_contraction_v2
#print axioms RhGap.half_scale_recurrence_closure
