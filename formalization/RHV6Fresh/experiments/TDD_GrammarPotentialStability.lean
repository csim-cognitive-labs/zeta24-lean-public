/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

/-!
# Exact potential stability of the two-state transition channel

This file formalizes the part of G1 that is genuinely universal.  A reward on
the two-state graph telescopes for every word when it is a difference of a
potential.  The converse is recorded at the level of the four edge values.
No spectral parameter, zeta zero, or finite experimental sample occurs here.
-/
namespace RHV6Fresh.AstraGrammarPotential

def edgeReward (f : Bool → Bool → ℝ) (s t : Bool) : ℝ := f s t

def isPotential (f : Bool → Bool → ℝ) : Prop :=
  ∃ V : Bool → ℝ, ∀ s t, f s t = V s - V t

theorem potential_edge_conditions
    {f : Bool → Bool → ℝ} (hf : isPotential f) :
    f false false = 0 ∧ f true true = 0 ∧ f true false + f false true = 0 := by
  rcases hf with ⟨V, hV⟩
  constructor
  · simpa using hV false false
  constructor
  · simpa using hV true true
  · rw [hV true false, hV false true]
    ring

theorem potential_of_edge_conditions
    {f : Bool → Bool → ℝ}
    (hff : f false false = 0)
    (htt : f true true = 0)
    (hcycle : f true false + f false true = 0) :
    isPotential f := by
  let V : Bool → ℝ := fun s => if s then f true false else 0
  refine ⟨V, ?_⟩
  intro s t
  cases s <;> cases t
  · simpa [V] using hff
  · simp [V]
    linarith
  · simp [V]
  · simpa [V] using htt

theorem potential_sum_telescope
    {n : ℕ} {s : ℕ → Bool} {V : Bool → ℝ} :
    (∑ i ∈ Finset.range n, (V (s i) - V (s (i + 1)))) =
      V (s 0) - V (s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring_nf

theorem potential_sum_abs_le
    {n : ℕ} {s : ℕ → Bool} {V : Bool → ℝ} :
    |∑ i ∈ Finset.range n, (V (s i) - V (s (i + 1)))| ≤
      |V (s 0)| + |V (s n)| := by
  rw [potential_sum_telescope]
  simpa using (abs_sub_le (V (s 0)) (0 : ℝ) (V (s n)))

def stateValue : Bool → ℝ := fun s => if s then 1 else -1

noncomputable def orientationEdge (s t : Bool) : ℝ :=
  (stateValue s - stateValue t) / 2

theorem orientation_is_potential :
    isPotential orientationEdge := by
  refine ⟨fun s => stateValue s / 2, ?_⟩
  intro s t
  unfold orientationEdge
  ring

theorem orientation_sum_telescope
    {n : ℕ} {s : ℕ → Bool} :
    (∑ i ∈ Finset.range n, orientationEdge (s i) (s (i + 1))) =
      (stateValue (s 0) - stateValue (s n)) / 2 := by
  simp only [orientationEdge]
  rw [← Finset.sum_div]
  rw [potential_sum_telescope (V := stateValue) (s := s)]

theorem orientation_sum_abs_le_one
    {n : ℕ} {s : ℕ → Bool} :
    |∑ i ∈ Finset.range n, orientationEdge (s i) (s (i + 1))| ≤ 1 := by
  rw [orientation_sum_telescope]
  unfold stateValue
  split <;> split <;> norm_num

#print axioms potential_edge_conditions
#print axioms potential_of_edge_conditions
#print axioms potential_sum_telescope
#print axioms potential_sum_abs_le
#print axioms orientation_is_potential
#print axioms orientation_sum_telescope
#print axioms orientation_sum_abs_le_one

end RHV6Fresh.AstraGrammarPotential
