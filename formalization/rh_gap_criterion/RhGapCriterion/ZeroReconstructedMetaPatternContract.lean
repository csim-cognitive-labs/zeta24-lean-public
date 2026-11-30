/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroReconstructedMetaPattern

/-!
# Contract checks for Round 24 zero-reconstructed meta-pattern transport
-/

noncomputable section

namespace RhGap

example (n : ℕ) (hn : 2 ≤ n) :
    (zerosPrimePosition n % 6 = 1 ∨ zerosPrimePosition n % 6 = 5) ∧
    (zerosPrimeGap n % 6 = 0 ↔
        zerosPrimePosition (n + 1) % 6 = zerosPrimePosition n % 6) ∧
    (zerosPrimeGap n % 6 = 2 ↔
        (zerosPrimePosition n % 6 = 5 ∧ zerosPrimePosition (n + 1) % 6 = 1)) ∧
    (zerosPrimeGap n % 6 = 4 ↔
        (zerosPrimePosition n % 6 = 1 ∧ zerosPrimePosition (n + 1) % 6 = 5)) ∧
    zeroReconstructedRelationOf n = transformOf (p n % 6) (p (n + 1) % 6) :=
  zero_reconstructed_relations_eq n hn

example (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i) :=
  zero_reconstructed_patterns_eq n hn k

example (n : ℕ) (hn : 1 ≤ n) :
    ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ zerosPrimeGap n % 6 = c :=
  zero_reconstructed_families_eq n hn

example :
    zerosPrimePosition = p ∧
    StrictMono zerosPrimePosition ∧
    (∀ n : ℕ, zerosPrimeGap n = gnat n) :=
  zero_reconstructed_order_eq

example :
    (∀ n : ℕ, zerosPrimeCount n = piCount n) ∧
    (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
    (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
    (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x) :=
  zero_reconstructed_density_fields_eq

example (n : ℕ) :
    (zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n) =
      (gnat n : ℝ) - Real.log (p n) :=
  zero_reconstructed_gap_innovation_eq n

example (m : ℕ) :
    zeroReconstructedTmode m = Tmode m ∧
    zeroReconstructedBmode m = Bmode m ∧
    zeroReconstructedOmode m = Omode m :=
  zero_reconstructed_modes_eq m

example (X : ℝ) (N : ℕ) {K : Type} [DecidableEq K] [Fintype K] (κ : ℕ × ℕ → K) :
    (∀ m n : ℕ, zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) ∧
    zeroReconstructedVTkernel X N = VTkernel aT X N ∧
    (∀ k : K,
        ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
            zeroReconstructedEnergyTerm X mn.1 mn.2
          = ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
              energyTerm aT X mn.1 mn.2) ∧
    (∑ k : K, ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
        zeroReconstructedEnergyTerm X mn.1 mn.2)
      = zeroReconstructedVTkernel X N ∧
    (∀ n : ℕ, zeroReconstructedEnergyTerm X n n = energyTerm aT X n n) ∧
    (∀ m n : ℕ, m ≠ n → zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) :=
  zero_reconstructed_energy_partition_eq X N κ

example :
    (∀ n : ℕ, 2 ≤ n →
      (zerosPrimePosition n % 6 = 1 ∨ zerosPrimePosition n % 6 = 5) ∧
      (zerosPrimeGap n % 6 = 0 ↔
          zerosPrimePosition (n + 1) % 6 = zerosPrimePosition n % 6) ∧
      (zerosPrimeGap n % 6 = 2 ↔
          (zerosPrimePosition n % 6 = 5 ∧ zerosPrimePosition (n + 1) % 6 = 1)) ∧
      (zerosPrimeGap n % 6 = 4 ↔
          (zerosPrimePosition n % 6 = 1 ∧ zerosPrimePosition (n + 1) % 6 = 5)) ∧
      zeroReconstructedRelationOf n = transformOf (p n % 6) (p (n + 1) % 6))
    ∧
    (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i))
    ∧
    (∀ n : ℕ, 1 ≤ n → ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ zerosPrimeGap n % 6 = c)
    ∧
    (zerosPrimePosition = p ∧ StrictMono zerosPrimePosition ∧
      (∀ n : ℕ, zerosPrimeGap n = gnat n))
    ∧
    ((∀ n : ℕ, zerosPrimeCount n = piCount n) ∧
      (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
      (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
      (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x))
    ∧
    (∀ n : ℕ,
      (zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n) =
        (gnat n : ℝ) - Real.log (p n))
    ∧
    (∀ m : ℕ,
      zeroReconstructedTmode m = Tmode m ∧
      zeroReconstructedBmode m = Bmode m ∧
      zeroReconstructedOmode m = Omode m)
    ∧
    (∀ (X : ℝ) (N : ℕ) {K : Type} [DecidableEq K] [Fintype K] (κ : ℕ × ℕ → K),
      (∀ m n : ℕ, zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) ∧
      zeroReconstructedVTkernel X N = VTkernel aT X N ∧
      (∀ k : K,
          ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
              zeroReconstructedEnergyTerm X mn.1 mn.2
            = ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
                energyTerm aT X mn.1 mn.2) ∧
      (∑ k : K, ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter (fun mn => κ mn = k),
          zeroReconstructedEnergyTerm X mn.1 mn.2)
        = zeroReconstructedVTkernel X N ∧
      (∀ n : ℕ, zeroReconstructedEnergyTerm X n n = energyTerm aT X n n) ∧
      (∀ m n : ℕ, m ≠ n → zeroReconstructedEnergyTerm X m n = energyTerm aT X m n))
    ∧
    (∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimePosition zerosPrimeGap = F p gnat)
    ∧
    (∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat)
    ∧
    (∀ n k : ℕ,
      patternBlockOf zerosPrimePosition zerosPrimeGap n k = patternBlockOf p gnat n k)
    ∧
    (∀ {K : Type} (C : (ℕ → ℕ) → (ℕ → ℕ) → K),
      C zerosPrimePosition zerosPrimeGap = C p gnat)
    ∧
    (∀ {β : Type} (O : (ℕ → ℕ) → (ℕ → ℕ) → β),
      O zerosPrimePosition zerosPrimeGap = O p gnat)
    ∧
    (∀ {K : Type} (Fpair : ℕ → ℕ → ℕ → ℕ → K) (m n : ℕ),
      Fpair (zerosPrimePosition m) (zerosPrimeGap m)
          (zerosPrimePosition n) (zerosPrimeGap n) =
        Fpair (p m) (gnat m) (p n) (gnat n))
    ∧
    (∀ {K : Type} (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → K) (m n period : ℕ),
      Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
          (zerosPrimePosition n) (zerosPrimeGap n) period =
        Rcyc (p m) (gnat m) (p n) (gnat n) period) :=
  zero_reconstructed_complete_metapattern_eq

/-! ## Contract checks — M.35 correctif de force sémantique -/

example {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) :
    F zerosPrimePosition zerosPrimeGap = F p gnat :=
  zero_reconstructed_any_derived_object_eq F

example {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) :
    F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat :=
  zero_reconstructed_any_count_position_gap_object_eq F

example (n k : ℕ) :
    patternBlockOf zerosPrimePosition zerosPrimeGap n k = patternBlockOf p gnat n k :=
  zero_reconstructed_pattern_object_eq n k

example (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i) :=
  zero_reconstructed_patterns_eq_of_object n hn k

example {K : Type} (C : (ℕ → ℕ) → (ℕ → ℕ) → K) :
    C zerosPrimePosition zerosPrimeGap = C p gnat :=
  zero_reconstructed_family_classifier_eq C

example {β : Type} (O : (ℕ → ℕ) → (ℕ → ℕ) → β) :
    O zerosPrimePosition zerosPrimeGap = O p gnat :=
  zero_reconstructed_order_constructor_eq O

example {K : Type} (Fpair : ℕ → ℕ → ℕ → ℕ → K) (m n : ℕ) :
    Fpair (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) =
      Fpair (p m) (gnat m) (p n) (gnat n) :=
  zero_reconstructed_pair_classes_eq Fpair m n

example {K : Type} [DecidableEq K] [Fintype K]
    (Fpair : ℕ → ℕ → ℕ → ℕ → K) (X : ℝ) (N : ℕ) :
    (∀ m n : ℕ,
        Fpair (zerosPrimePosition m) (zerosPrimeGap m)
            (zerosPrimePosition n) (zerosPrimeGap n) =
          Fpair (p m) (gnat m) (p n) (gnat n)) ∧
    (∀ k : K,
        ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter
            (fun mn => Fpair (zerosPrimePosition mn.1) (zerosPrimeGap mn.1)
              (zerosPrimePosition mn.2) (zerosPrimeGap mn.2) = k),
            zeroReconstructedEnergyTerm X mn.1 mn.2
          = ∑ mn ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun mn => Fpair (p mn.1) (gnat mn.1) (p mn.2) (gnat mn.2) = k),
              energyTerm aT X mn.1 mn.2) :=
  zero_reconstructed_pair_classes_and_energy_eq Fpair X N

example {K : Type} (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → K) (m n period : ℕ) :
    Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) period =
      Rcyc (p m) (gnat m) (p n) (gnat n) period :=
  zero_reconstructed_cycle_relations_eq Rcyc m n period

example (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (m n period : ℕ) :
    Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) period ↔
      Rcyc (p m) (gnat m) (p n) (gnat n) period :=
  zero_reconstructed_cycle_relation_prop_eq Rcyc m n period

end RhGap
