/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# RIGIDITÉ POSITIVE DE LA GRAMMAIRE PREMIÈRE

Le gap grammatical est `RhGap.gnat n`, donc il est strictement positif à chaque place.
La séparation de deux positions arbitraires reste un auxiliaire d'ordre et n'est pas confondue
avec un gap grammatical.
-/
import RiemannHypothesisProof.PrimeHistory

namespace RiemannHypothesisProof

/-- Chaque entrée de gap du M canonique est strictement positive. -/
theorem PrimeGrammarGapIsStrictlyPositive (n : ℕ) : 0 < GapForPrime n :=
  GapForPrime_pos n

/-- M n'admet aucune entrée de gap nulle. -/
theorem PrimeGrammarExcludesNullGap (n : ℕ) : GapForPrime n ≠ 0 :=
  GapForPrime_ne_zero n

/-- La même loi à toute place d'un bloc M. -/
theorem PrimeGrammarBlockGapIsStrictlyPositive
    (n k : ℕ) (i : Fin k) : 0 < (PrimeGrammarAt n k).gaps i := by
  rw [PrimeGrammar_gap_exact]
  exact GapForPrime_pos (n + i.1)

/-- Deux positions premières réellement distinctes ne se fusionnent pas. -/
theorem DistinctPrimeHistoryPositionsHavePositiveSeparation {m n : ℕ} (h : m ≠ n) :
    0 < PrimeSeparation m n := PrimeSeparation_pos h

/-- Synthèse : M est immuable et chaque gap de son histoire est positif. -/
theorem PrimeGrammarIsImmutableAndExcludesNullity :
    (∀ n : ℕ, PrimeHistory n = RhGap.p n) ∧
      (∀ n : ℕ, 0 < GapForPrime n) ∧
      (∀ n : ℕ, GapForPrime n ≠ 0) :=
  ⟨PrimeHistoryIsIndependentOfZero, GapForPrime_pos, GapForPrime_ne_zero⟩

end RiemannHypothesisProof
