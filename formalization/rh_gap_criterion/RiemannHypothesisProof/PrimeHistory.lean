/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# AXE ALGÉBRIQUE, HISTOIRE PREMIÈRE ET GRAMMAIRE CANONIQUE M

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` §§22–24.

La suite des premiers et la grammaire première sont les objets canoniques du corpus.  Aucun
pattern/famille n'est reconstruit par `Ordering` et aucun écart grammatical n'est une distance
arbitraire entre deux indices non consécutifs.
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar

noncomputable section

namespace RiemannHypothesisProof

/-- Axe algébrique canonique. -/
def PrimeAlgebraicAxis : Set ℕ := {p | Nat.Prime p}

/-- Premiers et comptage : alias transparents du corpus. -/
noncomputable def PrimeAtIndex (n : ℕ) : ℕ := RhGap.p n
def PrimeCount (x : ℕ) : ℕ := RhGap.piCount x
noncomputable def PrimeHistory (n : ℕ) : ℕ := PrimeAtIndex n

@[simp] theorem PrimeAtIndex_eq_canonical (n : ℕ) : PrimeAtIndex n = RhGap.p n := rfl
@[simp] theorem PrimeCount_eq_canonical (x : ℕ) : PrimeCount x = RhGap.piCount x := rfl

/-- M est exactement `CompleteGrammarBlock`. -/
abbrev PrimeGrammar (n k : ℕ) := RhGap.CompleteGrammarBlock n k

noncomputable def PrimeGrammarAt (n k : ℕ) : PrimeGrammar n k :=
  RhGap.ScientificRebuild20260828.canonicalPrimeGrammar n k

/-- Projections grammaticales canoniques. -/
def GapForPrime (n : ℕ) : ℕ := RhGap.gnat n

def TransitionForPrime (n k : ℕ) (i : Fin k) := (PrimeGrammarAt n k).transitions i
noncomputable def PatternForPrime (n k : ℕ) := (PrimeGrammarAt n k).pattern
def FamilyForPrime (n k : ℕ) (i : Fin k) := (PrimeGrammarAt n k).family i
def EntryForPrime (n k : ℕ) := (PrimeGrammarAt n k).entry
def ExitForPrime (n k : ℕ) := (PrimeGrammarAt n k).exitState
def TransitionOrderForPrime (n k : ℕ) := (PrimeGrammarAt n k).transitionOrder
def PatternOrderForPrime (n k : ℕ) := (PrimeGrammarAt n k).patternOrder
def FamilyOrderForPrime (n k : ℕ) := (PrimeGrammarAt n k).familyOrder

/-- Séparation numérique auxiliaire de deux premiers quelconques. Ce n'est PAS `GapForPrime`. -/
def PrimeSeparation (m n : ℕ) : ℕ :=
  max (PrimeAtIndex m) (PrimeAtIndex n) - min (PrimeAtIndex m) (PrimeAtIndex n)

/-- Poids von Mangoldt, uniquement dans la comptabilité arithmétique. -/
noncomputable def VonMangoldtWeight (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

/-- Les premiers sont authentiques et strictement ordonnés. -/
theorem PrimeAtIndexIsPrime (n : ℕ) : Nat.Prime (PrimeAtIndex n) := RhGap.p_prime n

theorem PrimeAtIndexStrictlyIncreasing : StrictMono PrimeAtIndex := by
  intro m n hmn
  change RhGap.p m < RhGap.p n
  exact RhGap.p_strictMono hmn

theorem PrimeAtIndexIsInjective : Function.Injective PrimeAtIndex :=
  PrimeAtIndexStrictlyIncreasing.injective

theorem PrimeAlgebraicAxisIsInfinite : PrimeAlgebraicAxis.Infinite :=
  Nat.infinite_setOf_prime

/-- L'écart grammatical est littéralement le gap premier canonique. -/
theorem GapForPrime_eq_canonical (n : ℕ) : GapForPrime n = RhGap.gnat n := rfl

theorem GapForPrime_pos (n : ℕ) : 0 < GapForPrime n := by
  exact RhGap.gnat_pos n

theorem GapForPrime_ne_zero (n : ℕ) : GapForPrime n ≠ 0 :=
  Nat.ne_of_gt (GapForPrime_pos n)

/-- L'écart successif de l'histoire première est exactement `GapForPrime`. -/
theorem PrimeHistory_successive_gap (n : ℕ) :
    PrimeHistory (n + 1) - PrimeHistory n = GapForPrime n := by
  rfl

/-- Deux positions distinctes ont une séparation strictement positive, sans en faire un nouveau
objet grammatical. -/
theorem PrimeSeparation_pos {m n : ℕ} (h : m ≠ n) : 0 < PrimeSeparation m n := by
  unfold PrimeSeparation
  rcases Nat.lt_or_ge m n with hlt | hge
  · have hp := PrimeAtIndexStrictlyIncreasing hlt
    rw [max_eq_right hp.le, min_eq_left hp.le]
    omega
  · have hlt : n < m := lt_of_le_of_ne hge (Ne.symm h)
    have hp := PrimeAtIndexStrictlyIncreasing hlt
    rw [max_eq_left hp.le, min_eq_right hp.le]
    omega

/-- Chaque champ public est la projection du même M canonique. -/
theorem PrimeGrammar_gap_exact (n k : ℕ) (i : Fin k) :
    (PrimeGrammarAt n k).gaps i = GapForPrime (n + i.1) := rfl

theorem PrimeGrammar_transition_exact (n k : ℕ) (i : Fin k) :
    TransitionForPrime n k i = (PrimeGrammarAt n k).transitions i := rfl

theorem PrimeGrammar_pattern_exact (n k : ℕ) :
    PatternForPrime n k = (PrimeGrammarAt n k).pattern := rfl

theorem PrimeGrammar_family_exact (n k : ℕ) (i : Fin k) :
    FamilyForPrime n k i = (PrimeGrammarAt n k).family i := rfl

/-- L'histoire première est indépendante de toute hypothèse sur les zéros. -/
theorem PrimeHistoryIsIndependentOfZero (n : ℕ) : PrimeHistory n = RhGap.p n := rfl

theorem PrimeHistoryIsImmutable (f : ℕ → ℕ) (h : ∀ n, f n = PrimeHistory n) :
    f = PrimeHistory := funext h

end RiemannHypothesisProof
