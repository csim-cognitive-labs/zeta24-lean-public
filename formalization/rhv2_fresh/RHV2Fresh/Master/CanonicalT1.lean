/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.ZetaCanonicalTowerOutput
import RHV2Fresh.Master.T1ArithmeticConsequence

/-!
# RHV2 Fresh — T1 and C3 on the canonical zeta/Tower output (V4)

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (§§63–64), then
`docs/RHV2_STRATEGIE_LEAN.md` (V4 §§G–H).

The causal order is the master's, never the reverse:

```text
genuine zeta zero
-> canonical zeta/Tower output          [Master/ZetaCanonicalTowerOutput.lean]
-> canonical contacts C-, C+
-> canonical cell I_C = (C-, C+]
-> T1 : primeCount I_C = 1
-> unique C3
-> internal incidence l, complete state S = (nu, alpha, kappa, m, l)
```

`C3` is never an input.  It is read off the cell that the canonical output has
already produced, and §64's internal incidence `l` is then a theorem, not a
definition with a choice in it.

`PCanonicalT1` is a property *of an operator*, stated once and universally.  It
is never a structure field and never a hypothesis of a downstream definition
that pretends to have produced it.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace TZetaCanonicalTowerOperator

variable (O : TZetaCanonicalTowerOperator)

/-! ## 1. T1 as a universal property of the canonical output -/

/-- **T1 on the canonical output.**  Every genuine member's own canonical cell
carries exactly one canonical prime. -/
def PCanonicalT1 : Prop :=
  ∀ z : TUpperNonTrivialZetaZero,
    PCanonicalTerminalPrimeCountOne (O.state z)

/-- T1 restated as the existence and uniqueness of the prime of the cell. -/
theorem canonicalT1_iff_existsUnique :
    O.PCanonicalT1 ↔
      ∀ z : TUpperNonTrivialZetaZero,
        ∃! p : ℕ,
          Nat.Prime p ∧ O.contactMinus z < (p : ℝ) ∧
            (p : ℝ) ≤ O.contactPlus z := by
  constructor
  · intro hT1 z
    simpa using
      (thm_canonicalTerminalPrimeCountOne_iff_existsUnique (O.state z)).mp
        (hT1 z)
  · intro hUnique z
    exact (thm_canonicalTerminalPrimeCountOne_iff_existsUnique (O.state z)).mpr
      (by simpa using hUnique z)

variable {O}

/-! ## 2. C3 and its canonical rank -/

/-- **`C3(rho)`**, the unique canonical prime of the member's own canonical
cell.  It is a *reading* of the cell, never a selector for it. -/
noncomputable def c3 (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) : ℕ :=
  canonicalC3OfState (O.state z) (hT1 z)

/-- Zero-based canonical rank of `C3(rho)`. -/
noncomputable def c3Rank
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) : ℕ :=
  canonicalC3RankOfState (O.state z) (hT1 z)

/-- `C3` is a genuine prime and lies in the member's own cell. -/
theorem c3_spec (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (c3 hT1 z) ∧
      O.contactMinus z < ((c3 hT1 z : ℕ) : ℝ) ∧
      ((c3 hT1 z : ℕ) : ℝ) ≤ O.contactPlus z :=
  canonicalC3OfState_spec (O.state z) (hT1 z)

theorem c3_isPrime (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (c3 hT1 z) := (c3_spec hT1 z).1

theorem c3_in_cell (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    ((c3 hT1 z : ℕ) : ℝ) ∈ O.cellCarrier z :=
  ⟨(c3_spec hT1 z).2.1, (c3_spec hT1 z).2.2⟩

/-- `C3` is the canonical prime at its own rank. -/
theorem c3_eq_primeAtRank
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    c3 hT1 z = fnPrimeAtRank (c3Rank hT1 z) :=
  canonicalC3OfState_eq_primeAtRank (O.state z) (hT1 z)

/-- **Uniqueness.**  Any canonical prime of the member's own cell is `C3`. -/
theorem prime_in_cell_eq_c3
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero)
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : O.contactMinus z < (q : ℝ))
    (hRight : (q : ℝ) ≤ O.contactPlus z) :
    q = c3 hT1 z :=
  thm_T1_prime_in_cell_eq_C3 (O.state z) (hT1 z) hq hLeft hRight

/-- Si un même vrai premier canonique appartient aux deux cellules propres,
    T1 force immédiatement l'égalité des deux C3.

    Ce theorem n'introduit aucune loi miroir : le seul travail scientifique
    est de démontrer que le pivot SAME-EVENT appartient effectivement aux
    deux cellules miroir. -/
theorem sameC3_of_common_prime_in_cells
    {hT1 : O.PCanonicalT1}
    (z₁ z₂ : TUpperNonTrivialZetaZero)
    (q : ℕ)
    (hq : Nat.Prime q)
    (hq₁L : O.contactMinus z₁ < (q : ℝ))
    (hq₁R : (q : ℝ) ≤ O.contactPlus z₁)
    (hq₂L : O.contactMinus z₂ < (q : ℝ))
    (hq₂R : (q : ℝ) ≤ O.contactPlus z₂) :
    O.c3 hT1 z₁ = O.c3 hT1 z₂ := by
  have h₁ :
      q = O.c3 hT1 z₁ :=
    O.prime_in_cell_eq_c3 hT1 z₁ hq hq₁L hq₁R
  have h₂ :
      q = O.c3 hT1 z₂ :=
    O.prime_in_cell_eq_c3 hT1 z₂ hq hq₂L hq₂R
  exact h₁.symm.trans h₂

/-- **Neighbourhood / absence.**  No prime other than `C3` meets the member's
own cell. -/
theorem cell_neighbourhood_empty
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero)
    {q : ℕ} (hq : Nat.Prime q) (hNe : q ≠ c3 hT1 z) :
    (q : ℝ) ≤ O.contactMinus z ∨ O.contactPlus z < (q : ℝ) := by
  by_contra hNot
  push Not at hNot
  exact hNe (prime_in_cell_eq_c3 hT1 z hq hNot.1 hNot.2)

/-! ## 3. The internal incidence of `C3` (master §64, Lean V4 §H)

Once T1 has produced `C3`, its position inside the member's own cell is a
theorem:

    l = nu * log P - alpha - kappa,      0 < l <= m,

and the complete internal state is `c = kappa + alpha + l = nu * log P`. -/

/-- **Internal incidence** `l(rho) = nu log P - alpha - kappa`. -/
noncomputable def internalIncidence
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) : ℝ :=
  O.density z * Real.log ((c3 hT1 z : ℕ) : ℝ) -
    O.reducedPhase z - (O.kappa z : ℝ)

/-- **Complete internal state** `c = kappa + alpha + l = nu log P`. -/
theorem internalState_eq_density_mul_logC3
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    (O.kappa z : ℝ) + O.reducedPhase z + internalIncidence hT1 z =
      O.density z * Real.log ((c3 hT1 z : ℕ) : ℝ) := by
  unfold internalIncidence
  ring

/-- Dictionary between a real position and the internal incidence coordinate. -/
private theorem incidence_dictionary
    (z : TUpperNonTrivialZetaZero) {rPoint : ℝ} (hPoint : 0 < rPoint)
    (kAddress : ℤ) :
    (rTowerIncidence z kAddress < rPoint ↔
        (kAddress : ℝ) <
          rTowerDensity z * Real.log rPoint - rTowerReducedPhase z) ∧
      (rPoint ≤ rTowerIncidence z kAddress ↔
        rTowerDensity z * Real.log rPoint - rTowerReducedPhase z ≤
          (kAddress : ℝ)) := by
  have hHeight : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  have hPi : 0 < Real.pi := Real.pi_pos
  have hExpLt : ∀ u : ℝ, (Real.exp u < rPoint ↔ u < Real.log rPoint) := by
    intro u
    constructor
    · intro hLt
      have hLog := Real.log_lt_log (Real.exp_pos u) hLt
      rwa [Real.log_exp] at hLog
    · intro hLt
      have hExp := Real.exp_lt_exp.mpr hLt
      rwa [Real.exp_log hPoint] at hExp
  have hRHS :
      rTowerDensity z * Real.log rPoint - rTowerReducedPhase z =
        (rZeroHeight z.1 * Real.log rPoint - rTowerPhase z) / Real.pi := by
    rw [rTowerDensity, rTowerReducedPhase]
    field_simp
  have hKey :
      rTowerIncidence z kAddress < rPoint ↔
        (kAddress : ℝ) <
          rTowerDensity z * Real.log rPoint - rTowerReducedPhase z := by
    rw [rTowerIncidence, hExpLt, rTowerLogIncidence, div_lt_iff₀ hHeight,
      hRHS, lt_div_iff₀ hPi]
    constructor <;> intro h <;> linarith
  exact ⟨hKey, by rw [← not_lt, ← not_lt, not_iff_not]; exact hKey⟩

/-- **§64 bound.**  The internal incidence of `C3` satisfies `0 < l <= m`. -/
theorem internalIncidence_mem_Ioc
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    0 < internalIncidence hT1 z ∧
      internalIncidence hT1 z ≤ (O.span z : ℝ) := by
  obtain ⟨hPrime, hLeft, hRight⟩ := c3_spec hT1 z
  have hPos : (0 : ℝ) < ((c3 hT1 z : ℕ) : ℝ) := by
    exact_mod_cast hPrime.pos
  obtain ⟨hLeftDict, _⟩ := incidence_dictionary z hPos (O.kappa z)
  obtain ⟨_, hRightDict⟩ :=
    incidence_dictionary z hPos (O.kappa z + (O.span z : ℤ))
  have hLeft' :
      ((O.kappa z : ℤ) : ℝ) <
        rTowerDensity z * Real.log ((c3 hT1 z : ℕ) : ℝ) -
          rTowerReducedPhase z := hLeftDict.mp hLeft
  have hRight' :
      rTowerDensity z * Real.log ((c3 hT1 z : ℕ) : ℝ) -
          rTowerReducedPhase z ≤
        ((O.kappa z + (O.span z : ℤ) : ℤ) : ℝ) := hRightDict.mp hRight
  push_cast at hRight'
  have hDensity : O.density z = rTowerDensity z := rfl
  have hReduced : O.reducedPhase z = rTowerReducedPhase z := rfl
  unfold internalIncidence
  rw [hDensity, hReduced]
  exact ⟨by linarith, by linarith⟩

/-! ## 4. The complete member state of §64 -/

/-- `S(rho) = (nu, alpha, kappa, m, l)` — the complete internal state the master
uses for transitions.  Every component is a projection already produced. -/
noncomputable def completeState
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    ℝ × ℝ × ℤ × ℕ × ℝ :=
  (O.density z, O.reducedPhase z, O.kappa z, O.span z,
    internalIncidence hT1 z)

/-- The complete state determines `nu log C3`, hence `C3` itself. -/
theorem completeState_determines_c3
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    O.density z * Real.log ((c3 hT1 z : ℕ) : ℝ) =
      (O.kappa z : ℝ) + O.reducedPhase z + internalIncidence hT1 z :=
  (internalState_eq_density_mul_logC3 hT1 z).symm

end TZetaCanonicalTowerOperator

/-! Surface audit. -/

#check TZetaCanonicalTowerOperator.PCanonicalT1
#check TZetaCanonicalTowerOperator.c3
#check TZetaCanonicalTowerOperator.c3_spec
#check TZetaCanonicalTowerOperator.cell_neighbourhood_empty
#check TZetaCanonicalTowerOperator.sameC3_of_common_prime_in_cells
#print axioms TZetaCanonicalTowerOperator.sameC3_of_common_prime_in_cells
#check TZetaCanonicalTowerOperator.internalIncidence
#check TZetaCanonicalTowerOperator.internalIncidence_mem_Ioc
#check TZetaCanonicalTowerOperator.completeState

end RHV2Fresh
