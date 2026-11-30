/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticCase

/-!
# Actual grammatical reversal naturality

The semantic master explicitly forbids defining R12 as direct equality of the two radial
branches.  This module therefore expresses the real morphism equations on the localized
operator.

There are TWO distinct notions and they must never be conflated:

* mirror naturality / covariance:

      S * T_d = T_{-d} * S

  This relates the carrier of a member to the carrier of its functional mirror and is true
  for every radial defect `d`.

* internal R12 naturality:

      S * T_d = T_d * S

  This says that reversal is an internal symmetry of the SAME transformed carrier.  It is the
  discriminating fixed-point condition and is equivalent to `d = 0`.

Thus ordinary functoriality under reflection is R11, not an automatic producer of R12.
No R12 producer is inserted in this file.
-/

open Complex Matrix

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- The genuine two-state grammatical reversal. -/
def grammarReversalMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Radial diagonal lift of one actual localized partnership. -/
def localizedRadialDiagonal {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ), 0;
     0, ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ)]

/-- The operator obtained after reflecting the same member-sensitive radial defect. -/
def mirroredLocalizedOperator {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) : Matrix (Fin 2) (Fin 2) ℂ :=
  RhGap.blockRadialCrossOperator P.block (-P.defect.radial)

/-- The reversal is an involution before any spectral data are introduced. -/
theorem grammarReversalMatrix_sq :
    grammarReversalMatrix * grammarReversalMatrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grammarReversalMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact transformed-lift factorization of the REAL partnership operator:
`T_d = D_d S`.  This is a theorem from the existing radial readout, not a definition of the
operator. -/
theorem localizedOperator_eq_radialDiagonal_mul_reversal {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    P.operator = localizedRadialDiagonal P * grammarReversalMatrix := by
  change RhGap.BlockCrossOperator P.block (P.zero : ℂ)
    = localizedRadialDiagonal P * grammarReversalMatrix
  rw [RhGap.blockCrossOperator_eq_radial]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RhGap.blockRadialCrossOperator, localizedRadialDiagonal,
      grammarReversalMatrix, Matrix.mul_apply, Fin.sum_univ_two, P.radial_eq]

/-- The transformed return itself is involutive for every radial defect.  This is R10's
spectral control and is intentionally weaker than R12. -/
theorem localizedOperator_sq_eq_one {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    P.operator * P.operator = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change RhGap.BlockCrossOperator P.block (P.zero : ℂ)
      * RhGap.BlockCrossOperator P.block (P.zero : ℂ) = 1
  have h := RhGap.blockCrossOperator_sq_eq_one P.block (P.zero : ℂ)
  simpa [pow_two] using h

/-- Reflection covariance at matrix level: conjugating `T_d` by grammatical reversal changes
the sign of the radial defect.  It does NOT assert that the result equals `T_d`. -/
theorem grammarReversal_conjugates_radialLift {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    grammarReversalMatrix * P.operator * grammarReversalMatrix
      = mirroredLocalizedOperator P := by
  rw [localizedOperator_eq_radialDiagonal_mul_reversal P]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localizedRadialDiagonal, mirroredLocalizedOperator, grammarReversalMatrix,
      RhGap.blockRadialCrossOperator, Matrix.mul_apply, Fin.sum_univ_two]

/-- **R11 as the genuine naturality square between the member and its mirror.**
Reversal before transport equals mirrored transport followed by reversal.  This equation is
true for every defect and therefore carries no terminal force by itself. -/
theorem actualMirrorNaturality {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    grammarReversalMatrix * P.operator
      = mirroredLocalizedOperator P * grammarReversalMatrix := by
  rw [localizedOperator_eq_radialDiagonal_mul_reversal P]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localizedRadialDiagonal, mirroredLocalizedOperator, grammarReversalMatrix,
      RhGap.blockRadialCrossOperator, Matrix.mul_apply, Fin.sum_univ_two]

/-- **R12, correctly typed.** Grammatical reversal is an internal natural symmetry of the
same actual transformed operator iff acting before or after that SAME operator gives the same
morphism.  No branch equality occurs in the definition. -/
def ActualGrammarReversalNaturality {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) : Prop :=
  grammarReversalMatrix * P.operator = P.operator * grammarReversalMatrix

/-- Internal R12 is exactly the assertion that the mirrored transformed operator can be
identified with the direct transformed operator.  This theorem makes explicit why ordinary
mirror functoriality cannot prove R12: it naturally lands in `T_{-d}`, not `T_d`. -/
theorem actualGrammarReversalNaturality_iff_mirroredOperator_eq {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ActualGrammarReversalNaturality P ↔ mirroredLocalizedOperator P = P.operator := by
  constructor
  · intro h
    have hmirror := actualMirrorNaturality P
    have hright : mirroredLocalizedOperator P * grammarReversalMatrix
        = P.operator * grammarReversalMatrix := hmirror.symm.trans h
    have hcancel := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M * grammarReversalMatrix) hright
    simpa [Matrix.mul_assoc, grammarReversalMatrix_sq] using hcancel
  · intro hEq
    unfold ActualGrammarReversalNaturality
    rw [actualMirrorNaturality P, hEq]

/-- Matrix commutation is equivalent to equality of the two oriented operator entries.  This
is a theorem, not the definition of naturality. -/
theorem actualGrammarReversalNaturality_iff_orientedEntries {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ActualGrammarReversalNaturality P ↔ P.operator 0 1 = P.operator 1 0 := by
  unfold ActualGrammarReversalNaturality
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    have h10eq01 : P.operator 1 0 = P.operator 0 1 := by
      simpa [grammarReversalMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h00
    exact h10eq01.symm
  · intro h
    have hdiag00 : P.operator 0 0 = 0 := by
      rw [localizedOperator_eq_radialDiagonal_mul_reversal P]
      simp [localizedRadialDiagonal, grammarReversalMatrix,
        Matrix.mul_apply, Fin.sum_univ_two]
    have hdiag11 : P.operator 1 1 = 0 := by
      rw [localizedOperator_eq_radialDiagonal_mul_reversal P]
      simp [localizedRadialDiagonal, grammarReversalMatrix,
        Matrix.mul_apply, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [grammarReversalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        h, hdiag00, hdiag11]

/-- Force audit of the actual matrix commutator: R12 on one localized partnership is exactly
criticality of its same true member. -/
theorem actualGrammarReversalNaturality_iff_critical {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ActualGrammarReversalNaturality P ↔ (P.zero : ℂ).re = 1 / 2 := by
  rw [actualGrammarReversalNaturality_iff_orientedEntries]
  change
    (RhGap.BlockCrossOperator P.block (P.zero : ℂ) 0 1
      = RhGap.BlockCrossOperator P.block (P.zero : ℂ) 1 0)
      ↔ (P.zero : ℂ).re = 1 / 2
  exact RhGap.blockCrossOperator_orientedFidelity_iff_critical P.block (P.zero : ℂ)

namespace MasterOffLineSemanticCase

variable {T : ℝ} (C : MasterOffLineSemanticCase T)

/-- R12 on the exact master case, expressed only as matrix commutation. -/
def R12MatrixNaturality : Prop := ActualGrammarReversalNaturality C.partnership

/-- The exact master R12 commutator is discriminating. -/
theorem R12MatrixNaturality_iff_critical :
    C.R12MatrixNaturality ↔ (C.zero : ℂ).re = 1 / 2 := by
  rw [R12MatrixNaturality,
    actualGrammarReversalNaturality_iff_critical C.partnership,
    C.partnership_zero]

/-- Hence the chosen off-line contradiction case cannot satisfy matrix naturality unless an
independent producer supplies the contradiction. -/
theorem not_R12MatrixNaturality_from_offLine : ¬ C.R12MatrixNaturality := by
  intro h
  exact C.offLine (C.R12MatrixNaturality_iff_critical.mp h)

end MasterOffLineSemanticCase

#print axioms RhGap.SemanticTransportClosure20260821.grammarReversalMatrix_sq
#print axioms RhGap.SemanticTransportClosure20260821.localizedOperator_eq_radialDiagonal_mul_reversal
#print axioms RhGap.SemanticTransportClosure20260821.localizedOperator_sq_eq_one
#print axioms RhGap.SemanticTransportClosure20260821.grammarReversal_conjugates_radialLift
#print axioms RhGap.SemanticTransportClosure20260821.actualMirrorNaturality
#print axioms RhGap.SemanticTransportClosure20260821.actualGrammarReversalNaturality_iff_mirroredOperator_eq
#print axioms RhGap.SemanticTransportClosure20260821.actualGrammarReversalNaturality_iff_orientedEntries
#print axioms RhGap.SemanticTransportClosure20260821.actualGrammarReversalNaturality_iff_critical

end RhGap.SemanticTransportClosure20260821
