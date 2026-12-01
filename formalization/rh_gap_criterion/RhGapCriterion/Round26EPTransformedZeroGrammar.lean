/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DIChi3SpectralSeparation
import RhGapCriterion.Round26DECoboundaryCauchy

/-!
# Round 26-EP — transformed zero grammar

This module corrects the representation of the zero-side grammar without changing the
canonical prime grammar.  The zero-side object is the prime `Transform6` skeleton lifted by
the complex tower character.

No RH statement, critical-line assumption, normality, boundedness or energy estimate appears
here.  The purpose is to keep, on the SAME edge, the discrete orientation and the complex
spectral transport that carries both `Re rho - 1/2` and `Im rho`.

The terminal observation already present in the repository is also re-exposed explicitly:
vanishing of the sector coboundary coordinate forces equality of the oriented `tau15` and
`tau51` components.  The next analytic task is therefore to upgrade the already-compiled
pointwise convergence of the arithmetic coboundary channel on `Re s > 0` to a locally uniform
/ holomorphic continuation, then weld the resulting oriented sector residues to the current
true-zero cross operator.
-/

open Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-- A zero-side grammar vertex: the canonical prime state together with the full complex tower
character at that prime scale.  The first coordinate is the old grammar skeleton; the second
coordinate is the information that the old reconstructed grammar forgot. -/
structure TransformedZeroGrammarVertex where
  state : ℝ
  character : ℂ

/-- Canonical transformed vertex at prime index `n`. -/
noncomputable def transformedZeroGrammarVertex (rho : ℂ) (n : ℕ) :
    TransformedZeroGrammarVertex where
  state := grammarPrimeStateChi3 n
  character := towerCharacter (p n : ℝ) rho

@[simp] theorem transformedZeroGrammarVertex_state (rho : ℂ) (n : ℕ) :
    (transformedZeroGrammarVertex rho n).state = grammarPrimeStateChi3 n := rfl

@[simp] theorem transformedZeroGrammarVertex_character (rho : ℂ) (n : ℕ) :
    (transformedZeroGrammarVertex rho n).character = towerCharacter (p n : ℝ) rho := rfl

/-- Multiplicative spectral cocycle between two positive scales, written in logarithmic
coordinates.  On consecutive prime scales this is the transformed zero-side edge gap. -/
noncomputable def transformedZeroScaleCocycle (rho : ℂ) (P Q : ℝ) : ℂ :=
  Complex.exp (-(rho - 1 / 2) * (((Real.log Q - Real.log P : ℝ) : ℂ)))

/-- Prime-edge instance of the transformed cocycle. -/
noncomputable def transformedZeroEdgeCocycle (rho : ℂ) (n : ℕ) : ℂ :=
  transformedZeroScaleCocycle rho (p n : ℝ) (p (n + 1) : ℝ)

/-- The cocycle is literally the ratio of the two tower characters. -/
theorem transformedZeroScaleCocycle_eq_towerCharacter_ratio
    (rho : ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    transformedZeroScaleCocycle rho P Q
      = towerCharacter Q rho / towerCharacter P rho := by
  unfold transformedZeroScaleCocycle towerCharacter
  rw [cpow_ofReal_pos_eq_exp hQ, cpow_ofReal_pos_eq_exp hP, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Exact path composition: transformed grammar patterns carry a multiplicative cocycle. -/
theorem transformedZeroScaleCocycle_comp
    (rho : ℂ) (P Q R : ℝ) :
    transformedZeroScaleCocycle rho P R
      = transformedZeroScaleCocycle rho P Q * transformedZeroScaleCocycle rho Q R := by
  unfold transformedZeroScaleCocycle
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem transformedZeroScaleCocycle_self (rho : ℂ) (P : ℝ) :
    transformedZeroScaleCocycle rho P P = 1 := by
  simp [transformedZeroScaleCocycle]

/-- One oriented edge of the transformed zero grammar.  No modulus or square is taken. -/
noncomputable def transformedZeroOrientedEdge
    (rho : ℂ) (tau : Transform6) (n : ℕ) : ℂ :=
  (grammarTransformIndicator tau n : ℂ) * transformedZeroEdgeCocycle rho n

/-- The difference of the two cross orientations keeps the SIGNED grammatical coboundary and
multiplies it by the full complex zero-side cocycle.  This is the information destroyed by the
historical squaring `cross = (Delta phi)^2`. -/
theorem transformedZero_tau15_sub_tau51
    (rho : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    transformedZeroOrientedEdge rho Transform6.tau15 n
      - transformedZeroOrientedEdge rho Transform6.tau51 n
      =
    (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ) : ℝ) : ℂ)
      * transformedZeroEdgeCocycle rho n := by
  unfold transformedZeroOrientedEdge
  calc
    (grammarTransformIndicator Transform6.tau15 n : ℂ)
          * transformedZeroEdgeCocycle rho n
        - (grammarTransformIndicator Transform6.tau51 n : ℂ)
          * transformedZeroEdgeCocycle rho n
        =
      ((grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * transformedZeroEdgeCocycle rho n := by
          push_cast
          ring
    _ =
      (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
          - (grammarPotentialV2 (p n % 6) : ℝ) : ℝ) : ℂ)
        * transformedZeroEdgeCocycle rho n := by
          rw [grammar_tau15_sub_tau51_eq_potential_coboundary hn]

/-- The sum of the two cross orientations is the old unsigned cross coordinate times the same
complex cocycle.  Together with `transformedZero_tau15_sub_tau51`, this gives the exact
orientation-preserving lift of the historical cross channel. -/
theorem transformedZero_tau15_add_tau51
    (rho : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    transformedZeroOrientedEdge rho Transform6.tau15 n
      + transformedZeroOrientedEdge rho Transform6.tau51 n
      =
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
      * transformedZeroEdgeCocycle rho n := by
  unfold transformedZeroOrientedEdge
  calc
    (grammarTransformIndicator Transform6.tau15 n : ℂ)
          * transformedZeroEdgeCocycle rho n
        + (grammarTransformIndicator Transform6.tau51 n : ℂ)
          * transformedZeroEdgeCocycle rho n
        =
      ((grammarTransformIndicator Transform6.tau15 n
          + grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * transformedZeroEdgeCocycle rho n := by
          push_cast
          ring
    _ =
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        * transformedZeroEdgeCocycle rho n := by
          rw [grammar_tau15_add_tau51_eq_cross hn]

/-- Terminal algebra already available in the historical sector layer: once the ACTUAL
arithmetic/meromorphic sector residue vector has zero coboundary coordinate, the two oriented
cross residues are equal.  No chi3 or global-coordinate hypothesis is needed for this equality. -/
theorem transformedZero_oriented_sector_eq_of_coboundary_zero
    {r : Transform6 → ℂ}
    (hcob : sectorCoboundaryCoord r = 0) :
    r Transform6.tau15 = r Transform6.tau51 :=
  sector_tau15_eq_tau51_of_coboundary_zero hcob

/-!
The next theorem is intentionally NOT declared here:

`actual_oriented_sector_coboundary_residue_zero`.

Its mathematical content is now sharply isolated:

1. start from the real arithmetic `tau15 - tau51` series;
2. use the compiled finite coboundary identity;
3. upgrade `coboundaryChannel_cauchySeq` from pointwise convergence on `Re s > 0` to locally
   uniform convergence / holomorphy;
4. identify that holomorphic continuation with the actual difference of the two oriented
   sector continuations;
5. conclude zero residue for the coboundary coordinate;
6. apply `transformedZero_oriented_sector_eq_of_coboundary_zero`;
7. weld those equal residues to the two entries of the true-zero cross operator.

This is the current priority route to `orientedFidelitySurface`.
-/

end RhGap

#check RhGap.transformedZeroGrammarVertex
#check RhGap.transformedZeroScaleCocycle
#check RhGap.transformedZeroScaleCocycle_eq_towerCharacter_ratio
#check RhGap.transformedZeroScaleCocycle_comp
#check RhGap.transformedZero_tau15_sub_tau51
#check RhGap.transformedZero_tau15_add_tau51
#check RhGap.transformedZero_oriented_sector_eq_of_coboundary_zero
#check RhGap.coboundaryChannel_cauchySeq
#check RhGap.exists_coboundaryChannel_limit
