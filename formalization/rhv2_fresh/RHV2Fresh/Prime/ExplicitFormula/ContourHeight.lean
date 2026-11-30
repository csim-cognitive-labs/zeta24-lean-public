/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.ZeroSource
import RHV2Fresh.Zeta.FixedBandZeroCount

/-!
# RHV2 Fresh — safe contour heights for the symmetric Perron rectangle

Authority: `docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §70.

The symmetric truncation of the explicit formula compares a finite residue sum
over the zeros with `|Im rho| < H` against the master's zero window
`|Im rho| <= H`.  The two differ exactly on the zeros sitting *on* the
horizontal sides of the contour.  That mismatch must not be removed by
assuming it away: the contour height is auxiliary data of the *proof*, so it
is legitimate — and necessary — to choose it off the finitely many zero
ordinates of the band.

Here `Classical.choose` selects a contour height, never the canonical state of
a member.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Filter Set

/-- Ordinates (in absolute value) of the genuine zeros of the band
`|Im rho| <= rCutoff`.  A finite set, because the band carries finitely many
genuine zeros. -/
noncomputable def finsetZeroOrdinatesUpTo (rCutoff : ℝ) : Finset ℝ :=
  (finsetSymmetricZeroWindow rCutoff).image (fun cPoint => |cPoint.im|)

theorem thm_mem_finsetZeroOrdinatesUpTo
    {rCutoff rOrdinate : ℝ} :
    rOrdinate ∈ finsetZeroOrdinatesUpTo rCutoff ↔
      ∃ cPoint : ℂ, PIsNonTrivialZetaZero cPoint ∧
        |cPoint.im| ≤ rCutoff ∧ |cPoint.im| = rOrdinate := by
  classical
  simp only [finsetZeroOrdinatesUpTo, Finset.mem_image,
    thm_mem_finsetSymmetricZeroWindow]
  constructor
  · rintro ⟨cPoint, ⟨hGenuine, hBand⟩, hEq⟩
    exact ⟨cPoint, hGenuine, hBand, hEq⟩
  · rintro ⟨cPoint, hGenuine, hBand, hEq⟩
    exact ⟨cPoint, ⟨hGenuine, hBand⟩, hEq⟩

/-- **A safe height exists in every unit band.**  The open interval
`(R, R+1)` is infinite, so it cannot be swallowed by the finite set of zero
ordinates of the band `|Im rho| <= R + 1`. -/
theorem thm_exists_safeContourHeight (R : ℝ) :
    ∃ rHeight : ℝ,
      R < rHeight ∧ rHeight < R + 1 ∧
        rHeight ∉ finsetZeroOrdinatesUpTo (R + 1) := by
  classical
  have hInfinite : (Set.Ioo R (R + 1)).Infinite :=
    Set.Ioo_infinite (by linarith)
  obtain ⟨rHeight, hMem, hNot⟩ :=
    hInfinite.exists_notMem_finset (finsetZeroOrdinatesUpTo (R + 1))
  exact ⟨rHeight, hMem.1, hMem.2, hNot⟩

/-- **The universal contour separation constant.**  Fixed once, globally, as
the constant produced by `thm_exists_separatedContourHeight`. -/
noncomputable def rContourSeparationConstant : ℝ :=
  Classical.choose thm_exists_separatedContourHeight

theorem thm_contourSeparationConstant_pos : 0 < rContourSeparationConstant :=
  (Classical.choose_spec thm_exists_separatedContourHeight).1

/-- **A safe height that is ALSO quantitatively separated, valid for every
`R`.**  For `R >= 4` this is exactly `thm_exists_separatedContourHeight`,
together with the fact that a height separated from every ordinate at
distance `>= c / log R > 0` cannot itself be an ordinate. For `R < 4` the
quantitative clause is vacuous and the plain `thm_exists_safeContourHeight`
suffices. -/
theorem thm_exists_separatedSafeContourHeight (R : ℝ) :
    ∃ rHeight : ℝ,
      R < rHeight ∧ rHeight < R + 1 ∧
      rHeight ∉ finsetZeroOrdinatesUpTo (R + 1) ∧
      (4 ≤ R → ∀ p : ℂ, PIsNonTrivialZetaZero p → |p.im| ≤ R + 1 →
        rContourSeparationConstant / Real.log R ≤ |(rHeight - |p.im|)|) := by
  by_cases hR4 : 4 ≤ R
  · -- Ascribe the explicit type (folded through `rContourSeparationConstant`)
    -- so later atoms match syntactically for `linarith`.
    have hHex : ∃ H : ℝ, R < H ∧ H < R + 1 ∧
        ∀ p : ℂ, PIsNonTrivialZetaZero p → |p.im| ≤ R + 1 →
          rContourSeparationConstant / Real.log R ≤ |(H - |p.im|)| :=
      (Classical.choose_spec thm_exists_separatedContourHeight).2 R hR4
    obtain ⟨H, hHgt, hHlt, hHall⟩ := hHex
    have hlogRpos : 0 < Real.log R := Real.log_pos (by linarith)
    refine ⟨H, hHgt, hHlt, ?_, fun _ => hHall⟩
    intro hMem
    rw [thm_mem_finsetZeroOrdinatesUpTo] at hMem
    obtain ⟨cPoint, hGenuine, hBand, hEq⟩ := hMem
    have hSep := hHall cPoint hGenuine hBand
    rw [hEq, sub_self, abs_zero] at hSep
    have hPos : 0 < rContourSeparationConstant / Real.log R :=
      div_pos thm_contourSeparationConstant_pos hlogRpos
    linarith
  · obtain ⟨H, hHgt, hHlt, hHnotMem⟩ := thm_exists_safeContourHeight R
    exact ⟨H, hHgt, hHlt, hHnotMem, fun hR4' => absurd hR4' hR4⟩

/-- **The safe contour height at level `R`.**  Auxiliary contour data, chosen
off the zero ordinates and — for `R >= 4` — quantitatively separated from
every genuine zero ordinate at height `<= R + 1`; it is not a canonical
object of any member. -/
noncomputable def rSafeContourHeight (R : ℝ) : ℝ :=
  Classical.choose (thm_exists_separatedSafeContourHeight R)

theorem thm_safeContourHeight_gt (R : ℝ) :
    R < rSafeContourHeight R :=
  (Classical.choose_spec (thm_exists_separatedSafeContourHeight R)).1

theorem thm_safeContourHeight_lt (R : ℝ) :
    rSafeContourHeight R < R + 1 :=
  (Classical.choose_spec (thm_exists_separatedSafeContourHeight R)).2.1

theorem thm_safeContourHeight_notMem (R : ℝ) :
    rSafeContourHeight R ∉ finsetZeroOrdinatesUpTo (R + 1) :=
  (Classical.choose_spec (thm_exists_separatedSafeContourHeight R)).2.2.1

/-- **The safe contour height is quantitatively separated from every genuine
zero ordinate of the fixed band, for `R >= 4`.** -/
theorem thm_safeContourHeight_separated {R : ℝ} (hR : 4 ≤ R)
    {p : ℂ} (hp : PIsNonTrivialZetaZero p) (hBand : |p.im| ≤ R + 1) :
    rContourSeparationConstant / Real.log R ≤ |(rSafeContourHeight R - |p.im|)| :=
  (Classical.choose_spec (thm_exists_separatedSafeContourHeight R)).2.2.2 hR p hp hBand

/-- **No genuine zero sits on the horizontal sides of the safe contour.**
This is the statement that removes the `|Im rho| = H` mismatch between the
finite residue set and the master's symmetric zero window. -/
theorem thm_safeContourHeight_ne_zeroOrdinate
    (R : ℝ) {cPoint : ℂ} (hGenuine : PIsNonTrivialZetaZero cPoint) :
    |cPoint.im| ≠ rSafeContourHeight R := by
  intro hEq
  refine thm_safeContourHeight_notMem R ?_
  rw [thm_mem_finsetZeroOrdinatesUpTo]
  refine ⟨cPoint, hGenuine, ?_, hEq⟩
  rw [hEq]
  exact le_of_lt (thm_safeContourHeight_lt R)

/-- On the safe contour, `|Im rho| <= H` and `|Im rho| < H` select exactly the
same genuine zeros: the master's symmetric window and the finite pole set of
the rectangle coincide. -/
theorem thm_safeContourHeight_band_eq
    (R : ℝ) {cPoint : ℂ} (hGenuine : PIsNonTrivialZetaZero cPoint) :
    |cPoint.im| ≤ rSafeContourHeight R ↔
      |cPoint.im| < rSafeContourHeight R := by
  constructor
  · intro hLe
    exact lt_of_le_of_ne hLe
      (thm_safeContourHeight_ne_zeroOrdinate R hGenuine)
  · exact le_of_lt

/-- The safe heights are cofinal: the symmetric truncation really does grow. -/
theorem thm_safeContourHeight_tendsto_atTop :
    Tendsto rSafeContourHeight atTop atTop := by
  apply tendsto_atTop_mono (f := fun R : ℝ => R)
  · intro R
    exact le_of_lt (thm_safeContourHeight_gt R)
  · exact tendsto_id

/-- The safe left magnitude at contour height `H`: an odd natural number, so it
is never equal to `2(n+1)`, i.e. never the abscissa magnitude of a trivial zero. -/
noncomputable def rSafeLeftMagnitude (rHeight : ℝ) : ℝ :=
  2 * (⌊rHeight⌋₊ : ℝ) + 1

theorem thm_safeLeftMagnitude_pos (rHeight : ℝ) :
    0 < rSafeLeftMagnitude rHeight := by
  unfold rSafeLeftMagnitude
  have : (0:ℝ) ≤ (⌊rHeight⌋₊ : ℝ) := Nat.cast_nonneg _
  linarith

theorem thm_safeLeftMagnitude_gt (rHeight : ℝ) :
    rHeight < rSafeLeftMagnitude rHeight := by
  unfold rSafeLeftMagnitude
  rcases lt_or_ge rHeight 0 with hNeg | hNonneg
  · have : (0:ℝ) ≤ (⌊rHeight⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  · have hLt : rHeight < (⌊rHeight⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one rHeight
    have hNonnegFloor : (0:ℝ) ≤ (⌊rHeight⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith

theorem thm_safeLeftMagnitude_ne_trivialZeroAbscissa (rHeight : ℝ) (n : ℕ) :
    rSafeLeftMagnitude rHeight ≠ 2 * ((n : ℝ) + 1) := by
  unfold rSafeLeftMagnitude
  intro hEq
  have hEqNat : (2 * ⌊rHeight⌋₊ + 1 : ℕ) = (2 * n + 2 : ℕ) := by
    have : (2 * (⌊rHeight⌋₊:ℝ) + 1 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) := by push_cast; linarith [hEq]
    exact_mod_cast this
  omega

theorem thm_safeLeftMagnitude_tendsto_atTop :
    Filter.Tendsto rSafeLeftMagnitude Filter.atTop Filter.atTop := by
  apply tendsto_atTop_mono (f := fun R : ℝ => R)
  · intro R
    exact le_of_lt (thm_safeLeftMagnitude_gt R)
  · exact tendsto_id

/-- The safe left abscissa magnitude at truncation level `R`: composes the
safe contour height with the safe left magnitude, so it is never the
abscissa magnitude of a trivial zero and always strictly exceeds the safe
contour height itself. -/
noncomputable def rSafeLeftAbscissa (R : ℝ) : ℝ :=
  rSafeLeftMagnitude (rSafeContourHeight R)

theorem thm_safeLeftAbscissa_gt_safeContourHeight (R : ℝ) :
    rSafeContourHeight R < rSafeLeftAbscissa R :=
  thm_safeLeftMagnitude_gt (rSafeContourHeight R)

theorem thm_safeLeftAbscissa_ne_trivialZeroAbscissa (R : ℝ) (n : ℕ) :
    rSafeLeftAbscissa R ≠ 2 * ((n : ℝ) + 1) :=
  thm_safeLeftMagnitude_ne_trivialZeroAbscissa (rSafeContourHeight R) n

theorem thm_safeLeftAbscissa_tendsto_atTop :
    Filter.Tendsto rSafeLeftAbscissa Filter.atTop Filter.atTop :=
  thm_safeLeftMagnitude_tendsto_atTop.comp thm_safeContourHeight_tendsto_atTop

/-- **The geometric defect is removed.** A trivial zero's real part is never
equal to the negated safe left abscissa, i.e. the trivial zero never sits on
the left vertical side of the safe contour rectangle. -/
theorem thm_trivialZero_re_ne_safeLeftAbscissa (R : ℝ) (n : ℕ) :
    (-2 * ((n : ℝ) + 1)) ≠ -(rSafeLeftAbscissa R) := by
  intro hEq
  apply thm_safeLeftAbscissa_ne_trivialZeroAbscissa R n
  linarith

#check thm_exists_safeContourHeight
#check thm_safeContourHeight_ne_zeroOrdinate
#check thm_safeContourHeight_band_eq
#check thm_safeContourHeight_tendsto_atTop

end RHV2Fresh
