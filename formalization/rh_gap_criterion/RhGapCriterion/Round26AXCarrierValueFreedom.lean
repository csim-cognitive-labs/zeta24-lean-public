/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26AXPsiConjugationRigidity

/-!
# Tour 10AX — value freedom of the 10AW window carriers (genericity test, section 5.B)

Tour 10AX section 5.B makes the genericity test mandatory: before a candidate law on a 10AW
carrier can be called a rigidity, the row `grammarVoiceStep ρ n ·` must be replaced by an
arbitrary `f : ℕ → ℂ` and the law re-checked.

This module runs that test **once and for all three carriers**, by isolating the exact way in
which each carrier depends on the row.

The result is uniform and negative:

> in `weightedRowWindow`, `canonicalFamilyMaskedWindow` and `canonicalPatternMaskedWindow`, the
> prime history controls only **which columns are retained**; the retained **values** are
> completely free.

Consequently no law that is provable without using the specific analytic shape of
`grammarVoiceStep` can forbid any value on those carriers — and therefore cannot contradict a
value produced by `hoff`.  This refutes, in one step, every candidate of the shape considered
in sections 5.A, 5.C and 6 that does not consume the closed form of the row.

Nothing here assumes RH, `Re ρ = 1/2`, `ReflectedChangeFamilyCompatibility` or
`PrimeSideLabelledEntryUniqueness`.
-/

noncomputable section

open Complex

namespace RhGap

/-! ## AX-E — the three carriers, with the row abstracted away

Each definition below is the 10AW carrier with the row replaced by an arbitrary `f : ℕ → ℂ`.
The prime-only selectors are kept **verbatim**. -/

/-- `weightedRowWindow` with an abstract row. -/
def genericRowWindow (f : ℕ → ℂ) (K : ℕ) : Fin K → ℂ :=
  fun k => f k.1

/-- `canonicalFamilyMaskedWindow` with an abstract row.  The mask is unchanged. -/
def genericFamilyMaskedWindow (f : ℕ → ℂ) (n K : ℕ) : Fin K → ℂ :=
  fun k => if gnat (n + k.1) % 6 = gnat n % 6 then f k.1 else 0

/-- `canonicalPatternMaskedWindow` with an abstract row.  The mask is unchanged. -/
def genericPatternMaskedWindow (f : ℕ → ℂ) (n K w : ℕ) : Fin K → ℂ :=
  fun k =>
    haveI := Classical.propDecidable
      (patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w)
    if patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w then f k.1 else 0

/-! ### The 10AW carriers are exactly these generic carriers at the canonical row -/

theorem weightedRowWindow_eq_generic
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    weightedRowWindow ρ n K = genericRowWindow (fun c => grammarVoiceStep ρ n c) K := rfl

theorem canonicalFamilyMaskedWindow_eq_generic
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    canonicalFamilyMaskedWindow ρ n K
      = genericFamilyMaskedWindow (fun c => grammarVoiceStep ρ n c) n K := rfl

theorem canonicalPatternMaskedWindow_eq_generic
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K w : ℕ) :
    canonicalPatternMaskedWindow ρ n K w
      = genericPatternMaskedWindow (fun c => grammarVoiceStep ρ n c) n K w := rfl

/-! ## AX-F — value freedom

The canonical realiser of an arbitrary prescribed window. -/

/-- The abstract row realising a prescribed vector `v` on the first `K` columns. -/
def rowOfVector {K : ℕ} (v : Fin K → ℂ) : ℕ → ℂ :=
  fun c => if h : c < K then v ⟨c, h⟩ else 0

@[simp] theorem rowOfVector_apply {K : ℕ} (v : Fin K → ℂ) (k : Fin K) :
    rowOfVector v k.1 = v k := by
  simp only [rowOfVector, dif_pos k.2]

/-- **`ROW_WINDOW_VALUE_FREEDOM`.**  The unmasked labelled window attains every vector.  The
prime history imposes nothing at all on its values. -/
theorem genericRowWindow_attains (K : ℕ) (v : Fin K → ℂ) :
    genericRowWindow (rowOfVector v) K = v := by
  funext k
  simp [genericRowWindow]

/-- **`FAMILY_MASKED_VALUE_FREEDOM`.**  On every column retained by the canonical family mask,
the value is exactly the freely prescribed one.  The mask selects columns; it never restricts
values. -/
theorem genericFamilyMaskedWindow_free_on_retained
    (n K : ℕ) (v : Fin K → ℂ) (k : Fin K)
    (hk : gnat (n + k.1) % 6 = gnat n % 6) :
    genericFamilyMaskedWindow (rowOfVector v) n K k = v k := by
  simp [genericFamilyMaskedWindow, hk]

/-- **`PATTERN_MASKED_VALUE_FREEDOM`.**  Same conclusion for the canonical pattern mask, at
every width `w`.  Conditioning on the exact prime pattern retains columns; it never restricts
the values carried by them. -/
theorem genericPatternMaskedWindow_free_on_retained
    (n K w : ℕ) (v : Fin K → ℂ) (k : Fin K)
    (hk : patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w) :
    genericPatternMaskedWindow (rowOfVector v) n K w k = v k := by
  simp only [genericPatternMaskedWindow, if_pos hk]
  exact rowOfVector_apply v k

/-! ## AX-G — consequence: no row-blind law can close the terminal contradiction

A "row-blind law" is any predicate on the carrier that is provable for an arbitrary row.  The
theorems below state exactly what such a law can and cannot do. -/

/-- **`ROW_BLIND_LAWS_ARE_VALUE_VACUOUS` (unmasked window).**  If a property `P` holds of the
labelled window for every row, then it holds of **every** vector.  A row-blind law therefore
excludes no value, and in particular cannot contradict a value forced by `hoff`. -/
theorem row_blind_law_forbids_nothing
    (K : ℕ) (P : (Fin K → ℂ) → Prop)
    (hlaw : ∀ f : ℕ → ℂ, P (genericRowWindow f K)) :
    ∀ v : Fin K → ℂ, P v := by
  intro v
  have := hlaw (rowOfVector v)
  rwa [genericRowWindow_attains K v] at this

/-- Same statement for an arbitrary vector functional: a row-blind law on any functional of the
labelled window — differences, second differences, `2×2` determinants, ratios, edge relations —
is a law about all of `Fin K → ℂ`, hence carries no information about `ρ`. -/
theorem row_blind_functional_law_forbids_nothing
    {α : Type*} (K : ℕ) (Φ : (Fin K → ℂ) → α) (Q : α → Prop)
    (hlaw : ∀ f : ℕ → ℂ, Q (Φ (genericRowWindow f K))) :
    ∀ v : Fin K → ℂ, Q (Φ v) :=
  fun v => row_blind_law_forbids_nothing K (fun u => Q (Φ u)) hlaw v

/-- **`PATTERN_ROUTE_GENERICITY_VERDICT`.**  For the pattern-conditioned carrier: a row-blind
law constrains only the retained-column pattern, never the values.  Formally, any prescribed
value vector is realised on every retained column by some row. -/
theorem pattern_route_values_unconstrained
    (n K w : ℕ) (v : Fin K → ℂ) :
    ∃ f : ℕ → ℂ, ∀ k : Fin K,
      patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w →
        genericPatternMaskedWindow f n K w k = v k :=
  ⟨rowOfVector v, fun k hk => genericPatternMaskedWindow_free_on_retained n K w v k hk⟩

/-- **`FAMILY_ROUTE_GENERICITY_VERDICT`.**  Identical verdict for the family-conditioned
carrier, including for several occurrences of one family taken in their canonical order: the
realiser below is a single row valid simultaneously at every retained column. -/
theorem family_route_values_unconstrained
    (n K : ℕ) (v : Fin K → ℂ) :
    ∃ f : ℕ → ℂ, ∀ k : Fin K,
      gnat (n + k.1) % 6 = gnat n % 6 →
        genericFamilyMaskedWindow f n K k = v k :=
  ⟨rowOfVector v, fun k hk => genericFamilyMaskedWindow_free_on_retained n K v k hk⟩

/-- **10AX CARRIER VERDICT, COMPILED.**  The three 10AW carriers factor through an abstract row
whose values are entirely free.  Any terminal contradiction must therefore consume the specific
analytic shape of `grammarVoiceStep` — the 10AV closed form — and cannot be obtained from the
window, family or pattern combinatorics alone. -/
theorem carrier_routes_require_row_specific_input
    (n K w : ℕ) (v : Fin K → ℂ) :
    (genericRowWindow (rowOfVector v) K = v) ∧
    (∀ k : Fin K, gnat (n + k.1) % 6 = gnat n % 6 →
      genericFamilyMaskedWindow (rowOfVector v) n K k = v k) ∧
    (∀ k : Fin K, patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w →
      genericPatternMaskedWindow (rowOfVector v) n K w k = v k) :=
  ⟨genericRowWindow_attains K v,
    fun k hk => genericFamilyMaskedWindow_free_on_retained n K v k hk,
    fun k hk => genericPatternMaskedWindow_free_on_retained n K w v k hk⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.weightedRowWindow_eq_generic
#print axioms RhGap.canonicalFamilyMaskedWindow_eq_generic
#print axioms RhGap.canonicalPatternMaskedWindow_eq_generic
#print axioms RhGap.genericRowWindow_attains
#print axioms RhGap.genericFamilyMaskedWindow_free_on_retained
#print axioms RhGap.genericPatternMaskedWindow_free_on_retained
#print axioms RhGap.row_blind_law_forbids_nothing
#print axioms RhGap.row_blind_functional_law_forbids_nothing
#print axioms RhGap.pattern_route_values_unconstrained
#print axioms RhGap.family_route_values_unconstrained
#print axioms RhGap.carrier_routes_require_row_specific_input
