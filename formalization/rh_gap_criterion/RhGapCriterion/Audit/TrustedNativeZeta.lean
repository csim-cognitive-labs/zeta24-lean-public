/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Trusted native-zeta statement layer for the RH program

This file is deliberately independent of `RhGapCriterion` proof modules.  It imports Mathlib
only and defines the native zeta objects used by the semantic audit directly from Mathlib's
`riemannZeta` and `analyticOrderAt`.

Unlike a traditional challenge file, it contains NO `sorry`: statements to be checked are
encoded as `Prop` definitions.  Solution/bridge modules must prove those propositions from the
project development.  This makes the statement layer independently readable while preserving
the project-wide zero-sorry invariant.

The purpose is statement trust, not a second proof of RH.
-/

open scoped BigOperators ComplexConjugate
open Complex Set

noncomputable section

namespace RhGapTrusted

/-- A nontrivial zeta zero stated only with Mathlib-native objects. -/
def IsNontrivialZero (rho : ℂ) : Prop :=
  riemannZeta rho = 0 ∧ 0 < rho.re ∧ rho.re < 1

/-- Native multiplicity via Mathlib's analytic order. -/
def zeroMult (rho : ℂ) : ℕ :=
  (analyticOrderAt riemannZeta rho).toNat

/-- Positive-ordinate strict cutoff used by the active same-cutoff strategy. -/
def zerosPosBelow (T : ℝ) : Set ℂ :=
  {rho | IsNontrivialZero rho ∧ 0 < rho.im ∧ rho.im < T}

/-- Critical-line members of the same cutoff. -/
def zerosLinePosBelow (T : ℝ) : Set ℂ :=
  zerosPosBelow T ∩ {rho | rho.re = 1 / 2}

/-- Strict-right-half members of the same cutoff. -/
def zerosRightPosBelow (T : ℝ) : Set ℂ :=
  zerosPosBelow T ∩ {rho | 1 / 2 < rho.re}

/-- Total multiplicity in the positive-height cutoff. -/
def Ncount (T : ℝ) : ℕ :=
  ∑ᶠ rho ∈ zerosPosBelow T, zeroMult rho

/-- Critical-line multiplicity in the same cutoff. -/
def Nline (T : ℝ) : ℕ :=
  ∑ᶠ rho ∈ zerosLinePosBelow T, zeroMult rho

/-- Strict-right-half multiplicity in the same cutoff. -/
def Wright (T : ℝ) : ℕ :=
  ∑ᶠ rho ∈ zerosRightPosBelow T, zeroMult rho

/-- Weighted right-half radial defect in native finite-sum notation. -/
def Dright (T : ℝ) : ℝ :=
  ∑ᶠ rho ∈ zerosRightPosBelow T,
    (rho.re - 1 / 2) * (zeroMult rho : ℝ)

/-- Trusted statement corresponding to the same-object reflection partition R12. -/
def R12PartitionStatement (T : ℝ) : Prop :=
  Ncount T = Nline T + 2 * Wright T

/-- Trusted statement corresponding to the strict barycentric inequality C8. -/
def C8BarycentricStatement (T : ℝ) : Prop :=
  (zerosRightPosBelow T).Nonempty →
    0 < Dright T ∧ Dright T < (1 / 2 : ℝ) * (Wright T : ℝ)

/-- The exact mirror map used by the semantic strategy, stated without project wrappers. -/
def mirror (rho : ℂ) : ℂ := 1 - conj rho

/-- Trusted mirror geometry statement.  It is only a proposition here, not assumed or proved. -/
def MirrorGeometryStatement (rho : ℂ) : Prop :=
  IsNontrivialZero rho →
    IsNontrivialZero (mirror rho) ∧
    (mirror rho).im = rho.im ∧
    (mirror rho).re - 1 / 2 = -(rho.re - 1 / 2)

end RhGapTrusted
