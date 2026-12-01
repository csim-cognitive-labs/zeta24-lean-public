/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.TrueZeroMemberReflection

/-!
# Scientific rebuild — the exact return fracture

The prime grammar is immutable.  OFF does not modify any prime, gap, transition or pattern.
The only possible fracture is between:

* a return of the canonical PRIME grammatical factor; and
* the member-sensitive reflection carried by the SAME genuine zeta zero.

This file makes those two propositions explicit and proves the exact OFF consequence.  It does
NOT add the missing implication between them as an assumption.  Codex must attempt to derive
that implication only from the von-Mangoldt reconstruction if the semantic proof really contains
it.
-/

open Real Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Return of the actual prime grammatical factor on a nonempty block. -/
def PrimeGrammarReturn (M N : ℕ) : Prop :=
  (∏ n ∈ Finset.Ico M N, (1 - 2 * RhGap.cross n)) = 1

/-- Return of the member-sensitive grammatical reflection of the SAME genuine zero. -/
def MemberReflectionReturn
    (M N : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Prop :=
  ‖memberGrammarReflection M N rho‖ = 1

/-- The member-sensitive return is exactly criticality on any nontrivial prime block. -/
theorem memberReflectionReturn_iff_critical
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    MemberReflectionReturn M N rho ↔ (rho : ℂ).re = 1 / 2 := by
  unfold MemberReflectionReturn
  rw [memberGrammarReflection_eq_tower hM (Nat.le_of_lt hMN) rho]
  exact RhGap.norm_twistedTower_ratio_eq_one_iff hMN (rho : ℂ)

/-- A genuine OFF zero therefore cannot have member-sensitive return on a nontrivial block. -/
theorem trueOffLine_memberReflection_doesNotReturn
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ¬ MemberReflectionReturn M N rho := by
  intro h
  exact hoff ((memberReflectionReturn_iff_critical hM hMN rho).mp h)

/-- Exact semantic fracture: the actual prime grammar may return, while a genuine OFF member's
reflection does not.  The prime side is unchanged. -/
theorem trueOffLine_primeReturn_reflectionFracture
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2)
    (hret : PrimeGrammarReturn M N) :
    PrimeGrammarReturn M N ∧ ¬ MemberReflectionReturn M N rho :=
  ⟨hret, trueOffLine_memberReflection_doesNotReturn hM hMN rho hoff⟩

/-- The semantic closure obligation, named only as a TEST TARGET.

It says: whenever the actual von-Mangoldt-determined prime grammar returns, the reflection of
EVERY genuine zero belonging to that same canonical source returns with it.

IMPORTANT: this is not an axiom and no theorem in this file assumes it.  The final Codex audit
must either derive it from the exact zero -> von Mangoldt -> prime grammar construction or expose
the first definition that prevents such a derivation. -/
def VonMangoldtForcesMemberReflectionReturn : Prop :=
  ∀ (M N : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}),
    2 ≤ M → M < N → PrimeGrammarReturn M N → MemberReflectionReturn M N rho

/-- If the von-Mangoldt/member-return lock is independently derived, every genuine nontrivial
zero is critical.  This theorem is only a consequence audit; the lock is NOT proved here. -/
theorem memberReturnLock_forces_all_true_zeros_critical
    (hlock : VonMangoldtForcesMemberReflectionReturn) :
    ∀ (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
      (M N : ℕ), 2 ≤ M → M < N → PrimeGrammarReturn M N →
      (rho : ℂ).re = 1 / 2 := by
  intro rho M N hM hMN hret
  exact (memberReflectionReturn_iff_critical hM hMN rho).mp
    (hlock M N rho hM hMN hret)

/-- Anti-falsification: under a genuine OFF witness and an actual prime return, any alleged
proof of the lock immediately contradicts the exact member-sensitive Tower calculation. -/
theorem offLine_refutes_unjustified_memberReturnLock
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2)
    (hret : PrimeGrammarReturn M N) :
    ¬ VonMangoldtForcesMemberReflectionReturn := by
  intro hlock
  have hmember := hlock M N rho hM hMN hret
  exact (trueOffLine_memberReflection_doesNotReturn hM hMN rho hoff) hmember

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.memberReflectionReturn_iff_critical
#print axioms RhGap.ScientificRebuild20260828.trueOffLine_memberReflection_doesNotReturn
#print axioms RhGap.ScientificRebuild20260828.trueOffLine_primeReturn_reflectionFracture
#print axioms RhGap.ScientificRebuild20260828.memberReturnLock_forces_all_true_zeros_critical
#print axioms RhGap.ScientificRebuild20260828.offLine_refutes_unjustified_memberReturnLock
