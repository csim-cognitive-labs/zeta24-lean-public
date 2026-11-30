/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import Mathlib

/-!
# Aggregate-budget no-go interface

The external rank/trace tightness result motivates the following purely logical guardrail:
if two zero configurations have the same aggregate signature, no certificate which factors only
through that signature can distinguish them.  This file does not import the external repository
and does not claim that any particular project object has this signature; it formalizes the
information-loss principle used by the active methodology.
-/

noncomputable section

namespace RhGap

structure AggregateZeroSignature where
  traceMass : ℝ
  frobeniusMass : ℝ
  positiveIndexMass : ℝ
  multiplicityMass : ℝ
  deriving DecidableEq

/-- An observable is aggregate-only when it is literally a function of the aggregate signature. -/
def AggregateOnlyObservable (α : Type*) := AggregateZeroSignature → α

/-- Equal aggregate signatures are indistinguishable to every aggregate-only observable. -/
theorem aggregateOnly_blind
    {α : Type*} (obs : AggregateOnlyObservable α)
    {S₁ S₂ : AggregateZeroSignature}
    (h : S₁ = S₂) :
    obs S₁ = obs S₂ := by
  simp [h]

/-- Consequently an aggregate-only Boolean certificate cannot accept one of two equal-signature
configurations and reject the other. -/
theorem aggregateOnly_bool_no_separation
    (cert : AggregateOnlyObservable Bool)
    {S₁ S₂ : AggregateZeroSignature}
    (h : S₁ = S₂) :
    ¬ (cert S₁ = true ∧ cert S₂ = false) := by
  intro hsep
  have heq : cert S₁ = cert S₂ := aggregateOnly_blind cert h
  rw [hsep.1, hsep.2] at heq
  contradiction

#print axioms RhGap.aggregateOnly_blind
#print axioms RhGap.aggregateOnly_bool_no_separation

end RhGap
