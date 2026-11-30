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
# Finite grammatical skeleton — semantic rebuild 2026-08-21

Minimal independent model of the two-state prime grammar used by the transformed-transport
strategy.  No zeta or historical RH module is imported.
-/

namespace RhGap.SemanticTransportClosure20260821

/-- The two primitive grammatical states. -/
inductive GrammarState
  | minus
  | plus
  deriving DecidableEq, Repr

/-- Grammatical sign coordinate. -/
def grammarSign : GrammarState → ℤ
  | .minus => -1
  | .plus => 1

/-- Reversal of the primitive state. -/
def flipState : GrammarState → GrammarState
  | .minus => .plus
  | .plus => .minus

@[simp] theorem flipState_involutive (s : GrammarState) : flipState (flipState s) = s := by
  cases s <;> rfl

@[simp] theorem grammarSign_flip (s : GrammarState) :
    grammarSign (flipState s) = - grammarSign s := by
  cases s <;> norm_num [flipState, grammarSign]

/-- Four primitive transitions of the two-state grammar. -/
inductive GrammarTransition
  | stayMinus
  | minusToPlus
  | plusToMinus
  | stayPlus
  deriving DecidableEq, Repr

/-- Transition determined by two successive states. -/
def transitionOf : GrammarState → GrammarState → GrammarTransition
  | .minus, .minus => .stayMinus
  | .minus, .plus  => .minusToPlus
  | .plus, .minus  => .plusToMinus
  | .plus, .plus   => .stayPlus

/-- Reversal exchanges the two oriented change transitions and fixes the two stays up to state
flip. -/
def reverseTransition : GrammarTransition → GrammarTransition
  | .stayMinus => .stayPlus
  | .minusToPlus => .plusToMinus
  | .plusToMinus => .minusToPlus
  | .stayPlus => .stayMinus

@[simp] theorem reverseTransition_involutive (t : GrammarTransition) :
    reverseTransition (reverseTransition t) = t := by
  cases t <;> rfl

/-- Reversing both endpoint states reverses the transition. -/
theorem transitionOf_flipped (a b : GrammarState) :
    transitionOf (flipState a) (flipState b) = reverseTransition (transitionOf a b) := by
  cases a <;> cases b <;> rfl

/-- A three-member return block: entry and exit agree, with an internal pivot. -/
structure ReturnBlock where
  entry : GrammarState
  pivot : GrammarState
  exit : GrammarState
  returnLaw : exit = entry

/-- Canonical changing return `minus -> plus -> minus`. -/
def splitReturnBlock : ReturnBlock where
  entry := .minus
  pivot := .plus
  exit := .minus
  returnLaw := rfl

@[simp] theorem splitReturn_incoming :
    transitionOf splitReturnBlock.entry splitReturnBlock.pivot
      = GrammarTransition.minusToPlus := rfl

@[simp] theorem splitReturn_outgoing :
    transitionOf splitReturnBlock.pivot splitReturnBlock.exit
      = GrammarTransition.plusToMinus := rfl

/-- The two change orientations in the canonical return are exact reverses. -/
theorem splitReturn_orientations_reverse :
    reverseTransition
        (transitionOf splitReturnBlock.entry splitReturnBlock.pivot)
      = transitionOf splitReturnBlock.pivot splitReturnBlock.exit := by
  rfl

/-- Odd harmonic support remembers the positive grammatical state. -/
def oddStageSupport (s : GrammarState) : Prop := s = .plus

/-- Even harmonic support is universal. -/
def evenStageSupport (_s : GrammarState) : Prop := True

@[simp] theorem oddStageSupport_minus : ¬ oddStageSupport GrammarState.minus := by
  simp [oddStageSupport]

@[simp] theorem oddStageSupport_plus : oddStageSupport GrammarState.plus := by
  rfl

@[simp] theorem evenStageSupport_all (s : GrammarState) : evenStageSupport s := by
  trivial

/-- Odd support is faithful to the two-state grammar: equal odd-support truth values force equal
states. -/
theorem oddStageSupport_faithful {a b : GrammarState}
    (h : oddStageSupport a ↔ oddStageSupport b) : a = b := by
  cases a <;> cases b <;> simp [oddStageSupport] at h ⊢

/-- The canonical return has support pattern `false, true, false` on odd stages. -/
theorem splitReturn_odd_support_pattern :
    ¬ oddStageSupport splitReturnBlock.entry ∧
    oddStageSupport splitReturnBlock.pivot ∧
    ¬ oddStageSupport splitReturnBlock.exit := by
  simp [splitReturnBlock, oddStageSupport]

/-- The same return has universal support at even stages. -/
theorem splitReturn_even_support_pattern :
    evenStageSupport splitReturnBlock.entry ∧
    evenStageSupport splitReturnBlock.pivot ∧
    evenStageSupport splitReturnBlock.exit := by
  simp [evenStageSupport]

#print axioms RhGap.SemanticTransportClosure20260821.flipState_involutive
#print axioms RhGap.SemanticTransportClosure20260821.transitionOf_flipped
#print axioms RhGap.SemanticTransportClosure20260821.splitReturn_orientations_reverse
#print axioms RhGap.SemanticTransportClosure20260821.oddStageSupport_faithful

end RhGap.SemanticTransportClosure20260821
