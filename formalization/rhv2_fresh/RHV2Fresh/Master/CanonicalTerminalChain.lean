/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.ZetaCanonicalTowerOutput
import RHV2Fresh.Master.CanonicalT1

/-!
# RHV2 V3 — one canonical object, two definitionally compatible views

The active route historically carried two representations of the same canonical
zeta/Tower object:

* `TCanonicalStateProducer` — member-indexed state view used by Bloc A;
* `TZetaCanonicalTowerOperator` — operator view used by the canonical
  projection/provenance modules.

This file identifies them without an adapter that changes member, kappa, span,
contacts or terminal cell.  The conversion is prime-free and every projection
below is the same object by reduction/extensionality.

No `sorry`, no `admit`, no new axiom.
-/

namespace RHV2Fresh

noncomputable section

namespace TCanonicalStateProducer

/-- Operator view of exactly the same member-owned states. -/
def toOperator (P : TCanonicalStateProducer) : TZetaCanonicalTowerOperator where
  kappa := fun z => (P.state z).kappa
  span := fun z => (P.state z).span
  span_pos := fun z => (P.state z).span_pos

@[simp] theorem toOperator_kappa
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.kappa z = P.kappa z := rfl

@[simp] theorem toOperator_span
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.span z = P.span z := rfl

@[simp] theorem toOperator_state
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.state z = P.state z := rfl

@[simp] theorem toOperator_contactMinus
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.contactMinus z = P.contactMinus z := rfl

@[simp] theorem toOperator_contactPlus
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.contactPlus z = P.contactPlus z := rfl

@[simp] theorem toOperator_cell
    (P : TCanonicalStateProducer) (z : TUpperNonTrivialZetaZero) :
    P.toOperator.cell z = P.terminalCell z := rfl

/-- T1 is literally the same proposition in both views. -/
theorem PT1_iff_toOperator_PCanonicalT1
    (P : TCanonicalStateProducer) :
    P.PT1 ↔ P.toOperator.PCanonicalT1 := Iff.rfl


/-- C3 is the same canonical prime in the producer and operator views. -/
theorem c3_eq_toOperator_c3
    (P : TCanonicalStateProducer) (hT1 : P.PT1)
    (z : TUpperNonTrivialZetaZero) :
    P.c3 hT1 z =
      P.toOperator.c3
        ((P.PT1_iff_toOperator_PCanonicalT1).mp hT1) z := by
  unfold TCanonicalStateProducer.c3 TZetaCanonicalTowerOperator.c3
  simp

/-- The canonical place/rank is likewise the same occurrence. -/
theorem c3Rank_eq_toOperator_c3Rank
    (P : TCanonicalStateProducer) (hT1 : P.PT1)
    (z : TUpperNonTrivialZetaZero) :
    P.c3Rank hT1 z =
      P.toOperator.c3Rank
        ((P.PT1_iff_toOperator_PCanonicalT1).mp hT1) z := by
  unfold TCanonicalStateProducer.c3Rank TZetaCanonicalTowerOperator.c3Rank
  simp

end TCanonicalStateProducer

namespace TZetaCanonicalTowerOperator

/-- Producer view of exactly the same canonical operator states. -/
def toStateProducer (O : TZetaCanonicalTowerOperator) : TCanonicalStateProducer where
  state := fun z => O.state z

@[simp] theorem toStateProducer_state
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) :
    O.toStateProducer.state z = O.state z := rfl

@[simp] theorem toStateProducer_toOperator
    (O : TZetaCanonicalTowerOperator) :
    O.toStateProducer.toOperator = O := by
  cases O
  rfl

end TZetaCanonicalTowerOperator

end

#check TCanonicalStateProducer.toOperator
#check TCanonicalStateProducer.toOperator_state
#check TCanonicalStateProducer.toOperator_contactMinus
#check TCanonicalStateProducer.toOperator_contactPlus
#check TCanonicalStateProducer.toOperator_cell
#check TCanonicalStateProducer.PT1_iff_toOperator_PCanonicalT1
#check TCanonicalStateProducer.c3_eq_toOperator_c3
#check TCanonicalStateProducer.c3Rank_eq_toOperator_c3Rank
#check TZetaCanonicalTowerOperator.toStateProducer

end RHV2Fresh
