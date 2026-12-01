/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.DirectTranscription
import RHV2Fresh.Master.Closure

/-!
# RHV2 Fresh — machine-checked audit of the closed-master certificate

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

`Master/DirectTranscription.lean` closes RH from a certificate
`TRHV2ClosedMaster` whose fields are exactly the master's I1 (canonical Tower
state `kappa,m`), T1 (unit prime count), M9 (grammar identity) and T2
(member-sensitive event correspondence).

This module does not add mathematics.  It *proves*, in the kernel, three
structural facts about that certificate, so that its status can be stated as a
theorem instead of an opinion:

* `thm_rhv2CoreSkeleton_inhabited` — the I1 and M9 fields carry no
  mathematical content: the record consisting of the canonical Tower state
  assignment together with the M9 grammar identity is inhabited by a constant
  address/span and by the definitional alias.  These are exactly the
  `HARDCODED_CANONICAL_OCCURRENCE` and `DEFINITIONAL_M9_ALIAS` defects.

* `thm_memberAttachedT2_implies_riemannHypothesis` — the T2 field *alone*,
  detached from the certificate (no Tower state, no T1, no M9), already
  produces `RiemannHypothesis`.

* `thm_closedMaster_rh_factors_through_t2` — consequently the certificate's
  I1/T1/M9 fields are inert on the terminal route: RH is obtained from `t2`
  alone.

Together these say that `TRHV2ClosedMaster` is not a transcription of the
master chain but a single RH-strength premise, and therefore cannot certify
RH.  No `sorry`, no `admit`, no `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. The I1 and M9 fields of the certificate are vacuous -/

/-- The certificate `TRHV2MasterCore` with its one genuinely arithmetic field
(`t1`) removed.  Everything left is I1 (the canonical Tower state assignment)
and M9 (the reconstructed grammar together with its identity to the canonical
arithmetic history). -/
structure TRHV2CoreSkeleton where
  canonicalTowerState :
    (zZero : TUpperNonTrivialZetaZero) → TCanonicalTowerState zZero
  zeroPrimeGrammar : TCanonicalPrimeGrammar
  m9GrammarEq :
    zeroPrimeGrammar = rhv2CanonicalPrimeGrammar

/-- Explicit witness.  The Tower state is the constant address `0` with span
`1`; the reconstructed grammar is the canonical one, so M9 holds by `rfl`.

Neither choice is legitimate under the masters: the address/span are a
hard-coded occurrence and the grammar identity is a definitional alias.  The
point of the witness is precisely that the *types* of those two fields admit
them, i.e. the types state nothing. -/
noncomputable def rhv2DegenerateCoreSkeleton : TRHV2CoreSkeleton where
  canonicalTowerState := fun _ =>
    { kappa := 0
      span := 1
      span_pos := Nat.one_pos }
  zeroPrimeGrammar := rhv2CanonicalPrimeGrammar
  m9GrammarEq := rfl

/-- I1 and M9, as currently typed in the certificate, are inhabited and
therefore prove nothing. -/
theorem thm_rhv2CoreSkeleton_inhabited : Nonempty TRHV2CoreSkeleton :=
  ⟨rhv2DegenerateCoreSkeleton⟩

/-- Sharper form of the M9 defect: the M9 field of the certificate is
satisfiable by the definitional alias, for every core skeleton shape. -/
theorem thm_m9Field_satisfiable_by_definitionalAlias :
    ∃ g : TCanonicalPrimeGrammar, g = rhv2CanonicalPrimeGrammar :=
  ⟨rhv2CanonicalPrimeGrammar, rfl⟩

/-- Sharper form of the I1 defect: the canonical-Tower-state field of the
certificate is satisfiable by a constant, member-independent occurrence. -/
theorem thm_canonicalTowerStateField_satisfiable_by_constantOccurrence :
    ∃ f : (zZero : TUpperNonTrivialZetaZero) → TCanonicalTowerState zZero,
      ∀ zZero, (f zZero).kappa = 0 ∧ (f zZero).span = 1 :=
  ⟨rhv2DegenerateCoreSkeleton.canonicalTowerState, fun _ => ⟨rfl, rfl⟩⟩

/-! ## 2. The T2 field alone is RH-strength

The statement below is exactly the `t2` field of `TRHV2ClosedMaster` with the
certificate stripped away: an arbitrary member-attached prime endpoint
assignment `c3` and the master's event correspondence on every genuine
positive-height passage.  No Tower state, no T1, no M9 is used. -/

/-- Detached form of the certificate's T2 field. -/
def PMemberAttachedT2 (c3 : TUpperNonTrivialZetaZero → ℕ) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PPassagePrimeEventCorrespondence E
      (c3 (tUpperPassageEarlier E hEarlier))
      (c3 (tUpperPassageLater E hLater))

/-- The detached T2 field implies the generic pointwise-correspondence premise
already audited as RH-strength in `Master/Closure.lean`. -/
theorem thm_memberAttachedT2_implies_genericCorrespondence
    {c3 : TUpperNonTrivialZetaZero → ℕ}
    (hT2 : PMemberAttachedT2 c3) :
    PAllPositivePassagesHavePrimeCorrespondence := by
  intro E hEarlier hLater
  exact
    ⟨c3 (tUpperPassageEarlier E hEarlier),
      c3 (tUpperPassageLater E hLater),
      hT2 E hEarlier hLater⟩

/-- **Audit verdict.**  The certificate's T2 field, taken alone, already
produces `RiemannHypothesis`.  A statement that implies RH cannot be assumed in
order to prove RH. -/
theorem thm_memberAttachedT2_implies_riemannHypothesis
    {c3 : TUpperNonTrivialZetaZero → ℕ}
    (hT2 : PMemberAttachedT2 c3) :
    RiemannHypothesis :=
  riemannHypothesis_of_pointwisePrimeCorrespondence
    (thm_memberAttachedT2_implies_genericCorrespondence hT2)

/-- The certificate's own `t2` field is an instance of the detached form. -/
theorem thm_closedMaster_t2_is_memberAttachedT2
    (M : TRHV2ClosedMaster) :
    PMemberAttachedT2 (fun zZero => M.core.C3 zZero) :=
  fun E hEarlier hLater => M.t2 E hEarlier hLater

/-- **Audit verdict.**  `RiemannHypothesis_of_closedMaster` does not use I1,
T1 or M9 on its terminal route: RH already follows from the `t2` field.  The
certificate is therefore one RH-strength premise, not a transcription of the
master's `zero -> Tower -> contacts -> cell -> count -> C3 -> event` chain. -/
theorem thm_closedMaster_rh_factors_through_t2
    (M : TRHV2ClosedMaster) :
    RiemannHypothesis :=
  thm_memberAttachedT2_implies_riemannHypothesis
    (thm_closedMaster_t2_is_memberAttachedT2 M)

/-- Combined statement of the audit: the certificate splits into a vacuous
part (I1 + M9) and a part that already implies the conclusion (T2). -/
theorem thm_closedMasterCertificate_audit :
    Nonempty TRHV2CoreSkeleton ∧
      (∀ c3 : TUpperNonTrivialZetaZero → ℕ,
        PMemberAttachedT2 c3 → RiemannHypothesis) :=
  ⟨thm_rhv2CoreSkeleton_inhabited,
    fun _ hT2 => thm_memberAttachedT2_implies_riemannHypothesis hT2⟩

/-! Surface audit. -/

#check thm_rhv2CoreSkeleton_inhabited
#check thm_m9Field_satisfiable_by_definitionalAlias
#check thm_canonicalTowerStateField_satisfiable_by_constantOccurrence
#check thm_memberAttachedT2_implies_riemannHypothesis
#check thm_closedMaster_rh_factors_through_t2
#check thm_closedMasterCertificate_audit

end RHV2Fresh
