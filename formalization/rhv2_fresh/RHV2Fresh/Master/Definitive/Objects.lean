/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.ZetaCanonicalTowerOutput

/-!
# RHV2 Definitive — Objects: clauses C1, C2

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

> **(C1)** Un vrai zéro de zêta possède son état zêta/Tour propre.
> **(C2)** Cet état détermine ses contacts et sa cellule terminale sur l'axe
> algébrique.

This module does not introduce any new mathematics.  It re-exports, under the
`RHV2Definitive` names required by the definitive Lean implementation plan,
theorems that are already fully proved in
`RHV2Fresh/Master/ZetaCanonicalTowerOutput.lean`.  Every body below is a
one-line application of an existing theorem of `TZetaCanonicalTowerOperator`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero)

/-! ## C1 — the state is the member's own

The intrinsic per-member record `O.state z` carries exactly the operator's
own `kappa`/`span` coordinates at `z`.  Because `TCanonicalTowerState` is
indexed by `z`, a state belonging to another member is not even the same
type: "propre" is rendered as a typing fact, not merely a true equation. -/

/-- **C1.** The canonical Tower state attached to a member is built from that
member's own operator coordinates, and no other member's. -/
theorem thm_C1_state_is_member_own :
    (O.state z).kappa = O.kappa z ∧ (O.state z).span = O.span z :=
  ⟨O.state_kappa z, O.state_span z⟩

/-! ## C2 — the state determines contacts and the terminal cell

Every fact below is a direct theorem of the canonical output operator: the
two tangential contact formulas, their strict order, the logarithmic
diameter, the two inverse identities, and the provenance rigidity that
forbids substituting one member's contacts for another's. -/

/-- **C2, direct formulas.** The two terminal contacts are the tangential
incidences of the member's own Tower at the entry and terminal addresses. -/
theorem thm_C2_contacts_tangential :
    O.contactMinus z =
        Real.exp ((O.phase z + (O.kappa z : ℝ) * Real.pi) / O.height z) ∧
      O.contactPlus z =
        Real.exp
          ((O.phase z + ((O.kappa z : ℝ) + (O.span z : ℝ)) * Real.pi) /
            O.height z) :=
  O.contacts_tangential_formula z

/-- **C2, strict order.** The entry contact is strictly below the terminal
contact. -/
theorem thm_C2_contacts_strictOrder : O.contactMinus z < O.contactPlus z :=
  O.contacts_strictOrder z

/-- **C2, logarithmic diameter.** `log C+ - log C- = span * pi / height`. -/
theorem thm_C2_logDiameter :
    Real.log (O.contactPlus z) - Real.log (O.contactMinus z) =
      (O.span z : ℝ) * Real.pi / O.height z :=
  O.logDiameter_eq z

/-- **C2, height inversion.** `height = span * pi / (log C+ - log C-)`. -/
theorem thm_C2_inversion_height :
    O.height z =
      (O.span z : ℝ) * Real.pi /
        (Real.log (O.contactPlus z) - Real.log (O.contactMinus z)) :=
  O.height_eq_span_pi_div_logDiameter z

/-- **C2, radial inversion.**
`height / tan(height * log C-) = radialPosition`. -/
theorem thm_C2_inversion_radial :
    O.height z / Real.tan (O.height z * Real.log (O.contactMinus z)) =
      O.radialPosition z :=
  O.radialPosition_eq_height_div_tan z

/-- **C2, provenance rigidity.** The same canonical span together with the
same two contacts forces the same source member: contacts and cell can never
be swapped between two distinct genuine zeros. -/
theorem thm_C2_provenance_rigidity
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (hSpan : O.span zLeft = O.span zRight)
    (hMinus : O.contactMinus zLeft = O.contactMinus zRight)
    (hPlus : O.contactPlus zLeft = O.contactPlus zRight) :
    zLeft = zRight :=
  O.sameCanonicalData_sameMember hSpan hMinus hPlus

end RHV2Definitive

end RHV2Fresh
