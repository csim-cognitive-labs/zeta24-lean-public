/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyToolFoundation
import RhGapCriterion.ScientificRebuild20260828.ZeroRegimeTransitionSemantics
import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyCompleteProfiles

-- Only after the complete zero profiles are available does the proof layer begin.
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.ScientificRebuild20260828.LocalVonMangoldtContactArithmetic
import RhGapCriterion.ScientificRebuild20260828.HeightPrimeBetaDeterminacy
import RhGapCriterion.ScientificRebuild20260828.SameEventPivotVonMangoldtContactComposition
import RhGapCriterion.ScientificRebuild20260828.SemanticZeroPrimePivotContactProof

import RhGapCriterion.ScientificRebuild20260828.ConstraintRegistry99
import RhGapCriterion.ScientificRebuild20260828.ConstraintPreludeCoverage99
import RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockStrengthAudit
import RhGapCriterion.ScientificRebuild20260828.RealObjectsSpine
import RhGapCriterion.ScientificRebuild20260828.LocalGapVonMangoldtContactSpine

/-!
# Scientific rebuild 2026-08-29 — objects first, proof second

The semantic strategy is the reference.  Lean is required to implement it faithfully and is not
allowed to redefine the semantics in response to an implementation weakness.

## Layer 1 — complete zero objects before the proof

`ZeroFamilyCompleteProfiles.lean` packages, without assuming RH:

* the exact trivial-zero family;
* the exact nontrivial-zero family;
* beta and gamma domains;
* multiplicities;
* conjugation and functional reflection;
* the full OFF quartet when applicable;
* true tangent/contact relations and coordinate recovery;
* Tower behaviour.

E44 is only a family of relations/readouts on these objects, never a replacement zero object.

## Layer 2 — semantic proof

The active proof is:

1. height fixes the logarithmic width of the true contact cell;
2. the Tour event supplies its central prime pivot;
3. the complete zero/von-Mangoldt channel reconstructs that exact canonical prime and gap;
4. the same event's incidence supplies the actual finite cell producing the true contacts;
5. functional reflection preserves height and complements beta;
6. the same localized cell therefore gives the same beta readout to the member and mirror;
7. beta = 1-beta, hence beta = 1/2.

`SemanticZeroPrimePivotContactProof.lean` is the exact type-level implementation of this chain.
Its `SameEventPivotContactLocalization` contains no beta value, no criticality field and no RH
field.  The repository implementation target is to construct
`SameEventLocalizationLaw` from the existing Tour/von-Mangoldt/incidence/contact objects without
adding axioms, `sorry`, synthetic selectors, or a hidden beta round-trip.

There is no active TDD architecture and no active contradiction architecture.

Important implementation discipline: a generic cocycle from a true contact to an arbitrary
prime is not, by itself, the localization theorem.  The proof must establish SAME-EVENT
provenance: the Tour pivot, the canonical von-Mangoldt prime and the contact cell are projections
of the same localized event.
-/
