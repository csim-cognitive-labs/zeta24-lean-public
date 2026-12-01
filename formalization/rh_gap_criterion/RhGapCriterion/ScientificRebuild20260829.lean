/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.ActualFiberedGrammar
import RhGapCriterion.ScientificRebuild20260829.SameEventSingletonPassage
import RhGapCriterion.ScientificRebuild20260829.MirrorGapTerminalClosure
import RhGapCriterion.ScientificRebuild20260829.MirrorGapStrengthAudit
import RhGapCriterion.ScientificRebuild20260829.MirrorGapFourRouteAudit
import RhGapCriterion.ScientificRebuild20260829.FinsetChannelFactorization
import RhGapCriterion.ScientificRebuild20260829.SingletonPassageEncZFactorization
import RhGapCriterion.ScientificRebuild20260829.PreOffSameObjectGapRigidity
import RhGapCriterion.ScientificRebuild20260829.GrammaticalGapKindNaturality
import RhGapCriterion.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEvent
import RhGapCriterion.ScientificRebuild20260829.TerminalSocketForceAudit
import RhGapCriterion.ScientificRebuild20260829.SemanticMasterTerminal

/-!
# Scientific rebuild 2026-08-29 — active semantic spine

SEMANTICS IS THE AUTHORITY.

The active representation uses three distinct grammar objects:

```text
GZ   = real internal grammar of genuine ordered zeros
       (`ZeroConstellationGrammarBlock`);
EncZ = prime-language grammar encoded from the canonical zero source
       (`encodeZeroGrammar canonicalZetaZeroSource`);
M    = canonical prime grammar (`piCount`, `p`, `gnat`).
```

The repository theorem is `EncZ = M`.  `GZ` is never renamed into `EncZ`, and `zerosPrimeGap` is
never used as the raw zero-height relation.

```text
true genuine zero rho
-> genuine functional mirror rho*
-> OFF gives rho != rho* at the same height
-> actual ordered relation has value 0 in GZ
-> true contacts recover rho and distinguish rho from rho*
-> Tower/event provenance keeps the same rho and rho*
-> the fiber identifies the same transported grammatical event without raw rank equality
-> EncZ = M fixes the canonical prime-language cell
-> fibered M^Z=M preserves the grammar property NULL(entry)
-> zero entry is NULL
-> canonical prime entry is not NULL because gnat > 0
-> contradiction
-> OFF impossible
-> beta=1/2
-> RiemannHypothesis.
```

Active vocabulary:

* `ActualZeroGrammar`: alias/view of the existing `ZeroConstellationGrammarBlock`, not a duplicate;
* `actualZeroGrammar_gaps_eq_constellationGaps`: certificate that its gaps are real constellation gaps;
* `FiberedMirrorGapEntry`: same genuine member, mirror, contacts, Tower/event and prime-cell provenance;
* `RelationalGapEntry`: typed identity pair of zero-history and prime-history indices, with no rank equality;
* `ZeroEntryIsNull` / `PrimeEntryIsNull`: domain-independent entry property;
* `FiberedGapNullityFidelity`: same-entry preservation of that property;
* `FiberedMZEqM`: universal semantic fiber law;
* `actualGZGapOfPassage` / `encodedPrimeGapOfPassage`
  (`PreOffSameObjectGapRigidity`): two projections of the SAME `SemanticStructuralRaccord` passage;
  the first is the real `GZ` height gap, the second is the zero-source-decoded prime gap.  The
  latter is proved equal to the same object's `EncZ` cell, `M` cell and canonical `gnat`, hence is
  strictly positive.  No raw `GZ = gnat` equality is asserted;
* `GrammaticalGapKind`, `zeroGapKindOfPassage`, `primeGapKindOfPassage`
  (`GrammaticalGapKindNaturality`): dimensionless NULL/FORWARD classification of the two metric
  realizations.  Prime-side FORWARD is proved. `GapKindNaturalityAt` is intentionally exposed as
  the theorem to DERIVE from genuine same-passage composition; the module audits that it is
  equivalent pointwise to non-nullity of the actual GZ gap, so it may not be assumed or hidden in
  a structure field;
* `selection*` (`FinsetChannelFactorization`): the unconditional zero-channel/rest split,
  parametric in the finite selection of genuine zeros; the historic Round 25 conjugation-orbit
  objects are certified to be its `A := offlineZeroOrbitFinset` instances;
* `seamMirrorPairSelection` / `seamPair*` / `seamRest*`
  (`SingletonPassageEncZFactorization`): the same split taken at the seam's own FUNCTIONAL
  MIRROR pair `{rho, reflectConjZero rho}`, i.e. the master's same-height OFF pair;
* `selectedEncZCell`, `localPrimeReadout_agrees_with_encZ_selected_cell`,
  `selectedEncZCell_factors_through_seam_split`: the aggregate seam carrying the stored column's
  contribution into the corresponding `EncZ` cell.  Scope: PRIME READOUT agreement only; the
  stored column is the historical pair-sensitive DEFECT column and is not proved to be the prime
  pointed at by the member's true contact center;
* `canonicalEventAxisPrime`, `TrueContactCanonicalAxisPrimeEventCell`
  (`TrueContactCanonicalAxisPrimeEvent`): the canonical two-transition event axis is the actual
  Tour pivot `p(n+1)`, never the arithmetic midpoint of contact endpoints; the member's ONE true
  contact pair remains member-sensitive and recovers its exact Gamma/Beta;
* `fiberedMZEqM_iff_riemannHypothesis` (`TerminalSocketForceAudit`): force audit certifying
  that `FiberedMZEqM` is terminal-strength and must never be used as a premise;
* `semanticMaster_no_positive_offline`: OFF contradiction;
* `semanticMaster_positive_beta_eq_half`: critical-line conclusion for positive representatives;
* `semanticMaster_riemannHypothesis`: canonical global RH consequence.

Forbidden in this active spine:

```text
raw zero-index = prime-index
raw ordinate-gap = prime-gap numerical equality
GZ := zerosPrimeGap
GZ := EncZ
synthetic OFF as zerohood
second contact system
same height -> same contacts
same prime -> same contacts.
```
-/
