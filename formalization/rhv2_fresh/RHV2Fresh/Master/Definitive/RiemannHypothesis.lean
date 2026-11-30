/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.Succession
import RHV2Fresh.Master.Definitive.CorrespondenceProduction
import RHV2Fresh.Master.Closure

/-!
# RHV2 Definitive — the terminal composition: clauses C9, C10, C11, C12

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

> **(C9)** Mais si un vrai zéro était hors de la ligne critique, la symétrie
> de zêta produirait deux membres distincts consécutifs à exactement la même
> hauteur,
> **(C10)** donc un passage réel de gap nul.
> **(C11)** C'est le même passage auquel la correspondance précédente impose
> un gap strictement positif. Contradiction.
> **(C12)** Il n'existe donc aucun vrai zéro hors ligne, et tous les zéros non
> triviaux ont partie réelle 1/2.

## TOUR 2 — C5 is now DERIVED, and M9 is in the terminal dependency

`TRHV2AcquiredInput` no longer carries a `correspondence` field.  Carrying
`TMemberSensitiveCorrespondence` whole as an acquired field short-circuited
the causal chain `zero -> Tower -> C3 -> place`: nothing forced `order`,
`corridor` and `nullity` to come from anything upstream, and the terminal
theorem's body never mentioned `tower`, `t1` or `m9` — M9 was absent from the
terminal dependency even though `m9` was a field of the input structure.

`TRHV2AcquiredInput` now carries the strictly upstream data instead —
`tower`, `t1`, `m9`, the single provenance bridge `placeIndex`
(`PCanonicalPlaceIsMemberIndex`, master §71, M9-PROV) and the §71
transition-nullity token `nullityToken` — and `thm_C5_correspondence` below
*produces* `TMemberSensitiveCorrespondence` from those five inputs via
`thm_C5_correspondence_of_provenance`
(`Master/Definitive/CorrespondenceProduction.lean`).  The terminal theorem's
body now genuinely consumes `I.m9` (through `thm_C5_correspondence`), so M9
is in the terminal dependency by construction, not by cosmetic renaming.

## What `riemannHypothesis_of_acquiredInput` proves and does not prove

```text
CE QUI EST PROUVÉ  : acquis des maîtres  =>  RH, chaînage complet C1..C12
CE QUI N'EST PAS   : l'habitation de TRHV2AcquiredInput
RIEMANN_HYPOTHESIS_PROVED = false   tant que TRHV2AcquiredInput n'est pas habité
```

`riemannHypothesis_of_acquiredInput` below is a fully closed, unconditional
Lean theorem: *given* an inhabitant of `TRHV2AcquiredInput`, `RiemannHypothesis`
follows, with no further gap in the chain C1 → C12.  It does **not** prove
`RiemannHypothesis` outright, because `TRHV2AcquiredInput` is **not**
inhabited anywhere in this development.  Its five fields —

* `tower`       — the canonical zeta/Tower output operator (C1, §7);
* `t1`          — the canonical T1 hypothesis on that operator (C3, §10);
* `m9`          — the M9a midpoint explicit-formula identity (C4, §11), still
  an open analytic theorem (Perron/contour transcription, absent from
  Mathlib);
* `placeIndex`  — the single provenance bridge of C5 (§71, M9-PROV): the
  central prime's canonical rank IS the member's own zero-side index;
* `nullityToken` — the §71/§12 transition-nullity-preservation token, which
  carries residual mathematical content beyond what is proved here —

are declared **closed by the two RHV2 masters**, not proved here, and it is
**forbidden** to call any of them "proved" merely because they are fields of
a structure.  Consequently:

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-- **C9 + C10.** A genuine upper OFF zero produces, via the functional
symmetry, a genuine internally-consecutive zero passage whose two endpoints
sit at the OFF source's own positive height — hence a real passage of
relational gap zero. This is the exact witness `E` that C11 reuses; no third
zero and no second passage are ever constructed. -/
theorem thm_C9_C10_off_gives_null_passage
    (zOff : TOffCriticalLineUpperZero) :
    ∃ E : TZeroPassage,
      0 < rZeroHeight E.zZeroPassageEarlierMember ∧
        0 < rZeroHeight E.zZeroPassageLaterMember ∧
        rZeroHeightGap E = 0 := by
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight, hGapZero,
      _hNull⟩ := thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage
    zOff
  have hSourcePositive : 0 < rZeroHeight (zOffUpperOriginal zOff) :=
    zOff.zUpperZero.2
  have hEarlierPositive : 0 < rZeroHeight E.zZeroPassageEarlierMember := by
    have hEq : rZeroHeight E.zZeroPassageEarlierMember =
        rZeroHeight (zOffUpperOriginal zOff) := hEarlierFiber
    rw [hEq]; exact hSourcePositive
  have hLaterPositive : 0 < rZeroHeight E.zZeroPassageLaterMember := by
    have hEq : rZeroHeight E.zZeroPassageLaterMember =
        rZeroHeight (zOffUpperOriginal zOff) := hLaterFiber
    rw [hEq]; exact hSourcePositive
  exact ⟨E, hEarlierPositive, hLaterPositive, hGapZero⟩

/-- **C11.** The witness `E` of C9/C10 is null; the same correspondence
of C5–C8 forces that same `E` to have strictly positive height gap.
One passage, one contradiction. -/
theorem thm_C11_off_impossible
    {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}
    (Corr : TMemberSensitiveCorrespondence O hT1)
    (zOff : TOffCriticalLineUpperZero) : False := by
  obtain ⟨E, hEarlierPositive, hLaterPositive, hZero⟩ :=
    thm_C9_C10_off_gives_null_passage zOff
  have hPos : 0 < rZeroHeightGap E :=
    thm_C8_heightGap_positive Corr E hEarlierPositive hLaterPositive
  linarith

/-- **C12.** No genuine upper zero can be off the critical line: every genuine
upper non-trivial zeta zero has radial position `1/2`. -/
theorem thm_C12_allUpperCentral
    {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}
    (Corr : TMemberSensitiveCorrespondence O hT1) :
    ∀ z : TUpperNonTrivialZetaZero, rZeroRadialPosition z.1 = 1 / 2 := by
  intro z
  by_contra hOff
  exact thm_C11_off_impossible Corr ⟨z, hOff⟩

/-! ## The acquired inputs, gathered into one object (§5 of the plan) -/

/-- **The RHV2 acquired inputs.** Each field is an entry declared closed by
the two RHV2 masters. None is proved here, and none is a free arbitrary
choice: `tower` is the canonical zeta/Tower output of §7, `t1` is the
canonical prime-localization theorem of §10, `m9` is the classical explicit
formula of §11, `placeIndex` is the single provenance bridge of C5 (§71,
M9-PROV: the central prime's canonical rank IS the member's own zero-side
index), and `nullityToken` is the §71/§12 transition-nullity-preservation
token.  There is no `correspondence` field: `TMemberSensitiveCorrespondence`
is no longer carried whole as an acquired entry, it is *produced* from these
five strictly upstream inputs by `thm_C5_correspondence` below. -/
structure TRHV2AcquiredInput where
  /-- The canonical zeta/Tower output operator (C1). -/
  tower : TZetaCanonicalTowerOperator
  /-- The canonical T1 hypothesis on that operator (C3). -/
  t1 : tower.PCanonicalT1
  /-- The M9a midpoint explicit-formula identity (C4). -/
  m9 : PM9aMidpointIdentity
  /-- The single provenance bridge of C5 (§71, M9-PROV): the central prime's
  own canonical rank is the member's own zero-side index. -/
  placeIndex : PCanonicalPlaceIsMemberIndex tower t1
  /-- The §71/§12 transition-nullity-preservation token of the same canonical
  output. Carries residual RH-strength. -/
  nullityToken : tower.PTransitionNullityPreserved t1

/-- **C5, from the acquired inputs.** The member-sensitive correspondence is
*derived*, not carried as a field: it is produced from `I.tower`, `I.t1`,
`I.m9`, `I.placeIndex` and `I.nullityToken` by
`thm_C5_correspondence_of_provenance`
(`Master/Definitive/CorrespondenceProduction.lean`). This is exactly what
puts M9 into the terminal dependency of `riemannHypothesis_of_acquiredInput`
below: its proof term genuinely consumes `I.m9`. -/
theorem thm_C5_correspondence (I : TRHV2AcquiredInput) :
    TMemberSensitiveCorrespondence I.tower I.t1 :=
  thm_C5_correspondence_of_provenance I.tower I.t1 I.m9 I.placeIndex I.nullityToken

/-- **Terminal composition.** Acquired master inputs imply `RiemannHypothesis`,
via the full closed chain C1 → C12. This theorem does **not** prove
`RiemannHypothesis`: `TRHV2AcquiredInput` is not inhabited anywhere in this
development, and its fields — in particular `m9`, `placeIndex` and
`nullityToken` — remain acquired, not proved. `RIEMANN_HYPOTHESIS_PROVED`
therefore remains `false`. -/
theorem riemannHypothesis_of_acquiredInput
    (I : TRHV2AcquiredInput) : RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (thm_C12_allUpperCentral (thm_C5_correspondence I))

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_acquiredInput
#check @RHV2Fresh.RHV2Definitive.thm_C5_correspondence
#check @RHV2Fresh.RHV2Definitive.thm_C12_allUpperCentral
#check @RHV2Fresh.RHV2Definitive.thm_C11_off_impossible
#check @RHV2Fresh.RHV2Definitive.thm_C9_C10_off_gives_null_passage
#check @RHV2Fresh.RHV2Definitive.thm_C8_heightGap_positive
#check @RHV2Fresh.RHV2Definitive.thm_C7_nonNull
#check @RHV2Fresh.RHV2Definitive.thm_C6_distinct
#check @RHV2Fresh.RHV2Definitive.thm_C6_successive
#check @RHV2Fresh.RHV2Definitive.thm_C5_endpoints_areMemberOwn
#check @RHV2Fresh.RHV2Definitive.thm_C5_endpoints_arePrime
#check @RHV2Fresh.RHV2Definitive.TMemberSensitiveCorrespondence
#check @RHV2Fresh.RHV2Definitive.thm_C4_primeHistory_eq
#check @RHV2Fresh.RHV2Definitive.thm_C4_reconstructed_place
#check @RHV2Fresh.RHV2Definitive.thm_C4_internalState
#check @RHV2Fresh.RHV2Definitive.thm_C4_internalIncidence_mem_Ioc
#check @RHV2Fresh.RHV2Definitive.thm_C4_place_eq_primeAtRank
#check @RHV2Fresh.RHV2Definitive.thm_C3_uniqueness
#check @RHV2Fresh.RHV2Definitive.thm_C3_centralPrime_in_cell
#check @RHV2Fresh.RHV2Definitive.thm_C3_centralPrime_isPrime
#check @RHV2Fresh.RHV2Definitive.thm_C3_existsUnique_prime_in_cell
#check @RHV2Fresh.RHV2Definitive.thm_C2_provenance_rigidity
#check @RHV2Fresh.RHV2Definitive.thm_C2_inversion_radial
#check @RHV2Fresh.RHV2Definitive.thm_C2_inversion_height
#check @RHV2Fresh.RHV2Definitive.thm_C2_logDiameter
#check @RHV2Fresh.RHV2Definitive.thm_C2_contacts_strictOrder
#check @RHV2Fresh.RHV2Definitive.thm_C2_contacts_tangential
#check @RHV2Fresh.RHV2Definitive.thm_C1_state_is_member_own
