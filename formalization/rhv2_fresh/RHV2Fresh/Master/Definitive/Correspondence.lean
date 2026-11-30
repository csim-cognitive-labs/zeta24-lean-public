/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.Localization
import RHV2Fresh.Master.EventCorrespondence

/-!
# RHV2 Definitive — Correspondence: clause C5

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

> **(C5)** Deux zéros consécutifs déterminent ainsi deux places premières dont
> la relation conserve les extrémités, l'ordre et le voisinage du passage
> zéro ;

## This is the single architectural point of the whole definitive plan

The semantic master §12 states **one** conservation, on **one** relational
object (the passage).  It is not three independent propositions that a
reader can satisfy one at a time.  In particular:

```text
nullity  is a FIELD of TMemberSensitiveCorrespondence.
nullity  is NEVER consumed alone by a downstream theorem.
every downstream theorem (Succession.lean, RiemannHypothesis.lean) takes the
  WHOLE structure `Corr : TMemberSensitiveCorrespondence O hT1`, never a bare
  `nullity`/`order`/`corridor` proof extracted and forwarded on its own.
```

`order` records that the two central primes of a passage's own endpoints are
strictly increasing; `corridor` records that no third prime meets the strict
interval between them (the empty neighbourhood/voisinage of §12); `nullity`
records that a relationally null passage forces its two central primes to
coincide.  This is exactly the master's list "extrémités, ordre, voisinage,
... nullité" read on the one object `E : TZeroPassage`, never reconstructed
and never compared to a second passage.

`TMemberSensitiveCorrespondence` is declared ACQUIRED by the masters (§10,
§12/§20 read together with the still-open analytic M9a-1 identity): the field
`nullity` in particular carries residual RH-strength that this plan does not
claim to discharge here.  It is threaded as a hypothesis through
`Succession.lean` and `RiemannHypothesis.lean`, never re-derived and never
weakened into three separable pieces.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-- **C5 — the member-sensitive correspondence, as ONE structure.**

Given a genuine zero passage `E` with both endpoints on the upper branch, the
correspondence conserves order and voisinage (empty corridor) of the two
central primes of the passage's own two endpoints, and transports nullity of
the same passage onto equality of those same two central primes.  No field
here is ever meant to be consumed independently of the other two. -/
structure TMemberSensitiveCorrespondence
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) where
  /-- **Order.** The earlier endpoint's central prime strictly precedes the
  later endpoint's central prime. -/
  order : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) <
        fnCentralPrime O hT1 (tUpperPassageLater E hLater)
  /-- **Corridor / voisinage.** No third prime meets the open interval
  strictly between the passage's two central primes. -/
  corridor : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
      (q : ℕ), Nat.Prime q →
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) < q →
      q < fnCentralPrime O hT1 (tUpperPassageLater E hLater) → False
  /-- **Nullity.** A relationally null passage forces its two endpoints'
  central primes to coincide.  This field is never taken in isolation by any
  downstream theorem. -/
  nullity : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E →
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
        fnCentralPrime O hT1 (tUpperPassageLater E hLater)

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-! ## Derived endpoint/presence facts

These follow already from C3/C4 alone (`Localization.lean`); they do not use
`Corr` because presence and endpoint-identity are unconditional consequences
of the canonical T1 hypothesis, not of the correspondence structure. -/

/-- **C5, endpoints are prime.** Both central primes attached to a passage's
two positive-height endpoints are genuine primes. -/
theorem thm_C5_endpoints_arePrime
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    Nat.Prime (fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier)) ∧
      Nat.Prime (fnCentralPrime O hT1 (tUpperPassageLater E hLater)) :=
  ⟨thm_C3_centralPrime_isPrime O hT1 (tUpperPassageEarlier E hEarlier),
    thm_C3_centralPrime_isPrime O hT1 (tUpperPassageLater E hLater)⟩

/-- **C5, endpoints are member-own.** The two prime places the correspondence
speaks about are, by construction, exactly the central primes of the
passage's own two endpoints — never a foreign member's prime. This is the
`rfl`-level fact that makes member substitution inexpressible. -/
theorem thm_C5_endpoints_areMemberOwn
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
        O.c3 hT1 (tUpperPassageEarlier E hEarlier) ∧
      fnCentralPrime O hT1 (tUpperPassageLater E hLater) =
        O.c3 hT1 (tUpperPassageLater E hLater) :=
  ⟨rfl, rfl⟩

end RHV2Definitive

end RHV2Fresh
