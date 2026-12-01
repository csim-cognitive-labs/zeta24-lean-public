/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.LocalLawAndCentrality
import RHV2Fresh.Master.CentralPrimeRoute

/-!
# Exact reduction of the local law to order and empty corridor

The local law of the transport is not an atom.  On the centrality reading it
decomposes exactly into three ingredients, of which two are already acquired:

* both endpoints are genuine primes — acquired from the centrality law, since
  the central prime of a non-degenerate algebraic interval is prime;
* the two central primes are in strict order;
* no prime lies strictly between them, i.e. the corridor is empty.

Order and empty corridor are precisely the two fields `orderPreserved` and
`corridorEmpty` of `TPassageRigidities` (`Master/PassageRigidities.lean`),
carried here on the centrality reading and therefore free of the retired
count-one law.

This module contains no new premise and no new obligation: it names the exact
decomposition, so that producing the local law is producing those two
statements and nothing else.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator}

/-- **Order of the two central primes of a passage**, on the centrality
reading.  This is `TPassageRigidities.orderPreserved` carried by
`fnCanonicalCentralPrime`. -/
def PCentralPassageOrder (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) <
      fnCanonicalCentralPrime O (tUpperPassageLater E hLater)

/-- **Empty corridor of a passage**, on the centrality reading.  This is
`TPassageRigidities.corridorEmpty` carried by `fnCanonicalCentralPrime`. -/
def PCentralPassageCorridorEmpty (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (q : ℕ), Nat.Prime q →
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) < q →
        q < fnCanonicalCentralPrime O (tUpperPassageLater E hLater) → False

/-- **The local law reduces exactly to centrality, order and empty corridor.**

Nothing else is required, and each of the three ingredients is one of the
master's own named observables. -/
theorem thm_centralLocalLaw_of_order_and_corridor
    (hCentral : PCanonicalCentralityT1 O)
    (hOrder : PCentralPassageOrder O)
    (hCorridor : PCentralPassageCorridorEmpty O) :
    PCentralLocalLawPassageIsPlace O := by
  intro E hEarlier hLater
  refine existsRank_of_prime_pair_noIntermediate
    (hCentral (tUpperPassageEarlier E hEarlier)).2.1
    (hCentral (tUpperPassageLater E hLater)).2.1
    (hOrder E hEarlier hLater) ?_
  rintro ⟨q, hq, hLeft, hRight⟩
  exact hCorridor E hEarlier hLater q hq hLeft hRight

/-- **Terminal composition on the three named observables.**

`RiemannHypothesis` from centrality, order, empty corridor and R-PASS — the
four observables the masters name, with the retired count-one law appearing
nowhere. -/
theorem riemannHypothesis_of_centralObservables
    (hCentral : PCanonicalCentralityT1 O)
    (hOrder : PCentralPassageOrder O)
    (hCorridor : PCentralPassageCorridorEmpty O)
    (hNullity : PCentralPassageNullityConservation O) :
    RiemannHypothesis :=
  riemannHypothesis_of_centralTwoComponents
    (thm_centralLocalLaw_of_order_and_corridor hCentral hOrder hCorridor)
    hNullity

end RHV2Definitive

end RHV2Fresh
