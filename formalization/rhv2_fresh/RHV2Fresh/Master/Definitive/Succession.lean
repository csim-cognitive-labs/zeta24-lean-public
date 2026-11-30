/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.Correspondence

/-!
# RHV2 Definitive — Succession: clauses C6, C7, C8

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

> **(C6)** leurs premiers sont donc successifs et distincts.
> **(C7)** Le passage correspondant est alors non nul
> **(C8)** et, puisqu'il est ordonné, son gap de hauteur est strictement
> positif.

Every theorem in this file takes `Corr : TMemberSensitiveCorrespondence O hT1`
**as a whole**.  None of them receives `order`, `corridor` or `nullity` as a
bare extracted hypothesis: the whole point of C5's single-structure
architecture (see `Correspondence.lean`) is that a caller cannot "supply the
order" alone and claim progress.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-- **C6 — the two central primes are successive.**

`order` gives strict order of the two central primes; `corridor` gives the
empty voisinage between them.  Together they are exactly the hypotheses of
the pure prime-history lemma `existsRank_of_prime_pair_noIntermediate`, which
produces the canonical rank at which the earlier place sits and shows the
later place is its immediate canonical successor. -/
theorem thm_C6_successive
    (Corr : TMemberSensitiveCorrespondence O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ r : ℕ,
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
          fnPrimeAtRank r ∧
        fnCentralPrime O hT1 (tUpperPassageLater E hLater) =
          fnPrimeSuccessor r := by
  apply existsRank_of_prime_pair_noIntermediate
    (thm_C3_centralPrime_isPrime O hT1 (tUpperPassageEarlier E hEarlier))
    (thm_C3_centralPrime_isPrime O hT1 (tUpperPassageLater E hLater))
    (Corr.order E hEarlier hLater)
  rintro ⟨q, hq, hLeft, hRight⟩
  exact Corr.corridor E hEarlier hLater q hq hLeft hRight

/-- **C6 — distinctness.** Immediate from strict order. -/
theorem thm_C6_distinct
    (Corr : TMemberSensitiveCorrespondence O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrime O hT1 (tUpperPassageLater E hLater) :=
  (Corr.order E hEarlier hLater).ne

/-- **C7 — the passage is not relationally null.**

By contradiction: if `E` were null, the `nullity` field of the whole
correspondence would force the two central primes to coincide, contradicting
C6's distinctness. This is exactly master §20: the same member-sensitive
relation cannot be null on the zero side and non-null on the prime side. -/
theorem thm_C7_nonNull
    (Corr : TMemberSensitiveCorrespondence O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    PZeroPassageRelationNonNull E := by
  intro hNull
  exact thm_C6_distinct Corr E hEarlier hLater
    (Corr.nullity E hEarlier hLater hNull)

/-- **C8 — the height gap is strictly positive.**

`PZeroPassageRelationNull E` is *by definition* `rZeroHeightGap E = 0`, so C7
gives `rZeroHeightGap E ≠ 0`; combined with the passage order's non-negativity
of the gap, strict positivity follows. -/
theorem thm_C8_heightGap_positive
    (Corr : TMemberSensitiveCorrespondence O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E := by
  have hGapNe : rZeroHeightGap E ≠ 0 := thm_C7_nonNull Corr E hEarlier hLater
  exact lt_of_le_of_ne (thm_zeroPassage_heightGap_nonnegative E) (Ne.symm hGapNe)

end RHV2Definitive

end RHV2Fresh
