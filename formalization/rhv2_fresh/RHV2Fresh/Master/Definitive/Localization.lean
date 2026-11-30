/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.Objects
import RHV2Fresh.Master.CanonicalT1
import RHV2Fresh.Master.CanonicalProvenance

/-!
# RHV2 Definitive — Localization: clauses C3, C4

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

> **(C3)** Cette cellule contient exactement un premier canonique,
> **(C4)** qui fixe la place du membre dans l'unique histoire première.

`PCanonicalT1` (C3) is an entry declared ACQUIRED by the masters (§10); it is
threaded here as a hypothesis `hT1 : O.PCanonicalT1` and never re-derived.
Every theorem below is a one-line re-export of an already-proved theorem of
`TZetaCanonicalTowerOperator` (`Master/CanonicalT1.lean`,
`Master/CanonicalProvenance.lean`), stated under the `RHV2Definitive` names
fixed by the definitive plan.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1)
  (z : TUpperNonTrivialZetaZero)

/-! ## C3 — exactly one canonical prime in the cell -/

include hT1 in
/-- **C3, restated.** The canonical T1 hypothesis is exactly the existence and
uniqueness of a prime in the member's own terminal cell `(C-, C+]`. -/
theorem thm_C3_existsUnique_prime_in_cell :
    ∃! p : ℕ,
      Nat.Prime p ∧ O.contactMinus z < (p : ℝ) ∧ (p : ℝ) ≤ O.contactPlus z :=
  (O.canonicalT1_iff_existsUnique.mp hT1) z

/-- **The central prime `C3(rho)`.** A reading of the member's own cell, never
a selector for it. -/
noncomputable def fnCentralPrime : ℕ := O.c3 hT1 z

/-- **The zero-based canonical rank of `C3(rho)`.** -/
noncomputable def nCentralPrimeRank : ℕ := O.c3Rank hT1 z

/-- **C3, primality.** The central prime is a genuine prime. -/
theorem thm_C3_centralPrime_isPrime : Nat.Prime (fnCentralPrime O hT1 z) :=
  O.c3_isPrime hT1 z

/-- **C3, membership.** The central prime lies in the member's own terminal
cell. -/
theorem thm_C3_centralPrime_in_cell :
    O.contactMinus z < (fnCentralPrime O hT1 z : ℝ) ∧
      (fnCentralPrime O hT1 z : ℝ) ≤ O.contactPlus z :=
  (O.c3_spec hT1 z).2

/-- **C3, uniqueness.** Any prime meeting the member's own cell equals the
central prime. -/
theorem thm_C3_uniqueness
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : O.contactMinus z < (q : ℝ))
    (hRight : (q : ℝ) ≤ O.contactPlus z) :
    q = fnCentralPrime O hT1 z :=
  O.prime_in_cell_eq_c3 hT1 z hq hLeft hRight

/-! ## C4 — the central prime fixes the member's place in the prime history -/

/-- **C4, place equals rank value.** The central prime is exactly the
canonical prime at its own canonical rank. -/
theorem thm_C4_place_eq_primeAtRank :
    fnCentralPrime O hT1 z = fnPrimeAtRank (nCentralPrimeRank O hT1 z) :=
  O.c3_eq_primeAtRank hT1 z

/-- **C4, internal incidence.** The central prime sits at internal incidence
`l` inside the member's own window, with `0 < l <= span`; the central prime
is never at the midpoint of the cell. -/
theorem thm_C4_internalIncidence_mem_Ioc :
    0 < O.internalIncidence hT1 z ∧ O.internalIncidence hT1 z ≤ (O.span z : ℝ) :=
  O.internalIncidence_mem_Ioc hT1 z

/-- **C4, complete internal state.**
`kappa + alpha + l = nu * log(C3)`. -/
theorem thm_C4_internalState :
    (O.kappa z : ℝ) + O.reducedPhase z + O.internalIncidence hT1 z =
      O.density z * Real.log (fnCentralPrime O hT1 z : ℝ) :=
  O.internalState_eq_density_mul_logC3 hT1 z

/-- **C4, reconstructed place.** Under the M9a midpoint identity, the prime
history reconstructed from the genuine zero source returns exactly the
member's own central prime at the member's own rank — no averaging, no
member substitution. -/
theorem thm_C4_reconstructed_place
    (hMidpoint : PM9aMidpointIdentity) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt (nCentralPrimeRank O hT1 z) =
      fnCentralPrime O hT1 z := by
  exact TZetaCanonicalTowerOperator.prov_place_is_reconstructed_of_midpoint
    hMidpoint
    (⟨z⟩ : TZetaCanonicalTowerOperator.TCanonicalMemberLocalization O hT1)

/-- **C4, the reconstructed history is the canonical history.** Under the
midpoint identity, the entire prime grammar reconstructed from the genuine
zero source coincides with the canonical arithmetic grammar. -/
theorem thm_C4_primeHistory_eq
    (hMidpoint : PM9aMidpointIdentity) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  thm_M9_from_midpointIdentity hMidpoint

end RHV2Definitive

end RHV2Fresh
