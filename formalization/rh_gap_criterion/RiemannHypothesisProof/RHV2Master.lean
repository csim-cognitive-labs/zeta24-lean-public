/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2RiemannHypothesis

/-!
# RHV2 master audit

This is the unique V2 certification entry point.  Certification stops at the first theorem that
cannot be composed from repository lemmas.

## S01--S84 trace

* S01--S12: `PROVED`, `RHV2ZeroIdentity.lean`; source membership, regimes, identity,
  conjugation, functional mirror, quartet, multiplicity. Public forbidden arguments: none.
* S13--S24: `PROVED`, `RHV2TrueContacts.lean`; member-computed positive-height Tower reading,
  exact Gamma/Beta/member recovery, injectivity, OFF distinction and Tower preservation.
* S25--S28: `API_CONSTRAINT_VERIFIED`, `RHV2TrueContacts.lean` and
  `RHV2CanonicalPrimeCell.lean`; no public branch, stage search or external prime rank.
* S29: `FIRST_UNDERIVED_OBLIGATION`.
* S30--S57: arithmetic candidates and von-Mangoldt reconstruction are implemented, but are not
  marked `PROVED`: S29 is still required to identify them as occupants of the true contact cell.
* S58--S84: not entered because the semantic and methodological authorities require stopping at
  the first underived obligation.  In particular, the OFF orientation tag is proved to reverse
  under functional reflection, but this is not promoted to the S72 eventwise identity.

`EXACT_MISSING_STATEMENT`:

```lean
theorem trueContactCell_primeCount_eq_three (rho : TrueNontrivialZero) :
  CanonicalContactCell.localPrimeCountArithmetic rho = 3
```

Equivalently, by `localPrimeCount_eq_three_iff_right_eq_left_add_three`, the missing statement is

```lean
RhGap.piReal (CanonicalContactCell.right rho) =
  RhGap.piReal (CanonicalContactCell.left rho) + 3
```

`EXISTING_LEMMAS_AVAILABLE`: von Mangoldt now gives exact `piReal` readings at the two genuine
Tower contacts.  A third, private diagnostic reading is also performed at their metric midpoint;
it is not exposed as an axis or pivot because S32 forbids midpoint selectors.  The public pivot
is independently `p (startRank rho + 1)`.  None of these count identities establishes that the
endpoint count difference is three. `ContactAlgebraicThreePrimeInterval` obtains three only from
its forbidden field `arithmetic_count_three`. Prime-block overlap lemmas begin from an externally
indexed block and do not prove that a true contact cell selected that block.

The von-Mangoldt position locks certify `p n`, `p (n+1)`, `p (n+2)` and the two indexed gaps once
`n := CanonicalContactCell.startRank rho` is computed. They do not prove the contact-border
inequalities needed to capture those candidates.  The exact missing geometric content is the
capture/exclusion characterization dictated by the open endpoint convention, equivalently the
endpoint count difference above.  A prime-count reading at the metric midpoint merely returns
`piReal midpoint`; without a proved jump relation it does not imply that the midpoint is prime.

`WHY_THEY_DO_NOT_COMPOSE`: none proves the numerical endpoint counts, their difference, or the
three required border capture/exclusion inequalities.

`MINIMAL_NEW_THEOREM_REQUIRED`: the exact theorem displayed above, proved from true-zero contact
geometry and canonical prime counting, with no count/rank/localisation premise.

`IS_REQUIRED_THEOREM_EQUIVALENT_TO_RH = false` (no equivalence is currently proved in the
repository).

No theorem named `RiemannHypothesis_proved` is exported by V2 at this state.
-/

#check RiemannHypothesisProof.trueZero_is_source_member
#check RiemannHypothesisProof.trueContacts_exactly_two
#check RiemannHypothesisProof.trueContacts_recover_gamma
#check RiemannHypothesisProof.trueContacts_recover_beta
#check RiemannHypothesisProof.trueContacts_member_injective
#check RiemannHypothesisProof.trueContacts_left_ge_two
#check RiemannHypothesisProof.CanonicalContactCell.startRank_eq_floor_piReal_left
#check RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_left_count_lock
#check RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_right_count_lock
#check RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_pivot_lock
#check RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_occurrence_pair_lock
#check RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_twoGapGrammarFragment_lock
#check RiemannHypothesisProof.off_mirror_reverses_transition_sense

#print axioms RiemannHypothesisProof.trueZero_is_source_member
#print axioms RiemannHypothesisProof.off_quartet_four_distinct
#print axioms RiemannHypothesisProof.trueContacts_recover_member
#print axioms RiemannHypothesisProof.trueContacts_member_injective
#print axioms RiemannHypothesisProof.CanonicalContactCell.endpoint_convention_sound
#print axioms RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_local_count_lock
#print axioms RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_pivot_lock
#print axioms RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_twoGapGrammarFragment_lock
#print axioms RiemannHypothesisProof.off_mirror_reverses_transition_sense
