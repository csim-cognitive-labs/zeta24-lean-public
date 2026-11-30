/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.MasterLeanE58TotalTripleRoute
import RhGapCriterion.Round27QContactAlgebraicThreePrimeInterval

/-!
# Round 27-Q / E58 integration

The E58 master supplies the true two-contact geometry, OFF deformation and three-zero/two-gap
rigidities.  Round27Q supplies the missing direction in which the prime-history address is not an
external `eventStart`: for an admissible exact-three-prime contact interval the start rank is the
prime count at the left contact, and the triplet, its two gaps and its two indexed occurrences are
functions of that computed rank; von Mangoldt certifies the reconstructed count, positions, gaps,
occurrences and two-edge grammar block.
-/

namespace RhGap.ScientificRebuild20260901

#check TrueMemberContactCell.contacts_length
#check offMirror_contactPair_deformation
#check threeZero_twoGap_tower_prime_rigidity
#check ContactAlgebraicThreePrimeInterval.startRank_eq_floor_piReal_left
#check ContactAlgebraicThreePrimeInterval.reconstructed_left_count_eq_startRank
#check ContactAlgebraicThreePrimeInterval.reconstructed_local_count_three
#check ContactAlgebraicThreePrimeInterval.vonMangoldt_pivot_position_lock
#check ContactAlgebraicThreePrimeInterval.vonMangoldt_incoming_gap_lock
#check ContactAlgebraicThreePrimeInterval.vonMangoldt_outgoing_gap_lock
#check ContactAlgebraicThreePrimeInterval.vonMangoldt_two_edge_grammar_lock
#check ContactAlgebraicThreePrimeInterval.contact_interval_three_prime_certificate

end RhGap.ScientificRebuild20260901
