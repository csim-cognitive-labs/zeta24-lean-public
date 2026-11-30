/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CentralMemberSensitiveTransport
import RHV2Fresh.Master.TripleRoute
import RHV2Fresh.Master.TripleJourneyBridge

/-!
# RHV2 — la démonstration terminale, transcrite en une seule chaîne

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`,
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

Ce module ne contient aucune mathématique nouvelle et ne réécrit aucune preuve.
Il compose, dans l'ordre exact du maître, les théorèmes déjà fermés, sur UN SEUL
opérateur de Tour et UN SEUL transport membre-sensible :

```text
trois vrais zéros consécutifs
  -> deux passages autour du MÊME membre médian          (definitionnel)
  -> deux occurrences premières adjacentes                (loi locale)
  -> deux occurrences premières NON NULLES                (pas de place nulle)
  -> deux passages de zéros NON NULS                      (R-PASS)
  -> deux écarts de hauteur STRICTEMENT POSITIFS          (écarts déjà >= 0)
zéro hors ligne
  -> miroir distinct à la MÊME hauteur
  -> vrai passage consécutif de gap NUL
  -> le MÊME E est nul et strictement positif             (contradiction)
  -> aucun zéro non trivial hors de la ligne critique
```

Le membre médian est conservé DÉFINITIONNELLEMENT : les deux passages sont
`tZeroEarlierPassage three` et `tZeroLaterPassage three`, tous deux construits
sur le champ `zMiddleZero` du même `TThreeConsecutiveZeros`.  Aucun recollage
n'est refait, aucun quartet alternatif n'est introduit, et la contradiction OFF
porte sur le passage `E` réellement produit par le miroir, jamais sur un autre.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator}

/-! ## 1. Trois zéros consécutifs, deux passages, un seul membre médian -/

/-- **SAME-MIDDLE, définitionnel.**  L'extrémité tardive du premier passage et
l'extrémité antérieure du second sont le même champ du même triplet. -/
theorem thm_terminalRoute_sameMiddleMember (three : TThreeConsecutiveZeros) :
    (tZeroEarlierPassage three).zZeroPassageLaterMember =
        (tZeroLaterPassage three).zZeroPassageEarlierMember ∧
      (tZeroEarlierPassage three).zZeroPassageLaterMember = three.zMiddleZero :=
  ⟨rfl, rfl⟩

/-! ## 2. Deux occurrences premières adjacentes de l'unique histoire première -/

/-- **Les trois Tours propres rattachent le triplet à deux occurrences
premières adjacentes**, recollées sur le même premier médian.  Projection de la
loi locale du transport. -/
theorem thm_terminalRoute_tripleAdjacentPrimeOccurrences
    (Phi : TCentralMemberSensitiveTransport O) :
    PTripleAdjacentPrimeOccurrences O :=
  thm_tripleAdjacent_of_centralLocalLaw (thm_centralLocalLaw_of_transport Phi)

/-! ## 3. Les deux occurrences premières sont non nulles -/

/-- **Aucune place de la grammaire des écarts premiers n'est nulle.** -/
theorem thm_terminalRoute_twoOccurrences_nonNull
    (Phi : TCentralMemberSensitiveTransport O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    fnCanonicalCentralPrime O ⟨three.zEarlierZero, hEarlier⟩ ≠
        fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ ∧
      fnCanonicalCentralPrime O ⟨three.zMiddleZero, hMiddle⟩ ≠
        fnCanonicalCentralPrime O ⟨three.zLaterZero, hLater⟩ :=
  thm_tripleTwoOccurrences_nonNull
    (thm_terminalRoute_tripleAdjacentPrimeOccurrences Phi) three
    hEarlier hMiddle hLater

/-! ## 4. Donc les deux passages de zéros sont non nuls -/

/-- **R-PASS impose la non-nullité des deux passages correspondants.** -/
theorem thm_terminalRoute_twoPassages_nonNull
    (Phi : TCentralMemberSensitiveTransport O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    ¬ PZeroPassageRelationNull (tZeroEarlierPassage three) ∧
      ¬ PZeroPassageRelationNull (tZeroLaterPassage three) :=
  thm_tripleTwoPassages_nonNull
    (thm_terminalRoute_tripleAdjacentPrimeOccurrences Phi)
    (thm_centralNullity_of_transport Phi) three hEarlier hMiddle hLater

/-! ## 5. Les deux écarts du triple sont strictement positifs -/

/-- **Deux écarts déjà non négatifs et non nuls sont strictement positifs.** -/
theorem thm_terminalRoute_twoHeightGaps_positive
    (Phi : TCentralMemberSensitiveTransport O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    0 < rEarlierZeroHeightGap three ∧ 0 < rLaterZeroHeightGap three :=
  thm_tripleTwoHeightGaps_positive
    (thm_terminalRoute_tripleAdjacentPrimeOccurrences Phi)
    (thm_centralNullity_of_transport Phi) three hEarlier hMiddle hLater

/-! ## 6. OFF : le miroir produit un vrai passage consécutif de gap nul -/

/-- **Le zéro hors ligne fabrique, par symétrie, un vrai passage consécutif de
gap nul.**  Les deux extrémités sont distinctes, exactement à la même hauteur,
et le passage est relationnellement nul. -/
theorem thm_terminalRoute_offProducesNullPassage
    (zOffUpper : TOffCriticalLineUpperZero) :
    ∃ E : TZeroPassage,
      E.zZeroPassageEarlierMember ≠ E.zZeroPassageLaterMember ∧
        rZeroHeight E.zZeroPassageEarlierMember =
          rZeroHeight E.zZeroPassageLaterMember ∧
        0 < rZeroHeight E.zZeroPassageEarlierMember ∧
        0 < rZeroHeight E.zZeroPassageLaterMember ∧
        PZeroPassageRelationNull E := by
  obtain ⟨E, hEarlierFiber, hLaterFiber, hDistinct, hSameHeight, _hGapZero,
      hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOffUpper
  have hOriginalPos : 0 < rZeroHeight (zOffUpperOriginal zOffUpper) :=
    thm_towerHeight_positive zOffUpper.zUpperZero
  refine ⟨E, hDistinct, hSameHeight, ?_, ?_, hNull⟩
  · rw [show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) from hEarlierFiber]
    exact hOriginalPos
  · rw [show rZeroHeight E.zZeroPassageLaterMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) from hLaterFiber]
    exact hOriginalPos

/-! ## 7. Contradiction sur le MÊME passage -/

/-- **Le même `E` devrait être nul par OFF et non nul par la rigidité.** -/
theorem thm_terminalRoute_sameE_contradiction
    (Phi : TCentralMemberSensitiveTransport O)
    (zOffUpper : TOffCriticalLineUpperZero) : False := by
  obtain ⟨E, _hDistinct, _hSameHeight, hEarlierPos, hLaterPos, hNull⟩ :=
    thm_terminalRoute_offProducesNullPassage zOffUpper
  exact thm_centralTransport_noNullPassage Phi E hEarlierPos hLaterPos hNull

/-! ## 8. Aucun zéro non trivial n'est hors de la ligne critique -/

/-- **`RiemannHypothesis`, par la chaîne terminale ci-dessus.**

Un seul opérateur, un seul transport, aucune hypothèse scientifique
supplémentaire : la loi locale et R-PASS sont les deux projections de `Phi`. -/
theorem riemannHypothesis_of_terminalRoute
    (Phi : TCentralMemberSensitiveTransport O) :
    RiemannHypothesis := by
  by_contra hNot
  obtain ⟨zOff⟩ := thm_nonempty_offUpperZero_iff_not_riemannHypothesis.mpr hNot
  exact thm_terminalRoute_sameE_contradiction Phi zOff

/-- **La même conclusion par la route des voyages**, avec les deux composantes
projetées du même transport : les deux routes sont deux lectures d'un seul
objet, jamais deux entrées indépendantes. -/
theorem riemannHypothesis_of_terminalRoute_journey
    (Phi : TCentralMemberSensitiveTransport O) :
    RiemannHypothesis :=
  riemannHypothesis_of_twoComponents_journeyRoute
    (thm_centralLocalLaw_of_transport Phi)
    (thm_centralNullity_of_transport Phi)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_sameMiddleMember
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_tripleAdjacentPrimeOccurrences
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_twoOccurrences_nonNull
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_twoPassages_nonNull
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_twoHeightGaps_positive
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_offProducesNullPassage
#check @RHV2Fresh.RHV2Definitive.thm_terminalRoute_sameE_contradiction
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_terminalRoute
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_terminalRoute_journey
