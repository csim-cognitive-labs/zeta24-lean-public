/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.TerminalRoute
import RHV2Fresh.Master.LocalLawAndCentrality

/-!
# RHV2 — l'état canonique du membre, lu à sa place, sur la loi de centralité

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md` §§68-69, §71,
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §§21.3, 21.5, 68-71,
`docs/RHV2_STRATEGIE_LEAN.md`.

`Master/Definitive/StateProduction.lean` fait déjà passer un état de membre
existentiel à un opérateur, mais sur la lecture RETIRÉE « la cellule contient
exactement UN premier » : son énoncé `PMemberCarriesCanonicalStateAtItsPlace`
demande `∀ p, (p premier dans la cellule) ↔ p = anchor`, c'est-à-dire un
ensemble trouvé réduit à un singleton.

La loi du projet est la CENTRALITÉ : l'intervalle algébrique découpé par les
deux contacts porte un ensemble ordonné de nombres trouvés, EN GÉNÉRAL
PLUSIEURS, et le premier canonique est CELUI DU CENTRE. Ce module reprend donc
la même production d'état, sans jamais exiger le cardinal un.

Ce qu'il produit à partir d'UN SEUL énoncé acquis, sans autre entrée :

```text
PMemberCarriesCentralStateAtItsPlace
  -> l'opérateur de Tour                 fnCentralTowerOperatorOfMemberState
  -> la centralité sur CE MÊME opérateur PCanonicalCentralityT1
  -> §71 sur CE MÊME opérateur           PCentralPlaceIsMemberIndex
  -> la loi locale du transport          PCentralLocalLawPassageIsPlace
```

L'ordre causal du maître est respecté : le zéro donne sa Tour propre, la Tour
donne `kappa` et `m`, `kappa` et `m` donnent les contacts, les contacts donnent
la cellule, la cellule donne son ensemble ordonné de nombres trouvés et son
premier CENTRAL, et le comptage von Mangoldt/Chebyshev ne fait que confirmer le
rang de ce premier. Rien ici ne sélectionne la Tour, `kappa`, `m`, `C-` ou `C+`
à partir d'un premier.

`PMemberCarriesCentralStateAtItsPlace` est ACQUIS par les maîtres et n'est pas
prouvé ici ; aucun terme de ce module n'est inhabité par une preuve de
`RiemannHypothesis`.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 1. L'énoncé acquis, sur la loi de centralité -/

/-- **§68-69 + §71, lus sur l'état propre du membre, sans cardinal un.**

Le membre porte un état `(k, m)`, avec `m > 0`, dont la cellule algébrique
possède un ensemble de nombres trouvés non vide, et dont le premier CENTRAL est
exactement celui fixé par la place propre du membre du côté des zéros
(`fnCanonicalAnchorPrime`, `Master/CanonicalZeroIndex.lean`).

Aucune clause n'impose que cet ensemble soit un singleton : c'est la seule
différence avec `PMemberCarriesCanonicalStateAtItsPlace`
(`Master/Definitive/StateProduction.lean`), et c'est exactement la correction
de la loi retirée. -/
def PMemberCarriesCentralStateAtItsPlace : Prop :=
  ∀ z : TUpperNonTrivialZetaZero,
    ∃ (k : ℤ) (m : ℕ) (hm : 0 < m),
      0 < cellFoundPrimesCard (tCompositeTowerCell z k m hm) ∧
        cellCentralPrime (tCompositeTowerCell z k m hm) =
          fnCanonicalAnchorPrime z

/-! ## 2. L'opérateur produit par cet état -/

/-- **L'opérateur de Tour obtenu de l'état du membre.**  Ses coordonnées
`kappa` et `span` en chaque `z` sont exactement l'adresse d'entrée et le nombre
d'étages portés par l'état du membre : aucune valeur nouvelle n'est inventée. -/
noncomputable def fnCentralTowerOperatorOfMemberState
    (h : PMemberCarriesCentralStateAtItsPlace) : TZetaCanonicalTowerOperator where
  kappa := fun z => (h z).choose
  span := fun z => (h z).choose_spec.choose
  span_pos := fun z => (h z).choose_spec.choose_spec.choose

/-- La cellule de l'opérateur produit est exactement la cellule de l'état
choisi : égalité définitionnelle, jamais re-dérivée. -/
theorem thm_centralTowerOperatorOfMemberState_cell
    (h : PMemberCarriesCentralStateAtItsPlace) (z : TUpperNonTrivialZetaZero) :
    (fnCentralTowerOperatorOfMemberState h).cell z =
      tCompositeTowerCell z (h z).choose (h z).choose_spec.choose
        (h z).choose_spec.choose_spec.choose := rfl

/-! ## 3. La centralité, sur CE MÊME opérateur -/

/-- **La loi de centralité, prouvée sur l'opérateur produit.**

L'ensemble des nombres trouvés de la cellule du membre est non vide ; son
premier central est donc un vrai premier, et il est à l'intérieur de
l'intervalle algébrique. Rien n'exige que cet ensemble soit un singleton. -/
theorem thm_centralTowerOperatorOfMemberState_centrality
    (h : PMemberCarriesCentralStateAtItsPlace) :
    PCanonicalCentralityT1 (fnCentralTowerOperatorOfMemberState h) := by
  intro z
  have hCard :
      0 < cellFoundPrimesCard ((fnCentralTowerOperatorOfMemberState h).cell z) :=
    (h z).choose_spec.choose_spec.choose_spec.1
  exact ⟨hCard, thm_cellCentralPrime_isPrime hCard,
    (thm_cellCentralPrime_in_interval hCard).1,
    (thm_cellCentralPrime_in_interval hCard).2⟩

/-! ## 4. §71 sur CE MÊME opérateur, puis la loi locale -/

/-- **La place canonique du membre EST sa place propre.**  Le premier central
de la cellule de l'opérateur produit est le premier assis à l'indice propre du
membre dans la branche supérieure. -/
theorem thm_centralTowerOperatorOfMemberState_placeIsMemberIndex
    (h : PMemberCarriesCentralStateAtItsPlace) :
    PCentralPlaceIsMemberIndex (fnCentralTowerOperatorOfMemberState h) :=
  fun z => (h z).choose_spec.choose_spec.choose_spec.2

/-- **La loi locale du transport, sur CE MÊME opérateur.**  Un passage
consécutif véritable avance la place propre du membre d'exactement une unité,
donc les deux premiers centraux du passage sont les deux extrémités d'une même
place de l'unique histoire première. -/
theorem thm_centralTowerOperatorOfMemberState_localLaw
    (h : PMemberCarriesCentralStateAtItsPlace) :
    PCentralLocalLawPassageIsPlace (fnCentralTowerOperatorOfMemberState h) :=
  thm_centralLocalLaw_of_placeIsMemberIndex
    (thm_centralTowerOperatorOfMemberState_placeIsMemberIndex h)

/-- **Le transport membre-sensible, sur CE MÊME opérateur.**  La loi locale est
produite ci-dessus ; R-PASS est l'attribut constitutif du transport fixé par
§12. Les deux composantes de T2 restent, comme le maître l'impose, les deux
projections d'un seul objet. -/
noncomputable def fnCentralTransportOfMemberState
    (h : PMemberCarriesCentralStateAtItsPlace)
    (hNullity :
      PCentralPassageNullityConservation (fnCentralTowerOperatorOfMemberState h)) :
    TCentralMemberSensitiveTransport (fnCentralTowerOperatorOfMemberState h) :=
  fnCentralTransport_of_placeIndex
    (thm_centralTowerOperatorOfMemberState_placeIsMemberIndex h) hNullity

/-- **`RiemannHypothesis` sur l'état du membre et R-PASS.**  Deux entrées
nommées, sur un seul et même opérateur, et rien d'autre. -/
theorem riemannHypothesis_of_memberState_and_rpass
    (h : PMemberCarriesCentralStateAtItsPlace)
    (hNullity :
      PCentralPassageNullityConservation (fnCentralTowerOperatorOfMemberState h)) :
    RiemannHypothesis :=
  riemannHypothesis_of_terminalRoute (fnCentralTransportOfMemberState h hNullity)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.PMemberCarriesCentralStateAtItsPlace
#check @RHV2Fresh.RHV2Definitive.fnCentralTowerOperatorOfMemberState
#check @RHV2Fresh.RHV2Definitive.thm_centralTowerOperatorOfMemberState_centrality
#check @RHV2Fresh.RHV2Definitive.thm_centralTowerOperatorOfMemberState_placeIsMemberIndex
#check @RHV2Fresh.RHV2Definitive.thm_centralTowerOperatorOfMemberState_localLaw
#check @RHV2Fresh.RHV2Definitive.fnCentralTransportOfMemberState
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_memberState_and_rpass
