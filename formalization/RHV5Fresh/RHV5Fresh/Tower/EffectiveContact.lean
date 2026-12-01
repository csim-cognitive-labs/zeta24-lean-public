/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.AuthenticContacts

/-!
# RHV5 — contact effectif sans adresse discrète

Cette interface de certification ne manipule ni `k`, ni `kappa`, ni `m`, ni
`TTowerWindow`, ni `effectiveAddress`, ni `canonicalAddress`.

Objet sémantique actif :

    vrai zéro de zêta
      -> coordonnées propres (beta,T)
      -> Tour propre
      -> deux contacts propres C-, C+
      -> décodage exact du même (beta,T).

Le producteur conforme au contrat révisé du 2026-09-20 est maintenant
`M9AuthenticContacts.authenticStateFromZero` (dans le namespace RHV5Fresh) :
M9 précède son sélecteur calculé. Les certificats présents restent indépendants
de ce choix et s'appliquent directement aux états ainsi produits.

IMPORTANT : `TTrueHarmonicTowerState z` certifie les lois de contacts et leur
zéro source. Ses champs ne certifient pas la sélection par le vrai événement
de Tour. Les projections ci-dessous sont conditionnelles à l'état fourni ;
leur nom n'établit pas son authenticité événementielle.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Coordonnées continues de la Tour propre, directement issues du vrai zéro. -/
structure TTrueTowerCoordinates (z : TUpperNonTrivialZetaZero) where
  beta : ℝ
  height : ℝ
  beta_eq : beta = rZeroRadialPosition z.1
  height_eq : height = rZeroHeight z.1

/-- Le vrai zéro produit ses seules coordonnées causales utiles : (beta,T). -/
def trueTowerCoordinates
    (z : TUpperNonTrivialZetaZero) : TTrueTowerCoordinates z where
  beta := rZeroRadialPosition z.1
  height := rZeroHeight z.1
  beta_eq := rfl
  height_eq := rfl

theorem thm_trueTowerCoordinates_beta
    (z : TUpperNonTrivialZetaZero) :
    (trueTowerCoordinates z).beta = rZeroRadialPosition z.1 :=
  rfl

theorem thm_trueTowerCoordinates_height
    (z : TUpperNonTrivialZetaZero) :
    (trueTowerCoordinates z).height = rZeroHeight z.1 :=
  rfl

theorem thm_trueTowerCoordinates_beta_positive
    (z : TUpperNonTrivialZetaZero) :
    0 < (trueTowerCoordinates z).beta := by
  rw [thm_trueTowerCoordinates_beta]
  exact thm_zeroRadialPosition_positive z.1

theorem thm_trueTowerCoordinates_height_positive
    (z : TUpperNonTrivialZetaZero) :
    0 < (trueTowerCoordinates z).height := by
  rw [thm_trueTowerCoordinates_height]
  exact thm_trueMember_height_positive z

/-! ## Contacts effectifs = projections de l'état propre, sans sélection -/

/-- Contact inférieur de l'état fourni. -/
noncomputable def effectiveContactMinus
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℝ :=
  stateContactMinus S

/-- Contact supérieur du même état fourni. -/
noncomputable def effectiveContactPlus
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℝ :=
  stateContactPlus S

theorem thm_effectiveContactMinus_positive
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    0 < effectiveContactMinus S :=
  S.contactMinus_pos

theorem thm_effectiveContactPlus_positive
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    0 < effectiveContactPlus S :=
  S.contactPlus_pos

theorem thm_effectiveContacts_ordered
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    effectiveContactMinus S < effectiveContactPlus S :=
  S.ordered

/-! ## Certification inverse : les contacts redonnent exactement le zéro source -/

/-- Les deux contacts propres redonnent exactement la hauteur T du zéro source. -/
theorem thm_effectiveContacts_decode_height
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    S.rDecodedHeight = (trueTowerCoordinates z).height := by
  rw [thm_trueTowerCoordinates_height]
  exact S.thm_decodedHeight_eq_zeroHeight

/-- Les deux contacts propres redonnent exactement beta du zéro source. -/
theorem thm_effectiveContacts_decode_beta
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    S.rDecodedRadialPosition = (trueTowerCoordinates z).beta := by
  rw [thm_trueTowerCoordinates_beta]
  exact S.thm_decodedRadialPosition_eq_zeroRadialPosition

/-- Boucle de fidélité complète :
    contacts d'un état fourni -> même support du zéro source.
    Ce certificat ne construit pas l'état depuis le zéro. -/
theorem thm_effectiveContacts_decode_source
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    Complex.mk S.rDecodedRadialPosition S.rDecodedHeight = cZeroSupport z.1 :=
  S.thm_contacts_decode_same_member

/-- La largeur des deux contacts effectifs est exactement pi/T du même zéro. -/
theorem thm_effectiveContacts_width
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    Real.log (effectiveContactPlus S) - Real.log (effectiveContactMinus S) =
      Real.pi / (trueTowerCoordinates z).height := by
  rw [thm_trueTowerCoordinates_height]
  exact S.consecutive_width

/-- La loi tangentielle certifie beta et T du même zéro.
Elle vérifie les contacts déjà portés par l'état ; elle ne les sélectionne pas. -/
theorem thm_effectiveContacts_tangentLaw
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    (trueTowerCoordinates z).beta *
        Real.tan
          ((trueTowerCoordinates z).height *
            Real.log (effectiveContactMinus S)) =
      (trueTowerCoordinates z).height := by
  rw [thm_trueTowerCoordinates_beta, thm_trueTowerCoordinates_height]
  exact S.tangent_law

/-- Une même paire de vrais contacts ne peut coder deux vrais zéros distincts. -/
theorem thm_same_effectiveContacts_sameMember
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (SLeft : TTrueHarmonicTowerState zLeft)
    (SRight : TTrueHarmonicTowerState zRight)
    (hMinus : effectiveContactMinus SLeft = effectiveContactMinus SRight)
    (hPlus : effectiveContactPlus SLeft = effectiveContactPlus SRight) :
    zLeft = zRight := by
  exact TTrueHarmonicTowerState.thm_same_true_contacts_same_member
    SLeft SRight hMinus hPlus

/-- La cellule est calculée depuis les contacts de l'état fourni. -/
noncomputable def effectiveCell
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    TAlgebraicInterval :=
  S.terminalCell

theorem thm_effectiveCell_endpoints
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    (effectiveCell S).rLeftEndpoint = effectiveContactMinus S ∧
      (effectiveCell S).rRightEndpoint = effectiveContactPlus S :=
  ⟨rfl, rfl⟩

/-- L'égalité des cellules ne permet pas de changer silencieusement de membre. -/
theorem thm_same_effectiveCell_sameMember
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w)
    (h : effectiveCell S = effectiveCell W) : z = w := by
  exact thm_same_effectiveContacts_sameMember S W
    (congrArg TAlgebraicInterval.rLeftEndpoint h)
    (congrArg TAlgebraicInterval.rRightEndpoint h)

/-- À hauteur fixée, le contact inférieur suffit à identifier le membre.
    Les lois sont utilisées exclusivement comme certificats inverses. -/
theorem thm_sameHeight_sameEffectiveMinus_sameMember
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1)
    (hMinus : effectiveContactMinus S = effectiveContactMinus W) : z = w := by
  have hLog : Real.log W.contactPlus = Real.log S.contactPlus := by
    have hs := S.consecutive_width
    have hw := W.consecutive_width
    change S.contactMinus = W.contactMinus at hMinus
    rw [hHeight, ← hMinus] at hw
    linarith
  have hPlus : S.contactPlus = W.contactPlus := by
    have h := congrArg Real.exp hLog
    simpa only [Real.exp_log S.contactPlus_pos, Real.exp_log W.contactPlus_pos] using h.symm
  exact thm_same_effectiveContacts_sameMember S W hMinus hPlus

/-!
La couche `Tower/M9AuthenticContacts.lean` instancie ces certificats avec le
producteur désormais spécifié par les maîtres, sans adresse fournie en argument.
-/

end RHV5Fresh
