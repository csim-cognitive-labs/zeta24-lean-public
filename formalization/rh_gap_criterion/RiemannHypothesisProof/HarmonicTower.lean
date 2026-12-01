/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# TOUR HARMONIQUE — TRANSPORT DU MÊME MEMBRE PAR SES VRAIS CONTACTS

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` puis
`docs/RH_STRATEGIE_MATHEMATIQUE.md`.

La Tour ne possède aucun sélecteur public de contact. Son objet est la paire réelle `(L,R)`
transportée avec un étage positif et les deux lois tangentielles qui permettent de relire
exactement `Gamma` puis `Beta` du même membre.

Aucun `branch`, `k` ou `contactIndex` n'appartient à l'API publique de ce module.
-/
import RiemannHypothesisProof.ContactGeometry
import RiemannHypothesisProof.ZeroGrammar

noncomputable section

namespace RiemannHypothesisProof

/-- Déformation radiale du membre ; elle est indépendante de l'étage. -/
def RadialDeformationForZero (rho : ℂ) : ℝ := 1 - 2 * BetaForZero rho

/--
État canonique de la Tour pour le même membre `rho`.

Les champs `width_law` et `tangent_law` ne sont pas des hypothèses terminales : ils sont les
deux équations tangentielles qui définissent une réalisation de contacts du membre et dont
`ContactGeometry.lean` a déjà démontré l'inversion exacte.
-/
structure HarmonicTower (rho : ℂ) where
  contacts : ContactPairForZero
  stage : ℕ
  stage_pos : 1 ≤ stage
  width_law :
    RhGap.e44Delta contacts.1 contacts.2 =
      (stage : ℝ) * Real.pi / GammaForZero rho
  tangent_law :
    RhGap.E44TangentEliminatedLaw contacts.1 contacts.2 stage (BetaForZero rho)

namespace HarmonicTower

variable {rho : ℂ}

/-- Les deux inversions tangentielles relisent exactement le zéro transporté. -/
theorem recoversZeroIdentity (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho) :
    ZeroFromContacts H.contacts H.stage = rho :=
  ContactsRecoverZeroIdentity hrho H.stage_pos H.width_law H.tangent_law

/-- La Tour conserve exactement la hauteur du même membre. -/
theorem recoversGamma (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho) :
    GammaFromContacts H.contacts H.stage = GammaForZero rho :=
  ContactsRecoverGamma H.stage_pos hrho.im_ne_zero H.width_law

/-- La Tour conserve exactement la position radiale du même membre. -/
theorem recoversBeta (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho) :
    BetaFromContacts H.contacts H.stage = BetaForZero rho :=
  ContactsRecoverBeta H.stage_pos (ne_of_gt hrho.re_pos) H.tangent_law

/-- Toute propriété du membre est conservée par substitution de l'identité reconstruite. -/
theorem preservesMemberProperty
    (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho)
    {P : ℂ → Prop} (hP : P rho) :
    P (ZeroFromContacts H.contacts H.stage) := by
  rw [H.recoversZeroIdentity hrho]
  exact hP

/-- Toute lecture fonctionnelle du membre est conservée par la Tour. -/
theorem preservesMemberValue
    (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho)
    {α : Type} (F : ℂ → α) :
    F (ZeroFromContacts H.contacts H.stage) = F rho := by
  rw [H.recoversZeroIdentity hrho]

/-- La multiplicité n'est jamais modifiée par le transport du même membre. -/
theorem preservesMultiplicity (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho) :
    MultiplicityForZero (ZeroFromContacts H.contacts H.stage) = MultiplicityForZero rho :=
  H.preservesMemberValue hrho MultiplicityForZero

/-- La Tour ne crée ni ne remplace un zéro : elle relit le même vrai zéro non trivial. -/
theorem preservesZeroNonTrivial (H : HarmonicTower rho) (hrho : ZeroNonTrivial rho) :
    ZeroNonTrivial (ZeroFromContacts H.contacts H.stage) :=
  H.preservesMemberProperty hrho hrho

end HarmonicTower

/-!
## Existence d'une réalisation tangentielle sans sélecteur public

La paramétrisation tangentielle historique peut employer un entier en interne pour exhiber une
paire satisfaisant les deux lois. Cet entier n'est pas exposé par `HarmonicTower` et n'intervient
jamais dans l'inversion `(L,R,stage) -> Gamma -> Beta`.
-/

/-- Toute hauteur positive vraie admet une réalisation de Tour à l'étage un. -/
noncomputable def HarmonicTower.ofPositiveZero
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (hgamma : 0 < GammaForZero rho) :
    HarmonicTower rho := by
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, hrho⟩
  refine {
    contacts :=
      (RhGap.trueZeroTangentContact z 0,
        RhGap.trueZeroTangentStageRight z 0 1)
    stage := 1
    stage_pos := by norm_num
    width_law := ?_
    tangent_law := ?_
  }
  · simpa [z, GammaForZero, RhGap.trueZeroTangentContact,
      RhGap.trueZeroTangentStageRight] using
      (RhGap.e44Delta_tangentStage
        (beta := rho.re) (gamma := rho.im) (ne_of_gt hgamma) (0 : ℤ) 1)
  · change RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact z 0)
      (RhGap.trueZeroTangentStageRight z 0 1) 1 (BetaForZero rho)
    simpa [z, BetaForZero, GammaForZero] using
      (RhGap.trueZero_tangentStage_satisfies_corrected_E44
        z hgamma (m := 1) (by norm_num) (0 : ℤ))

/-- La réalisation positive relit exactement le membre dont elle provient. -/
theorem HarmonicTower.ofPositiveZero_recoversIdentity
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (hgamma : 0 < GammaForZero rho) :
    ZeroFromContacts (HarmonicTower.ofPositiveZero hrho hgamma).contacts
        (HarmonicTower.ofPositiveZero hrho hgamma).stage = rho :=
  (HarmonicTower.ofPositiveZero hrho hgamma).recoversZeroIdentity hrho

/-! ## Déformation radiale -/

/-- Hors du centre, la déformation radiale est non nulle. -/
theorem NonCentralZeroHasNonZeroRadialDeformation
    {rho : ℂ} (hoff : BetaForZero rho ≠ 1 / 2) :
    RadialDeformationForZero rho ≠ 0 := by
  unfold RadialDeformationForZero
  intro h
  apply hoff
  linarith

/-- La déformation s'annule exactement au point fixe du miroir. -/
theorem RadialDeformationForZero_eq_zero_iff (rho : ℂ) :
    RadialDeformationForZero rho = 0 ↔ BetaForZero rho = 1 / 2 := by
  unfold RadialDeformationForZero
  constructor <;> intro h <;> linarith

/-- Le miroir porte la déformation radiale opposée. -/
theorem FunctionalMirrorHasOppositeRadialDeformation (rho : ℂ) :
    RadialDeformationForZero (FunctionalMirrorForZero rho) =
      -RadialDeformationForZero rho := by
  unfold RadialDeformationForZero
  rw [FunctionalMirrorComplementsBeta]
  ring

/-- La déformation OFF ne dépend d'aucun étage et persiste donc dans toute réalisation de Tour. -/
theorem RadialDeformationPersistsInHarmonicTower
    {rho : ℂ} (hoff : BetaForZero rho ≠ 1 / 2) (H : HarmonicTower rho) :
    RadialDeformationForZero rho ≠ 0 :=
  NonCentralZeroHasNonZeroRadialDeformation hoff

end RiemannHypothesisProof
