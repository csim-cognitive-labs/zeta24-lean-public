/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# §16 — NON-COMPENSATION INDIVIDUELLE

Traduction de `docs/RH_STRATEGIE_MATHEMATIQUE.md` §16, sous l'autorité de
`docs/RH_STRATEGIE_SEMANTIQUE.md` §28–§30.

La non-compensation n'est pas un commentaire ajouté après la contradiction 2 : c'est ce qui
transporte une déformation individuelle jusqu'à l'observable arithmétique.

**Portée exacte de ce fichier.** Il démontre la non-compensation **au niveau des contacts et de
la grammaire des zéros** : aucune agrégation collective ne peut rendre deux membres distincts
indiscernables tant qu'on les lit par leurs contacts. Il ne démontre PAS la non-compensation
dans l'observable arithmétique reconstruit : c'est exactement l'obligation C4, laissée ouverte
dans `CriticalObligations.lean`.
-/
import RiemannHypothesisProof.PrimeBlockFirstReturn

namespace RiemannHypothesisProof

/-- §20 — **les contacts récupèrent la donnée individuelle du zéro** : Beta, Gamma et
l'identité complète du membre. -/
theorem ContactsRecoverIndividualZeroData {rho : ℂ} (h : ZeroNonTrivial rho)
    (H : HarmonicTower rho) :
    GammaFromContacts H.contacts H.stage = GammaForZero rho ∧
      BetaFromContacts H.contacts H.stage = BetaForZero rho ∧
      ZeroFromContacts H.contacts H.stage = rho :=
  ⟨H.recoversGamma h, H.recoversBeta h, H.recoversZeroIdentity h⟩

/-- §20 — **la Tour conserve la lecture individuelle du membre.** -/
theorem HarmonicTowerPreservesIndividualZeroReading {rho : ℂ} (h : ZeroNonTrivial rho)
    (Hs Ht : HarmonicTower rho) :
    ZeroFromContacts Hs.contacts Hs.stage =
      ZeroFromContacts Ht.contacts Ht.stage := by
  rw [Hs.recoversZeroIdentity h, Ht.recoversZeroIdentity h]

/-- §20 — **la lecture individuelle exige la récupérabilité par les contacts.** -/
theorem IndividualZeroReadingRequiresContactRecoverability
    {rho sigma : ℂ} (hr : ZeroNonTrivial rho) (hsg : ZeroNonTrivial sigma)
    {C : ContactPairForZero} {stage : ℕ} (hs : 1 ≤ stage)
    (hrWidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / GammaForZero rho)
    (hsWidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / GammaForZero sigma)
    (hrLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage (BetaForZero rho))
    (hsLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage (BetaForZero sigma)) :
    rho = sigma :=
  SameRealContactPairGivesSameZero hr hsg hs hrWidth hsWidth hrLaw hsLaw

/-- §20 — **une compensation collective n'efface jamais un membre individuel.** -/
theorem CollectiveCompensationDoesNotEraseIndividualZero
    {rho sigma : ℂ} (hr : ZeroNonTrivial rho) (hsg : ZeroNonTrivial sigma)
    (Hr : HarmonicTower rho) (Hs : HarmonicTower sigma) (hne : rho ≠ sigma) :
    Hr.contacts ≠ Hs.contacts ∨ Hr.stage ≠ Hs.stage := by
  by_contra h
  push_neg at h
  apply hne
  calc
    rho = ZeroFromContacts Hr.contacts Hr.stage := (Hr.recoversZeroIdentity hr).symm
    _ = ZeroFromContacts Hs.contacts Hs.stage := by rw [h.1, h.2]
    _ = sigma := Hs.recoversZeroIdentity hsg

/-- §22 — **l'identité du zéro est conservée tout au long de la chaîne effectivement
démontrée.** Composition des théorèmes précédents, sans hypothèse nouvelle. -/
theorem ZeroIdentityIsPreservedAcrossWholeProof {rho : ℂ} (h : ZeroNonTrivial rho)
    (H : HarmonicTower rho) :
    ZeroFromContacts H.contacts H.stage = rho ∧
      (BetaFromContacts H.contacts H.stage, GammaFromContacts H.contacts H.stage) =
        (BetaForZero rho, GammaForZero rho) ∧
      ZeroNonTrivial rho :=
  ⟨H.recoversZeroIdentity h, by rw [H.recoversBeta h, H.recoversGamma h], h⟩

end RiemannHypothesisProof
