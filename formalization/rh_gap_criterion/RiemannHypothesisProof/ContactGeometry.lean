/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# GÉOMÉTRIE DES VRAIS CONTACTS — POINTS RÉELS UNIQUEMENT

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` §§12–14 et
`docs/RH_STRATEGIE_MATHEMATIQUE.md` §7.

L'API active ne contient aucune branche, aucun `k`, aucun `contactIndex`, aucun sélecteur
périodique. Les objets publics sont les deux vrais points réels `(L,R)` et les inversions E44
déjà établies dans le corpus.

Aucune nouvelle théorie des contacts n'est introduite ici.
-/
import RiemannHypothesisProof.ZeroSymmetries
import RhGapCriterion.TrueZeroTangentContactGeometry

noncomputable section

namespace RiemannHypothesisProof

/-- §12 — la paire réelle ordonnée de contacts. -/
abbrev ContactPairForZero := ℝ × ℝ

def LeftContactForZero (C : ContactPairForZero) : ℝ := C.1
def RightContactForZero (C : ContactPairForZero) : ℝ := C.2

/-- Inversion exacte de Gamma depuis les deux contacts et l'étage positif. -/
noncomputable def GammaFromContacts (C : ContactPairForZero) (stage : ℕ) : ℝ :=
  RhGap.e44RecoveredGamma C.1 C.2 stage

/-- Inversion exacte de Beta depuis les deux contacts et l'étage positif. -/
noncomputable def BetaFromContacts (C : ContactPairForZero) (stage : ℕ) : ℝ :=
  RhGap.e44TangentRecoveredBeta C.1 C.2 stage

noncomputable def ZeroFromContacts (C : ContactPairForZero) (stage : ℕ) : ℂ :=
  ⟨BetaFromContacts C stage, GammaFromContacts C stage⟩

/-- La loi de largeur logarithmique des deux vrais contacts suffit à relire Gamma.
Elle est énoncée directement sur `L,R`; aucun indice périodique n'intervient. -/
theorem ContactsRecoverGamma
    {C : ContactPairForZero} {stage : ℕ} (hstage : 1 ≤ stage)
    {gamma : ℝ} (hgamma : gamma ≠ 0)
    (hwidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / gamma) :
    GammaFromContacts C stage = gamma := by
  unfold GammaFromContacts RhGap.e44RecoveredGamma
  rw [hwidth]
  have hm0Nat : stage ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hstage)
  have hm0 : (stage : ℝ) ≠ 0 := by exact_mod_cast hm0Nat
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hscale : (stage : ℝ) * Real.pi ≠ 0 := mul_ne_zero hm0 hpi
  field_simp [hscale, hgamma]

/-- La loi tangentielle éliminée canonique suffit à relire Beta depuis les mêmes contacts. -/
theorem ContactsRecoverBeta
    {C : ContactPairForZero} {stage : ℕ} (hstage : 1 ≤ stage)
    {beta : ℝ} (hbeta : beta ≠ 0)
    (hLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage beta) :
    BetaFromContacts C stage = beta := by
  exact RhGap.e44TangentRecoveredBeta_eq hstage hbeta hLaw

/-- §12 — les deux lois canoniques sur la même paire réelle restituent exactement le même
vrai membre. Ce théorème ne définit pas les contacts : il applique leurs inversions déjà prouvées. -/
theorem ContactsRecoverZeroIdentity
    {rho : ℂ} (hrho : ZeroNonTrivial rho)
    {C : ContactPairForZero} {stage : ℕ} (hstage : 1 ≤ stage)
    (hwidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / GammaForZero rho)
    (hLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage (BetaForZero rho)) :
    ZeroFromContacts C stage = rho := by
  have hbeta : BetaForZero rho ≠ 0 := ne_of_gt hrho.re_pos
  have hgamma : GammaForZero rho ≠ 0 := hrho.im_ne_zero
  apply Complex.ext
  · exact ContactsRecoverBeta hstage hbeta hLaw
  · exact ContactsRecoverGamma hstage hgamma hwidth

/-- Une même paire réelle qui relit exactement deux vrais membres relit le même nombre complexe. -/
theorem SameRealContactPairGivesSameZero
    {rho sigma : ℂ} (hrho : ZeroNonTrivial rho) (hsigma : ZeroNonTrivial sigma)
    {C : ContactPairForZero} {stage : ℕ} (hstage : 1 ≤ stage)
    (hrWidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / GammaForZero rho)
    (hsWidth : RhGap.e44Delta C.1 C.2 = (stage : ℝ) * Real.pi / GammaForZero sigma)
    (hrLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage (BetaForZero rho))
    (hsLaw : RhGap.E44TangentEliminatedLaw C.1 C.2 stage (BetaForZero sigma)) :
    rho = sigma := by
  have hr := ContactsRecoverZeroIdentity hrho hstage hrWidth hrLaw
  have hs := ContactsRecoverZeroIdentity hsigma hstage hsWidth hsLaw
  exact hr.symm.trans hs

/-- §14 — un membre OFF et son vrai miroir ne peuvent être relus par la même paire réelle.
La preuve utilise uniquement l'inversion Beta déjà prouvée : une même paire ne peut récupérer
simultanément `beta` et `1-beta` sauf au point fixe `1/2`. -/
theorem NonCentralFunctionalMirrorCannotShareSameContacts
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2)
    {C : ContactPairForZero} {stage : ℕ} (hstage : 1 ≤ stage) :
    ¬ (RhGap.E44TangentEliminatedLaw C.1 C.2 stage (rho : ℂ).re ∧
        RhGap.E44TangentEliminatedLaw C.1 C.2 stage (1 - (rho : ℂ).re)) := by
  rintro ⟨hDirect, hMirror⟩
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  have hbeta : (rho : ℂ).re ≠ 0 := ne_of_gt hstrip.1
  have hmirrorBeta : 1 - (rho : ℂ).re ≠ 0 := by linarith [hstrip.2]
  have hDirectRecover : BetaFromContacts C stage = (rho : ℂ).re :=
    ContactsRecoverBeta hstage hbeta hDirect
  have hMirrorRecover : BetaFromContacts C stage = 1 - (rho : ℂ).re :=
    ContactsRecoverBeta hstage hmirrorBeta hMirror
  have hb : (rho : ℂ).re = 1 - (rho : ℂ).re := hDirectRecover.symm.trans hMirrorRecover
  apply hoff
  linarith

end RiemannHypothesisProof
