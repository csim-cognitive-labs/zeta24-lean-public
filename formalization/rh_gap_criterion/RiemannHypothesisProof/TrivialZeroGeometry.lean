/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# §2.2, §19 — GÉOMÉTRIE PROPRE DU RÉGIME TRIVIAL

Traduction de `docs/RH_STRATEGIE_MATHEMATIQUE.md` §2.2 et §19, sous l'autorité de
`docs/RH_STRATEGIE_SEMANTIQUE.md` §4–§6.

Le régime trivial possède sa **géométrie propre**, et elle ne contamine jamais le régime non
trivial :

* les zéros triviaux vivent sur le demi-axe réel négatif : `GammaForZero = 0` ;
* ils sont donc **sans paire de contacts** : la géométrie tangentielle exige `GammaForZero ≠ 0`,
  et l'inversion `GammaFromContacts` diverge en hauteur nulle ;
* ils sont fixes par conjugaison, et n'ont pas de miroir fonctionnel distinct dans leur
  famille ;
* leur multiplicité est **exactement 1** : le fond trivial est un fond fixe, sans multiplicité
  libre ;
* aucun quartet non trivial ne modifie cette famille.

La preuve de la simplicité analytique est réutilisée depuis le corpus historique
(`RhGapCriterion.ZetaTrivialZeroSimplicityP4_5`), et **exposée une seule fois** sous le nom
canonique `ZeroTrivialMultiplicityIsOne`, conformément à la règle de réutilisation.
-/
import RiemannHypothesisProof.ContactGeometry
import RhGapCriterion.ZetaTrivialZeroSimplicityP4_5

namespace RiemannHypothesisProof

/-- Recollement : le zéro trivial d'indice `n` du maître est l'objet analytique historique. -/
theorem ZeroTrivialAtIndex_eq (n : ℕ) :
    RhGap.trivialZetaZeroAt n = (-2 * ((n : ℂ) + 1)) := by
  unfold RhGap.trivialZetaZeroAt
  push_cast
  ring

/-- §2.2 — **la multiplicité d'un zéro trivial est exactement 1.**

Théorème inconditionnel : aucune hypothèse hors ligne, aucune hypothèse de centralité. -/
theorem ZeroTrivialMultiplicityIsOne {rho : ℂ} (h : ZeroTrivial rho) :
    analyticOrderAt riemannZeta rho = 1 := by
  obtain ⟨n, rfl⟩ := h
  rw [← ZeroTrivialAtIndex_eq n]
  exact RhGap.analyticOrderAt_riemannZeta_trivial_eq_one n

/-- §2.2, §19 — **le fond trivial est un fond FIXE et sans multiplicité libre.** Chaque zéro
trivial consomme exactement une place dans le recensement de zêta. -/
theorem ZeroTrivialFamilyIsFixedUnitBackground {rho : ℂ} (h : ZeroTrivial rho) :
    ZeroZeta rho ∧ analyticOrderAt riemannZeta rho = 1 :=
  ⟨ZeroTrivialIsZeroZeta h, ZeroTrivialMultiplicityIsOne h⟩

/-- §2.2 — **géométrie propre : un zéro trivial n'a pas de hauteur, donc pas de paire de
contacts.**

La géométrie tangentielle du §4 est définie par division par `GammaForZero` ; en régime trivial
cette hauteur est nulle. Le régime trivial est donc géométriquement disjoint du régime non
trivial, et aucune cellule, aucun centre, aucun premier central ne lui est attaché. -/
theorem ZeroTrivialHasNoContactGeometry {rho : ℂ} (h : ZeroTrivial rho) :
    GammaForZero rho = 0 ∧ ¬ ZeroNonTrivial rho := by
  refine ⟨ZeroTrivialHasZeroGamma h, ?_⟩
  intro hn
  exact hn.notZeroTrivial h

/-- §2.2 — **le miroir fonctionnel d'un zéro trivial reste à hauteur nulle** : la famille
triviale n'engendre aucune collision de hauteur entre deux membres non triviaux. -/
theorem ZeroTrivialMirrorStaysAtZeroHeight {rho : ℂ} (h : ZeroTrivial rho) :
    GammaForZero (FunctionalMirrorForZero rho) = 0 := by
  rw [FunctionalMirrorPreservesGamma]
  exact ZeroTrivialHasZeroGamma h

/-- §19 — **un quartet non trivial ne modifie jamais la famille triviale.** Les quatre membres
du quartet sont non triviaux, donc aucun d'eux n'appartient à la famille triviale. -/
theorem FunctionalQuartetDoesNotModifyZeroTrivialFamily {rho : ℂ} (h : ZeroNonTrivial rho) :
    ¬ ZeroTrivial rho ∧ ¬ ZeroTrivial (FunctionalMirrorForZero rho) ∧
      ¬ ZeroTrivial (ConjugateForZero rho) ∧
      ¬ ZeroTrivial (ConjugateFunctionalMirrorForZero rho) :=
  ⟨h.notZeroTrivial,
   (FunctionalMirrorForZeroIsZeroNonTrivial h).notZeroTrivial,
   (ConjugateForZeroIsZeroNonTrivial h).notZeroTrivial,
   (ConjugateForZeroIsZeroNonTrivial (FunctionalMirrorForZeroIsZeroNonTrivial h)).notZeroTrivial⟩

/-- §19 — **tout zéro compensateur doit appartenir à la source non triviale**, jamais au fond
trivial : le fond trivial est fixe et de multiplicité unitaire. -/
theorem EveryCompensatingZeroMustBelongToCompleteNonTrivialZeroSource {rho : ℂ}
    (h : ZeroZeta rho) (hg : GammaForZero rho ≠ 0) : ¬ ZeroTrivial rho := by
  intro ht
  exact hg (ZeroTrivialHasZeroGamma ht)

end RiemannHypothesisProof
