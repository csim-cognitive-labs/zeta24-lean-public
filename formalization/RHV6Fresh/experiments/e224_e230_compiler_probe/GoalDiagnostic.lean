/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw
import RHV6Fresh.Terminal.RegimeTransportAudit

/-!
# E224–E230, Partie II — diagnostic du but `DemonstrationChain.lean:399` (module EXPÉRIMENTAL, HORS du graphe de build)

Non importé par `RHV6Fresh.lean`, hors du glob du lakefile. Compilé seul :
`lake env lean experiments/e224_e230_compiler_probe/GoalDiagnostic.lean`.

Les hypothèses sont exactement celles de `radial_conservation_anchored` (`h₁`, `p`, `hE`, `hV`, `hOn`, `hHist`). Le module de
la chaîne porte le but ouvert et ne peut pas être importé : l'ancre `h₁` est reçue en hypothèse (théorème du dépôt,
`anchor_canonical_one`).

Contenu :
- variantes A (facteur radial), B (position radiale), C (défaut de fibre) : trois buts NON FERMÉS volontaires ;
- relations A ⟺ B, B ⟺ énoncé original, B ⟺ C : FERMÉES ;
- test témoin `hMissing` (le but lui-même en hypothèse) et test d'une propriété intermédiaire (énergie harmonique
  stationnaire) : FERMÉS. Ni l'un ni l'autre n'est une preuve : ils vérifient que le but terminal est bien identifié.
Aucun `sorry`, aucun `admit`, aucun axiome.
-/

namespace RHV6Fresh
open RHV3Lean

/-! ## Variantes (buts non fermés, volontaires) -/

set_option pp.all true in
/-- **Variante A** : but radial original (pp.all). -/
theorem variantA_radialFactor (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) :
    radialFactor ⟨p.zLaterMember, hL⟩ = 1 := by
  trace_state

/-- **Variante B** : but en position radiale. -/
theorem variantB_position (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = 1 / 2 := by
  trace_state

/-- **Variante C** : but en défaut de fibre (aucun membre bas à la hauteur d'arrivée). -/
theorem variantC_fiber (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    lowFiberCount (rZeroHeight p.zLaterMember) = 0 := by
  trace_state

/-! ## Relations entre variantes (fermées) -/

/-- A ⟺ B : classement géométrique du facteur radial (phase de la Tour contre phase de ligne). Aucune propriété de ζ. -/
theorem variantA_iff_B (p : TZeroPassage) (hL : 0 < rZeroHeight p.zLaterMember) :
    radialFactor ⟨p.zLaterMember, hL⟩ = 1 ↔ rZeroRadialPosition p.zLaterMember = 1 / 2 :=
  radialFactor_eq_one_iff _

/-- B ⟺ conclusion du théorème, sous `hOn`. -/
theorem variantB_iff_original (p : TZeroPassage) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = 1 / 2 ↔
      rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  rw [hOn]

/-- B ⟺ C sous l'historique ON et la verticalité : classement des membres (consécutivité, ordre lexicographique hauteur /
position radiale) et réflexion `β ↦ 1 − β` (port zeta23, équation fonctionnelle). -/
theorem variantB_iff_C (p : TZeroPassage) (hV : VerticalPassage p) (hL : 0 < rZeroHeight p.zLaterMember)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = 1 / 2 ↔ lowFiberCount (rZeroHeight p.zLaterMember) = 0 := by
  obtain ⟨h1, -, h3⟩ := regime_probes_equivalent p hV hL hHist
  exact h1.trans h3

/-! ## Test témoin et test intermédiaire (fermés, NE SONT PAS des preuves) -/

/-- **Témoin `hMissing`** : le but lui-même en hypothèse ferme la conclusion. Vérifie seulement l'identification du but. -/
theorem control_hMissing_closes (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hMissing : ∀ hL : 0 < rZeroHeight p.zLaterMember, radialFactor ⟨p.zLaterMember, hL⟩ = 1) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  rw [hOn]
  exact (radialFactor_eq_one_iff _).mp (hMissing hL)

/-- **Propriété intermédiaire** : l'énergie harmonique du mode de l'arrivée stationnaire en un point ferme la conclusion
(`harmonicEnergy_flat_iff_radialFactor`). C'est une CARACTÉRISATION du but, non une propriété démontrée de ζ. -/
theorem control_intermediate_energy_closes (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hEnergy : deriv (harmonicEnergy (rZeroRadialPosition p.zLaterMember - 1 / 2)
      (rZeroHeight p.zLaterMember) 0) 0 = 0) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  have h := (harmonicEnergy_flat_iff_radialFactor ⟨p.zLaterMember, hL⟩ 0 0).mp hEnergy
  rw [hOn]
  exact (radialFactor_eq_one_iff _).mp h

#print axioms variantA_iff_B
#print axioms variantB_iff_C
#print axioms control_hMissing_closes
#print axioms control_intermediate_energy_closes
#print axioms harmonicMode_ode
#print axioms harmonicEnergy_eq
#print axioms harmonicEnergy_flat_iff_radialFactor
#print axioms complexMode_bounded_iff
#print axioms shiftedCompleted_one_sub

end RHV6Fresh
