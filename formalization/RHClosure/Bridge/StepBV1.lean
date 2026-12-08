import Bridge.StepA
import Bridge.StepB
import Bridge.StepC
import Bridge.StepF
import RHV6Fresh.Terminal.DemandLevelPremise
import RHV6Fresh.Terminal.EngagedClosureVerdict

/-!
# E521 BV1 : la contrainte posée, sous des noms stables

La contrainte est un théorème déjà compilé : `riemannHypothesis` est le théorème de
**Levent Alpöge, avec Claude** (paquet externe `GRH`, Apache 2.0). Ce module ne refait aucun calcul :
chaque énoncé renvoie par `:=` au théorème existant.
-/

open Lean Meta Elab Command
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Contrainte : tout zéro de `ζ` de la bande ouverte est sur la ligne critique (StepA). -/
theorem contrainte_ligne :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 :=
  zeta_zeros_in_strip_on_line

/-- Contrainte : le plafond de la classe de premiers (StepD, leur théorème). -/
theorem contrainte_plafond_classe (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ClassCeiling q (8 * ε + 2⁻¹) :=
  classCeiling q hε

/-- Contrainte : le plafond de la classe aux rencontres `M_n = p_{n+1}` (StepE). -/
theorem contrainte_plafond_classe_aux_rencontres (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ≤
      ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) :=
  classCeiling_at_meetings q hε d hd

/-- Contrainte : le plafond de la somme (reste lissé) (StepF, F1). -/
theorem contrainte_plafond_somme : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε) :=
  own_ceiling

/-- Contrainte : le plafond de la somme aux rencontres (StepF, F2). -/
theorem contrainte_plafond_somme_aux_rencontres : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    ‖RHV6Fresh.smoothedRemainder ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)‖ ≤
      C * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ (1 / 2 + ε) :=
  own_ceiling_at_meetings

/-- Contrainte : aucun porteur OFF (StepB). -/
theorem contrainte_aucun_porteur : ∀ _ : RHV6Fresh.OffCarrier, False :=
  no_off_carrier

/-! ## Hypothèses fermées restantes des corollaires `RHFermeture.*`, déduites de la contrainte seule -/

/-- Sous la contrainte, tout vrai zéro non trivial est sur la ligne critique (`contrainte_ligne`). -/
theorem contrainte_tout_zero_en_ligne (z : RHV3Lean.TNonTrivialZetaZero) :
    RHV3Lean.rZeroRadialPosition z = 1 / 2 :=
  contrainte_ligne z.1 z.2.1 z.2.2.1 z.2.2.2

/-- Hypothèse d'amorce `rZeroRadialPosition (canonicalZero 1) = 1/2`, déduite de la contrainte. -/
theorem contrainte_amorce :
    RHV3Lean.rZeroRadialPosition (RHV6Fresh.canonicalZero 1).1 = 1 / 2 :=
  contrainte_tout_zero_en_ligne _

/-- Hypothèse de loi locale (départ en ligne ⟹ arrivée en ligne), déduite de la contrainte. -/
theorem contrainte_loi_locale : ∀ p : RHV3Lean.TZeroPassage,
    RHV3Lean.rZeroRadialPosition p.zEarlierMember = 1 / 2 →
      RHV3Lean.rZeroRadialPosition p.zLaterMember = 1 / 2 :=
  fun _ _ => contrainte_tout_zero_en_ligne _

/-- Énoncé nommé : demande bornée aux rencontres, déduite de la contrainte. -/
theorem contrainte_demande_bornee : RHV6Fresh.DemandBoundedAtMeetings :=
  RHV6Fresh.demandBoundedAtMeetings_of_riemannHypothesis _root_.riemannHypothesis

/-- Instancie une hypothèse initiale d'un corollaire par un terme et enregistre l'énoncé résultant. -/
elab "bv1_decharge " nom:ident " := " t:term : command => liftTermElabM do
  let v ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let ty ← instantiateMVars (← inferType v)
  addDecl <| .thmDecl { name := `RHClosure.BV1 ++ nom.getId, levelParams := [], type := ty, value := v }
  logInfo m!"BV1.{nom.getId} : {ty}"

/-! ## Corollaires déchargés de l'amorce, de la loi locale ou de la demande bornée -/

bv1_decharge amplitudeStable_history_law := RHFermeture.RHV6Fresh.amplitudeStable_history_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge amplitudeStable_law := RHFermeture.RHV6Fresh.amplitudeStable_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge constantNeed_history_law := RHFermeture.RHV6Fresh.constantNeed_history_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge dominationConserved_all := RHFermeture.RHV6Fresh.dominationConserved_all_iff_riemannHypothesis contrainte_amorce
bv1_decharge imposed_scale_law := RHFermeture.RHV6Fresh.imposed_scale_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge lineDefect_invariant := RHFermeture.RHV6Fresh.lineDefect_invariant_iff_riemannHypothesis contrainte_amorce
bv1_decharge local_on_law := RHFermeture.RHV6Fresh.local_on_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge radial_conservation_law := RHFermeture.RHV6Fresh.radial_conservation_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge transport_law := RHFermeture.RHV6Fresh.transport_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge universal_no_amplification := RHFermeture.RHV6Fresh.universal_no_amplification_iff_riemannHypothesis contrainte_amorce
bv1_decharge window_stability_law := RHFermeture.RHV6Fresh.window_stability_law_iff_riemannHypothesis contrainte_amorce
bv1_decharge conservation_leaves_only_base := RHFermeture.RHV6Fresh.conservation_leaves_only_base contrainte_loi_locale
bv1_decharge supremumAttained := RHFermeture.RHV6Fresh.riemannHypothesis_iff_supremumAttained_of_closure contrainte_demande_bornee
bv1_decharge uniformVariation := RHFermeture.RHV6Fresh.riemannHypothesis_iff_variation_of_meetings contrainte_demande_bornee

end RHClosure

#print axioms RHClosure.contrainte_ligne
#print axioms RHClosure.contrainte_plafond_classe
#print axioms RHClosure.contrainte_plafond_classe_aux_rencontres
#print axioms RHClosure.contrainte_plafond_somme
#print axioms RHClosure.contrainte_plafond_somme_aux_rencontres
#print axioms RHClosure.contrainte_aucun_porteur
#print axioms RHClosure.contrainte_tout_zero_en_ligne
#print axioms RHClosure.contrainte_amorce
#print axioms RHClosure.contrainte_loi_locale
#print axioms RHClosure.contrainte_demande_bornee
#print axioms RHClosure.BV1.amplitudeStable_history_law
#print axioms RHClosure.BV1.amplitudeStable_law
#print axioms RHClosure.BV1.constantNeed_history_law
#print axioms RHClosure.BV1.dominationConserved_all
#print axioms RHClosure.BV1.imposed_scale_law
#print axioms RHClosure.BV1.lineDefect_invariant
#print axioms RHClosure.BV1.local_on_law
#print axioms RHClosure.BV1.radial_conservation_law
#print axioms RHClosure.BV1.transport_law
#print axioms RHClosure.BV1.universal_no_amplification
#print axioms RHClosure.BV1.window_stability_law
#print axioms RHClosure.BV1.conservation_leaves_only_base
#print axioms RHClosure.BV1.supremumAttained
#print axioms RHClosure.BV1.uniformVariation
