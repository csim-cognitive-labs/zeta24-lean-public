import Main
import RHV6Fresh.Terminal.ExactMeetingAudit

/-!
# E482 : la méthode d'Alpöge et Claude sur le porteur OFF (plafond et dépassement séparés)

Le plafond `primeError ≤ x^{8ε−1/2}` et le critère de Landau sont **leurs** théorèmes
(`eventually_primeError_le_rpow`, `entireL_ne_zero_of_primeError_le`, paquet externe `GRH`, Apache 2.0).
Les preuves de D1 et de l'élévation de niveau reprennent le texte de leur `New.grh`. Notre part : le
porteur OFF, son miroir au raccord sortant, et l'assemblage. Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- La classe de premiers `d ≡ N₀/2 − 1 (mod N₀)`, `N₀ = 18480 q`, et la borne d'exposant `β − 1` sur leur somme. -/
def ClassCeiling (q : ℕ) [NeZero q] (β : ℝ) : Prop :=
  ∀ d : Nat.Primes, d = (9240 * q - 1 : ZMod (18480 * q)) →
    (d.1 % 8 = 7 ∧ (18480 * q).Coprime d) ∧ ∀ᶠ x in atTop, primeError d (18480 * q) x ≤ x ^ (β - 1)

/-- **D1, plafond (leur théorème).** Pour tout `0 < ε < 1/100`, la somme est sous `x^{8ε − 1/2}` pour tout
`x` assez grand, pour chaque premier de la classe. -/
theorem classCeiling (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ClassCeiling q (8 * ε + 2⁻¹) := fun d h ↦ by
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, eventually_primeError_le_rpow P hε⟩

/-- **D2, dépassement (contraposée de leur critère).** Un zéro de `entireL χ` à droite de `β > 1/2` interdit
le plafond d'exposant `β − 1` pour la classe : pour au moins un premier `d` de la classe, la somme dépasse
`x^{β−1}` à des `x` arbitrairement grands (ou la classe sort du cadre). -/
theorem not_classCeiling_of_zero (q : ℕ) [NeZero q] {β : ℝ} (hβ : 1 / 2 < β)
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : β < ρ.re) (hz : entireL χ ρ = 0) :
    ¬ ClassCeiling q β := fun h ↦
  entireL_ne_zero_of_primeError_le (β := β) hβ
    (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
      IsUnit (9240 * q - 1 : ZMod (18480 * q))) h ρ hρ χ hz

/-- Un zéro de `ζ` hors du pôle donne un zéro de `entireL` au niveau `18480`. -/
theorem entireL_zero_of_zeta_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    entireL ((1 : DirichletCharacter ℂ 1).changeLevel (dvd_mul_left 1 18480)) ρ = 0 := by
  have zero : (1 : DirichletCharacter ℂ 1).LFunction ρ = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]; exact hζ
  rw [entireL]
  grind [LFunction_changeLevel, changeLevel_eq_one_iff]

/-- **D3, porteur.** Le miroir du zéro d'un porteur OFF est un zéro de `ζ` strictement à droite d'un demi. -/
theorem OffCarrier_mirror_zero (C : RHV6Fresh.OffCarrier) :
    riemannZeta (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero)) = 0 ∧
      1 / 2 < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero)).re ∧
      (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero)).re < 1 := by
  refine ⟨(RHV6Fresh.mirrorMember C.zero).1.2.1, ?_, ?_⟩
  · rw [RHV6Fresh.zeroPoint_re, C.mirror_radial_eq]; linarith [C.radialShift_pos]
  · rw [RHV6Fresh.zeroPoint_re]; exact thm_zeroRadialPosition_lt_one _

/-- **D4, contradiction par plafond et dépassement.** Aucun porteur OFF. -/
theorem no_off_carrier_by_ceiling_and_excess : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro C
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero C
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero) with hρdef
  set ε : ℝ := (ρ.re - 1 / 2) / 51 with hεdef
  have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
    constructor
    · rw [hεdef]; linarith
    · rw [hεdef]; linarith
  have hβ : (1 / 2 : ℝ) < 8 * ε + 2⁻¹ := by rw [hεdef]; norm_num; linarith
  have hρβ : 8 * ε + 2⁻¹ < ρ.re := by rw [hεdef]; norm_num; linarith
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  exact not_classCeiling_of_zero 1 hβ _ ρ hρβ (entireL_zero_of_zeta_zero hζ h1) (classCeiling 1 hε)

end RHClosure

open Lean Elab Command in
/-- Échoue si la fermeture des constantes d'un nom contient l'une des constantes interdites. -/
elab "assert_avoids " id:ident " : " bad:ident+ : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    stack := stack ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then stack := stack ++ v.getUsedConstants
  for b in bad do
    let bn ← realizeGlobalConstNoOverload b
    if seen.contains bn then throwError "{root} dépend de {bn}"
  logInfo m!"{root} ne dépend d'aucune des constantes interdites ({seen.size} constantes parcourues)"

assert_avoids RHClosure.classCeiling : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.not_classCeiling_of_zero : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.no_off_carrier_by_ceiling_and_excess : New.grh riemannHypothesis RiemannHypothesis

#print axioms RHClosure.classCeiling
#print axioms RHClosure.not_classCeiling_of_zero
#print axioms RHClosure.no_off_carrier_by_ceiling_and_excess
