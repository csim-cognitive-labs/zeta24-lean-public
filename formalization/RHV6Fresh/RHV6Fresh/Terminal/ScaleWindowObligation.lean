import Lean.Elab.Command
import RHV6Fresh.Terminal.DemonstrationChain
import RHV6Fresh.Terminal.GapDemandStability
import RHV6Fresh.Terminal.ReadingArithmetic

/-!
# Fenêtre d'échelles au raccord (E480), module ISOLÉ

Directive de l'auteur (2026-11-30). La quantité `G` est celle de la rédaction de M. Rubinstein de la preuve
d'Alpöge et Claude (`zeta-paper_v2.tex`, partie I, §I.1) ; elle n'est pas notre travail. Ce module n'importe
**aucune** partie de cette preuve et n'utilise ni RH ni `ExpectedFrequencyRises` dans ses lemmes
inconditionnels (contrôle exécuté en fin de fichier).

* W1 : toute fenêtre `[Y, Y^{3/2}]` avec `4π ≤ T log Y` contient une phase minimale de la fréquence `T`.
* W2 : pour `θ < β`, le terme d'**une** paire de zéros dépasse `x^θ` quelque part dans toute grande fenêtre.
* W3 : la pente de la somme de `G` saute de `Λ(p)/p` au premier `p`.
* W5 : les deux énoncés manquants, nommés et jamais posés, et ce qu'ils entraîneraient.
-/

open Real Filter Finset RHV3Lean
open ArithmeticFunction (vonMangoldt)

namespace RHV6Fresh

/-! ## W1 : une fenêtre d'échelles contient une période complète -/

/-- **W1.** Dès que `4π ≤ T log Y`, la fenêtre `[Y, Y^{3/2}]` contient un point où `cos(T log x − φ) = −1`. -/
theorem window_contains_phase {T φ Y : ℝ} (hT : 0 < T) (hY : 1 < Y) (hlen : 4 * π ≤ T * Real.log Y) :
    ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), Real.cos (T * Real.log x - φ) = -1 := by
  have hY0 : 0 < Y := lt_trans one_pos hY
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set k : ℤ := ⌈(T * Real.log Y - φ - π) / (2 * π)⌉ with hk
  set u : ℝ := (φ + π + k * (2 * π)) / T with hu
  have huT : u * T = φ + π + k * (2 * π) := by rw [hu]; field_simp
  have hlow : Real.log Y ≤ u := by
    have h := (div_le_iff₀ h2π).mp (Int.le_ceil ((T * Real.log Y - φ - π) / (2 * π)))
    rw [← hk] at h
    exact le_of_mul_le_mul_right (by nlinarith) hT
  have hup : u ≤ Real.log Y * (3 / 2) := by
    have h : (k : ℝ) < (T * Real.log Y - φ - π) / (2 * π) + 1 := by
      rw [hk]; exact Int.ceil_lt_add_one _
    have h' : (k : ℝ) * (2 * π) < T * Real.log Y - φ - π + 2 * π := by
      have := mul_lt_mul_of_pos_right h h2π
      rwa [add_mul, one_mul, div_mul_cancel₀ _ h2π.ne'] at this
    exact le_of_mul_le_mul_right (by nlinarith) hT
  refine ⟨Real.exp u, ⟨?_, ?_⟩, ?_⟩
  · calc Y = Real.exp (Real.log Y) := (Real.exp_log hY0).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hlow
  · rw [Real.rpow_def_of_pos hY0]
    exact Real.exp_le_exp.mpr hup
  · have : T * Real.log (Real.exp u) - φ = π + k * (2 * π) := by
      rw [Real.log_exp, mul_comm, huT]; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-! ## W2 : le terme d'une paire de zéros dans la normalisation de `G` -/

/-- `ρ(ρ − 1)` pour `ρ = β + iT`. -/
noncomputable def pairPole (β T : ℝ) : ℂ := (⟨β, T⟩ : ℂ) * ((⟨β, T⟩ : ℂ) - 1)

/-- Terme d'une paire conjuguée de zéros simples dans `G` : `−2 x^β/|ρ(ρ−1)| · cos(T log x − arg ρ(ρ−1))`. -/
noncomputable def gPairTerm (β T x : ℝ) : ℝ :=
  -2 * (x ^ β / ‖pairPole β T‖) * Real.cos (T * Real.log x - (pairPole β T).arg)

theorem pairPole_ne_zero (β : ℝ) {T : ℝ} (hT : 0 < T) : pairPole β T ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have := congrArg Complex.im h
    simp at this; linarith
  · have := congrArg Complex.im h
    simp at this; linarith

/-- Le terme est bien `−2 Re(x^ρ / (ρ(ρ−1)))`. -/
theorem gPairTerm_eq_re (β : ℝ) {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    gPairTerm β T x = -2 * ((x : ℂ) ^ (⟨β, T⟩ : ℂ) / pairPole β T).re := by
  have hw : ‖pairPole β T‖ ≠ 0 := norm_ne_zero_iff.mpr (pairPole_ne_zero β hT)
  have hnum : (x : ℂ) ^ (⟨β, T⟩ : ℂ) =
      ((x ^ β : ℝ) : ℂ) * Complex.exp (((T * Real.log x : ℝ) : ℂ) * Complex.I) := by
    have hρ : (⟨β, T⟩ : ℂ) = (β : ℂ) + (T : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
      Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add, hρ]
    congr 1
    push_cast
    ring
  have hquot : (x : ℂ) ^ (⟨β, T⟩ : ℂ) / pairPole β T =
      ((x ^ β / ‖pairPole β T‖ : ℝ) : ℂ) *
        Complex.exp (((T * Real.log x - (pairPole β T).arg : ℝ) : ℂ) * Complex.I) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I (pairPole β T)
    rw [hnum]
    conv_lhs => arg 2; rw [← hpolar]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, mul_div_mul_comm]
  rw [hquot, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  unfold gPairTerm
  ring

/-- **W2.** Pour `θ < β`, toute fenêtre `[Y, Y^{3/2}]` assez grande contient un `x` où le terme de la paire dépasse
`x^θ`. Un seul terme : rien n'est dit de la somme des autres zéros. -/
theorem pair_excess_in_window {β T θ : ℝ} (hT : 0 < T) (hθ : θ < β) :
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), x ^ θ < gPairTerm β T x := by
  have hw : 0 < ‖pairPole β T‖ := norm_pos_iff.mpr (pairPole_ne_zero β hT)
  have hδ : 0 < β - θ := sub_pos.mpr hθ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.const_mul_atTop hT).eventually_ge_atTop (4 * π),
    (tendsto_rpow_atTop hδ).eventually_gt_atTop ‖pairPole β T‖] with Y hY hlen hbig
  obtain ⟨x, hx, hcos⟩ := window_contains_phase (φ := (pairPole β T).arg) hT hY hlen
  have hY0 : 0 < Y := lt_trans one_pos hY
  have hx0 : 0 < x := lt_of_lt_of_le hY0 hx.1
  refine ⟨x, hx, ?_⟩
  have hmono : Y ^ (β - θ) ≤ x ^ (β - θ) := Real.rpow_le_rpow hY0.le hx.1 hδ.le
  have hsplit : x ^ β = x ^ θ * x ^ (β - θ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hθpos : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hvalue : gPairTerm β T x = 2 * (x ^ β / ‖pairPole β T‖) := by
    unfold gPairTerm; rw [hcos]; ring
  rw [hvalue, ← mul_div_assoc, lt_div_iff₀ hw, hsplit]
  have hlt : ‖pairPole β T‖ < 2 * x ^ (β - θ) := by
    have : 0 < x ^ (β - θ) := Real.rpow_pos_of_pos hx0 _
    linarith
  nlinarith [mul_lt_mul_of_pos_left hlt hθpos]

/-- W2 pour un vrai zéro à droite de `θ`. -/
theorem trueZero_pair_excess_in_window (z : TrueZero) {θ : ℝ} (hθ : θ < rZeroRadialPosition z.1) :
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
      x ^ θ < gPairTerm (rZeroRadialPosition z.1) (rZeroHeight z.1) x :=
  pair_excess_in_window z.2 hθ

/-! ## W3 : la somme de `G` et son saut de pente au premier -/

/-- `S(x) = Σ_{n ≤ x} Λ(n)(x/n − 1)`. -/
noncomputable def chebyshevSum (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * (x / n - 1)

/-- `G(x) = S(x) − x log x + (1 + γ) x`. -/
noncomputable def chebyshevG (x : ℝ) : ℝ :=
  chebyshevSum x - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

/-- **W3.** Au premier `p`, la pente de `S` saute de `Λ(p)/p`. -/
theorem chebyshevSum_slope_jump {p : ℕ} (hp : p.Prime) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (chebyshevSum (p + h) - chebyshevSum p) / h - (chebyshevSum p - chebyshevSum (p - h)) / h =
      vonMangoldt p / p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hfl_up : ⌊((m + 1 : ℕ) : ℝ) + h⌋₊ = m + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hfl_mid : ⌊((m + 1 : ℕ) : ℝ)⌋₊ = m + 1 := Nat.floor_natCast _
  have hfl_low : ⌊((m + 1 : ℕ) : ℝ) - h⌋₊ = m := by
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [Nat.floor_eq_iff (by rw [hc]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)]
    exact ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
  have hshift : ∀ a b : ℝ,
      (∑ n ∈ Icc 1 m, vonMangoldt n * (a / n - 1)) - ∑ n ∈ Icc 1 m, vonMangoldt n * (b / n - 1) =
        (a - b) * ∑ n ∈ Icc 1 m, vonMangoldt n / n := by
    intro a b
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hp0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold chebyshevSum
  rw [hfl_up, hfl_mid, hfl_low, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  have hup := hshift (((m + 1 : ℕ) : ℝ) + h) ((m + 1 : ℕ) : ℝ)
  have hlow := hshift ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) - h)
  have hlast : vonMangoldt (m + 1) * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) = 0 := by
    rw [div_self hp0]; ring
  have hjump : vonMangoldt (m + 1) * ((((m + 1 : ℕ) : ℝ) + h) / ((m + 1 : ℕ) : ℝ) - 1) =
      h * (vonMangoldt (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
    field_simp
    ring
  rw [hlast, hjump, add_zero]
  rw [add_sub_right_comm, hup, hlow]
  field_simp
  ring

/-! ## W5 : les deux énoncés manquants (nommés, jamais posés) -/

/-- **Premier énoncé manquant : un zéro à droite de `θ` force un dépassement de `G`** dans toute grande fenêtre.
La rédaction citée en donne la contraposée comme lemme sur les intervalles (partie II, §1) ; il n'est compilé ni ici
ni dans la version courte de la preuve externe. -/
def OffForcesWindowExcess : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ z : TrueZero, θ < rZeroRadialPosition z.1 →
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), x ^ θ < chebyshevG x

/-- **Second énoncé manquant : un plafond de `G` sur des fenêtres arbitrairement grandes.** -/
def WindowCeiling : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), chebyshevG x ≤ x ^ (1 / 2 + ε)

/-- Conditionnel : le dépassement et le plafond, sur la même quantité et la même fenêtre, entraînent RH. -/
theorem riemannHypothesis_of_window_pair (hE : OffForcesWindowExcess) (hC : WindowCeiling) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_noLowerSide]
  intro z hz
  have hm : rZeroRadialPosition (mirrorMember z).1 = 1 - rZeroRadialPosition z.1 := mirrorMember_radial z
  have hm1 : rZeroRadialPosition (mirrorMember z).1 < 1 := thm_zeroRadialPosition_lt_one _
  set ε : ℝ := (rZeroRadialPosition (mirrorMember z).1 - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef, hm]; linarith
  have hθ : 1 / 2 + ε < rZeroRadialPosition (mirrorMember z).1 := by rw [hεdef, hm]; linarith
  obtain ⟨Y, hc, x, hx, hxs⟩ := ((hC ε hε).and_eventually
    (hE (1 / 2 + ε) (by linarith) (lt_trans hθ hm1) (mirrorMember z) hθ)).exists
  exact absurd (hc x hx) (not_le.mpr hxs)

/-- Conditionnel : sous les deux mêmes énoncés, H4 (E351) vaut sur tout passage. -/
theorem gap_demand_keeps_regime_of_window (hE : OffForcesWindowExcess) (hC : WindowCeiling)
    (p : TZeroPassage) (hL : 0 < rZeroHeight p.zLaterMember) (r : ℕ) :
    0 ≤ windowDrift ⟨p.zLaterMember, hL⟩ r 1 := by
  have hβ : rZeroRadialPosition p.zLaterMember = 1 / 2 :=
    thm_zeroRadialPosition_half_of_riemannHypothesis (riemannHypothesis_of_window_pair hE hC) _
  refine le_of_eq (Eq.symm ((windowDrift_eq _ r 1).trans ?_))
  show (rZeroRadialPosition p.zLaterMember - 1 / 2) * _ = 0
  rw [hβ, sub_self, zero_mul]

end RHV6Fresh

/-! ## W4 : contrôle d'indépendance, exécuté -/

open Lean Elab Command in
/-- Échoue si la fermeture des constantes d'un nom contient `RiemannHypothesis` ou `ExpectedFrequencyRises`. -/
elab "assert_independent" ids:ident+ : command => liftTermElabM do
  let env ← getEnv
  for id in ids do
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
    for bad in [``RiemannHypothesis, ``RHV6Fresh.ExpectedFrequencyRises] do
      if seen.contains bad then throwError "{root} dépend de {bad}"
    logInfo m!"indépendant de RiemannHypothesis et d'ExpectedFrequencyRises : {root} ({seen.size} constantes)"

assert_independent RHV6Fresh.window_contains_phase RHV6Fresh.gPairTerm_eq_re RHV6Fresh.pair_excess_in_window
  RHV6Fresh.trueZero_pair_excess_in_window RHV6Fresh.chebyshevSum_slope_jump RHV6Fresh.OffForcesWindowExcess
  RHV6Fresh.WindowCeiling

#print axioms RHV6Fresh.window_contains_phase
#print axioms RHV6Fresh.gPairTerm_eq_re
#print axioms RHV6Fresh.pair_excess_in_window
#print axioms RHV6Fresh.trueZero_pair_excess_in_window
#print axioms RHV6Fresh.chebyshevSum_slope_jump
#print axioms RHV6Fresh.riemannHypothesis_of_window_pair
#print axioms RHV6Fresh.gap_demand_keeps_regime_of_window
