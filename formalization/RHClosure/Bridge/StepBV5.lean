import Bridge.StepO
import Bridge.StepQ
import Bridge.StepAB
import Bridge.StepAC
import Bridge.StepAQ
import Bridge.StepBU1
import Bridge.StepAD
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# E521 BV5 : correspondance locale au premier partagé, famille de la somme du plafond (`primeError`)

La somme `primeError`, les poids `lambdaClass` et le plafond (`classCeiling`) sont de **Levent Alpöge, avec Claude**
(paquet externe `GRH`, Apache 2.0). La contrainte est posée comme théorème : `classCeiling`, `classCeiling_at_meetings`,
`not_classCeiling_of_zero`. Ce module ne refait aucun de leurs calculs. Il étend le plafond à tout exposant `> 1/2`,
formule la correspondance « plafond partout / plafond aux rencontres », rapporte l'obligation locale au raccord à tout
exposant `> 1/2`, et classe les énoncés de `StepBU1`, `StepAQ` et le lemme manquant d'E500.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-! ## D1 : plafond à tout exposant `> 1/2` (catégorie (i)) -/

/-- Choix de `ε` : `8ε + 1/2 ≤ β` avec `0 < ε/6` et `ε < 1/100`. -/
theorem epsilon_of_exponent {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ 8 * ε + 2⁻¹ ≤ β := by
  refine ⟨min ((β - 1 / 2) / 8) (1 / 200), ⟨?_, ?_⟩, ?_⟩
  · have : 0 < min ((β - 1 / 2) / 8) (1 / 200) := lt_min (by linarith) (by norm_num)
    linarith
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · have h := min_le_left ((β - 1 / 2) / 8) (1 / 200)
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    linarith

/-- **D1.** Plafond de la somme à tout exposant `β > 1/2` (la somme est sous `x^(β−1)` pour `x` assez grand), pour
chaque `d` de la classe. Immédiat : `classCeiling` et la croissance de `a ↦ x^a` pour `x ≥ 1`. -/
theorem ceiling_all_exponents (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) {β : ℝ} (hβ : 1 / 2 < β) :
    ∀ᶠ x : ℝ in atTop, primeError d (18480 * q) x ≤ x ^ (β - 1) := by
  obtain ⟨ε, hε, hεβ⟩ := epsilon_of_exponent hβ
  filter_upwards [(classCeiling q hε d hd).2, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-- **D1 (version classe).** `ClassCeiling q β` pour tout `β > 1/2`. -/
theorem classCeiling_all_exponents (q : ℕ) [NeZero q] {β : ℝ} (hβ : 1 / 2 < β) : ClassCeiling q β := by
  intro d hd
  obtain ⟨ε, hε, hεβ⟩ := epsilon_of_exponent hβ
  exact ⟨(classCeiling q hε d hd).1, ceiling_all_exponents q d hd hβ⟩

/-- **D1 aux rencontres.** Plafond à tout exposant `β > 1/2` à toute rencontre `M_n = p_{n+1}` de rang assez grand. -/
theorem ceiling_at_meetings_all_exponents (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) {β : ℝ}
    (hβ : 1 / 2 < β) :
    ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (β - 1) :=
  meetings_tendsto.eventually (ceiling_all_exponents q d hd hβ)

/-- **D1 (conséquence).** Aucun zéro de `entireL χ` à droite de tout `β > 1/2` (critère de Landau d'Alpöge et Claude,
`not_classCeiling_of_zero`, appliqué au plafond de D1). -/
theorem entireL_ne_zero_of_half_lt (q : ℕ) [NeZero q] {β : ℝ} (hβ : 1 / 2 < β)
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : β < ρ.re) : entireL χ ρ ≠ 0 :=
  fun hz ↦ not_classCeiling_of_zero q hβ χ ρ hρ hz (classCeiling_all_exponents q hβ)

/-! ## D2 : plafond partout et plafond aux seules rencontres -/

/-- Plafond partout à l'exposant `θ`. -/
def EverywhereCeiling (q : ℕ) [NeZero q] (d : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, primeError d (18480 * q) x ≤ x ^ (θ - 1)

/-- Plafond aux seules rencontres `M_n = p_{n+1}` à l'exposant `θ`. -/
def MeetingCeiling (q : ℕ) [NeZero q] (d : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (θ - 1)

/-- Hypothèse d'écart de `StepO` : `log (M_{n+1}/M_n) ≤ M_{n+1}^(θ−1)`, soit un écart de premiers `≲ M^θ`
(énoncé de type Cramér). Non démontrée ici : voir le rapport. -/
def MeetingGapLog (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Real.log (meetingScale (n + 1) / meetingScale n) ≤ meetingScale (n + 1) ^ (θ - 1)

/-- **D2, sens « partout ⟹ rencontres ».** Immédiat (`meetings_tendsto`), sans perte d'exposant. -/
theorem meetingCeiling_of_everywhereCeiling {q : ℕ} [NeZero q] {d : Nat.Primes} {θ : ℝ}
    (h : EverywhereCeiling q d θ) : MeetingCeiling q d θ :=
  meetings_tendsto.eventually h

/-- **D2, sens « rencontres ⟹ partout ».** Substantiel : c'est `ceiling_everywhere_of_meetings_and_gaps` (StepO),
avec perte d'exposant `θ < θ'` arbitrairement petite ET l'hypothèse d'écart `MeetingGapLog θ`, qui n'est pas
obtenue d'un théorème (Bertrand donne `log ≤ log 2`, le théorème des nombres premiers `o(1)` : ni l'un ni l'autre
n'atteint `M^(θ−1) → 0`). -/
theorem everywhereCeiling_of_meetingCeiling_and_gap {q : ℕ} [NeZero q] {d : Nat.Primes} {θ θ' : ℝ}
    (hθ1 : θ ≤ 1) (hθθ' : θ < θ') (hc : MeetingCeiling q d θ) (hg : MeetingGapLog θ) :
    EverywhereCeiling q d θ' :=
  ceiling_everywhere_of_meetings_and_gaps q hθ1 hθθ' d hc hg

/-- **D2, équivalence à exposant `> 1/2`.** Les deux côtés sont des théorèmes (D1) : l'équivalence est vraie
et sans contenu propre, à cause de la contrainte (vide de contenu, les deux côtés sont vrais). -/
theorem everywhereCeiling_iff_meetingCeiling (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) {θ : ℝ}
    (hθ : 1 / 2 < θ) : EverywhereCeiling q d θ ↔ MeetingCeiling q d θ :=
  ⟨meetingCeiling_of_everywhereCeiling, fun _ ↦ ceiling_all_exponents q d hd hθ⟩

/-- **D2, plafond aux rencontres sans condition.** À tout exposant `> 1/2`, pour tout `d` de la classe. -/
theorem meetingCeiling_all_exponents (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) {θ : ℝ}
    (hθ : 1 / 2 < θ) : MeetingCeiling q d θ :=
  ceiling_at_meetings_all_exponents q d hd hθ

/-- **D2, aucun zéro à droite, depuis les seuls plafonds aux rencontres.** Les plafonds aux rencontres viennent de D1
(sans condition) ; l'hypothèse d'écart reste explicite (`MeetingGapLog β`). C'est `no_zero_of_meeting_ceilings_and_gaps`
dont l'hypothèse `hc` est déchargée par la contrainte. -/
theorem no_zero_of_gap_and_meetings (q : ℕ) [NeZero q] {β β' : ℝ} (hβ1 : β ≤ 1) (hββ' : β < β')
    (hβ : 1 / 2 < β) (hg : MeetingGapLog β)
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : β' < ρ.re) : entireL χ ρ ≠ 0 :=
  no_zero_of_meeting_ceilings_and_gaps q hβ1 hββ' (hβ.trans hββ')
    (fun d hd ↦ ceiling_at_meetings_all_exponents q d hd hβ) hg χ ρ hρ


/-! ## D3 : l'obligation locale au raccord à tout exposant `> 1/2` (catégorie (i)) -/

/-- **D3a (StepQ, exposant `β`).** Aux trois rencontres consécutives `M_n < M_{n+1} < M_{n+2}`, pour `n` assez grand
et tout `β > 1/2` : la somme en `M_{n+1}` plus la trace de la cassure est sous la corde des plafonds `x^(β−1)` aux deux
extrémités, plus l'écart de corde de `t log t`. Les plafonds viennent de D1 ; `raccord_obligation` fait le reste. -/
theorem raccord_obligation_at_meetings_all_exponents (q : ℕ) [NeZero q] {β : ℝ} (hβ : 1 / 2 < β)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      meetingScale (n + 1) * primeError d (18480 * q) (meetingScale (n + 1)) +
          lambdaClass d (18480 * q) (fnPrimeAtRank (n + 2)) / meetingScale (n + 1) *
            ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
              (meetingScale (n + 2) - meetingScale n)) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * meetingScale n ^ (β - 1)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * meetingScale (n + 2) ^ (β - 1))) /
          (meetingScale (n + 2) - meetingScale n) +
        (meetingScale (n + 2) - meetingScale n) ^ 2 /
          (8 * (Nat.totient (18480 * q) : ℝ) * meetingScale n) := by
  have h1 := ceiling_at_meetings_all_exponents q d hd hβ
  have h2 := (tendsto_add_atTop_nat 2).eventually h1
  filter_upwards [h1, h2] with n hn1 hn2
  have ha0 : 0 < meetingScale n := lt_of_lt_of_le one_pos (one_le_meetingScale n)
  exact raccord_obligation (d : ℕ) (18480 * q) (fnPrimeAtRank (n + 2))
    (Nat.one_le_iff_ne_zero.2 (Nat.prime_nth_prime _).ne_zero) ha0
    (meetingScale_lt_succ n) (meetingScale_lt_succ (n + 1)) hn1 hn2

/-- **D3b (StepAB, exposant `β`).** Encadrement à deux côtés de l'écart de corde aux trois rencontres consécutives,
`n` assez grand, tout `β > 1/2` : minoration par la trace du coin (poids du premier `M_{n+1}`) moins l'intégrale tente
sur `φ(M)`, majoration par la corde des plafonds `x^(β−1)` plus `M_{n+1}(log M_{n+1}/φ(M) + Re logDerivMean)`. -/
theorem chord_gap_bracket_at_meetings_all_exponents (q : ℕ) [NeZero q] {β : ℝ} (hβ : 1 / 2 < β)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      (lambdaClass d (18480 * q) (fnPrimeAtRank (n + 2)) / meetingScale (n + 1) *
            ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
              (meetingScale (n + 2) - meetingScale n)) -
          (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (∫ t in meetingScale n..meetingScale (n + 1), (t - meetingScale n) / t) +
            (meetingScale (n + 1) - meetingScale n) *
              (∫ t in meetingScale (n + 1)..meetingScale (n + 2), (meetingScale (n + 2) - t) / t)) /
            (meetingScale (n + 2) - meetingScale n)) /
          (Nat.totient (18480 * q) : ℝ) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) *
              (meetingScale n * primeError d (18480 * q) (meetingScale n)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * primeError d (18480 * q) (meetingScale (n + 2)))) /
            (meetingScale (n + 2) - meetingScale n) -
          meetingScale (n + 1) * primeError d (18480 * q) (meetingScale (n + 1))) ∧
      (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (meetingScale n * primeError d (18480 * q) (meetingScale n)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * primeError d (18480 * q) (meetingScale (n + 2)))) /
            (meetingScale (n + 2) - meetingScale n) -
          meetingScale (n + 1) * primeError d (18480 * q) (meetingScale (n + 1)) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * meetingScale n ^ (β - 1)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * meetingScale (n + 2) ^ (β - 1))) /
            (meetingScale (n + 2) - meetingScale n) +
          meetingScale (n + 1) *
            (Real.log (meetingScale (n + 1)) / (Nat.totient (18480 * q) : ℝ) +
              (logDerivMean d (18480 * q) 1).re)) := by
  have h1 := ceiling_at_meetings_all_exponents q d hd hβ
  have h2 := (tendsto_add_atTop_nat 2).eventually h1
  filter_upwards [h1, h2] with n hn1 hn2
  have ha0 : 0 < meetingScale n := lt_of_lt_of_le one_pos (one_le_meetingScale n)
  exact chord_gap_bracket_of (classParameters q d hd) (fnPrimeAtRank (n + 2)) rfl ha0
    (meetingScale_lt_succ n) (meetingScale_lt_succ (n + 1)) hn1 hn2


/-! ## D4 : statut sous la contrainte -/

/-- `CeilingAtExponent K` est vrai pour tout porteur `K` : il n'y a pas de porteur. **Vide de contenu (porteur).** -/
theorem ceilingAtExponent_of_noCarrier (K : RHV6Fresh.OffCarrier) : CeilingAtExponent K :=
  (no_off_carrier_by_ceiling_and_excess K).elim

/-- **D4, version sans porteur de `CeilingAtExponent` (catégorie (i)).** Pour tout `β > 1/2`, toute borne `T` et tout `d`
de la classe de niveau `1`, le plafond d'exposant `β` vaut ; l'hypothèse « aucune tordue de `d` ne s'annule sur
`β ≤ Re s`, `|Im s| ≤ T` » n'est pas utilisée (D1 est inconditionnel). -/
theorem ceilingAtExponent_without_carrier {β : ℝ} (hβ : 1 / 2 < β) (T : ℝ) (d : Nat.Primes)
    (hd : d = (9240 * 1 - 1 : ZMod (18480 * 1))) :
    (∀ (ξ : DirichletCharacter ℂ (18480 * 1)) (s : ℂ), β ≤ s.re → |s.im| ≤ T →
        entireL (quadTwist ξ d) s ≠ 0) →
      ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1) :=
  fun _ ↦ ceiling_all_exponents 1 d hd hβ

namespace BV5

/-- Écart de corde de `x · primeError` (relevé E520, §5). -/
noncomputable def chordGapR (d : Nat.Primes) (M : ℕ) [NeZero M] (a p b : ℝ) : ℝ :=
  ((b - p) * (a * primeError d M a) + (p - a) * (b * primeError d M b)) / (b - a) - p * primeError d M p

/-- Part de la paire `(ρ, 1 − ρ̄)` de multiplicité `m` dans l'écart de corde (relevé E520, §5). -/
noncomputable def pairChordTerm (ρ : ℂ) (m : ℝ) (M : ℕ) (a p b : ℝ) : ℝ :=
  (((m / (Nat.totient M : ℝ) : ℝ) : ℂ) / (ρ * (1 - ρ)) * chordShare ρ a p b +
    ((m / (Nat.totient M : ℝ) : ℝ) : ℂ) / ((1 - (starRingEnd ℂ) ρ) * (1 - (1 - (starRingEnd ℂ) ρ))) *
      chordShare (1 - (starRingEnd ℂ) ρ) a p b).re

/-- `JunctionPairDominates` (relevé E520, §5), texte inchangé. -/
def JunctionPairDominates (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧ ∃ m : ℝ, 1 ≤ m ∧ ∃ θ : ℝ, θ < 1 ∧
    |chordGapR d (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)
      - pairChordTerm (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)) m (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)| ≤
    θ * |pairChordTerm (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)) m (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)|

/-- **Vide de contenu (porteur).** `JunctionPairDominates K` est vrai pour tout porteur `K`, faute de porteur.
Ce n'est pas la domination de la paire sur un zéro réel : celle-ci n'est pas obtenue. -/
theorem junctionPairDominates_of_noCarrier (K : RHV6Fresh.OffCarrier) : JunctionPairDominates K :=
  (no_off_carrier_by_ceiling_and_excess K).elim

end BV5

/-- **AQ5 sans porteur : la dichotomie des deux branches (catégorie (i)).** Pour tout `d`, `M`, tout rang `n` et tout
`x` : soit aucun poids sur `]M_{n+1}, x]` (branche a), soit un dernier point de poids `p`, puissance de premier
`≡ 1 (mod M)`, avec `M_{n+1} < p ≤ x` et aucun poids sur `]p, x]` (branche b). Vraie sans hypothèse. -/
theorem weight_branches_at_meeting (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n : ℕ) (x : ℝ) :
    (∀ ν : ℕ, ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) ∨
      (∃ p : ℕ, fnPrimeAtRank (n + 1) < p ∧ (p : ℝ) ≤ x ∧ IsPrimePow p ∧ (p : ZMod M) = 1 ∧
        lambdaClass d M p ≠ 0 ∧ ∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) := by
  by_cases h : ∃ ν : ℕ, ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) < ν ∧ (ν : ℝ) ≤ x ∧ lambdaClass d M ν ≠ 0
  · right
    obtain ⟨ν, h1, h2, h3⟩ := h
    have hν1 : 1 ≤ ν := by
      have : (0 : ℝ) < ν := lt_of_le_of_lt (Nat.cast_nonneg _) h1
      exact_mod_cast this
    obtain ⟨p, hp1, hpx, hpne, hpv⟩ := exists_last_weight_point d M ⟨ν, hν1, h2, h3⟩
    have hνp : ν ≤ p := by
      by_contra hc
      exact h3 (hpv ν (by exact_mod_cast not_le.1 hc) h2)
    have hmp : fnPrimeAtRank (n + 1) < p := by
      have : ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) < p := lt_of_lt_of_le h1 (by exact_mod_cast hνp)
      exact_mod_cast this
    obtain ⟨hpp, hpm⟩ := weight_point_shape d M hpne
    exact ⟨p, hmp, hpx, hpp, hpm, hpne, hpv⟩
  · left
    intro ν h1 h2
    by_contra hc
    exact h ⟨ν, h1, h2, hc⟩

/-- **Lemme manquant d'E500, énoncé exact vrai (catégorie (i)).** À toute rencontre `M_{n+1} = p_{n+1}` :
`lambdaClass d M M_{n+1} ≠ 0 ↔ M_{n+1} ≡ 1 (mod M) ∧ χ_d(M_{n+1}) ≠ 1`. -/
theorem lambdaClass_meeting_ne_zero_iff (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n : ℕ) :
    lambdaClass d M (fnPrimeAtRank (n + 1)) ≠ 0 ↔
      ((fnPrimeAtRank (n + 1) : ℕ) : ZMod M) = 1 ∧ chiK d (fnPrimeAtRank (n + 1)) ≠ 1 :=
  lambdaClass_prime_ne_zero_iff d M (Nat.prime_nth_prime _)

/-- Le poids est nul à toute rencontre non congrue à `1` modulo `M`. -/
theorem lambdaClass_meeting_eq_zero_of_not_class (d : ℕ) [Fact d.Prime] (M : ℕ) (n : ℕ)
    (h : ((fnPrimeAtRank (n + 1) : ℕ) : ZMod M) ≠ 1) : lambdaClass d M (fnPrimeAtRank (n + 1)) = 0 :=
  lambdaClass_eq_zero_of_not_class d M _ h

/-- **Le lemme manquant est faux pour un rang général.** Au rang `n = 0` (`p_1 = 3`), le poids est nul pour tout `q`,
tout `d` : `lambdaClass d (18480 q) 3 = 0`. -/
theorem lambdaClass_meeting_zero_rank_zero (q : ℕ) [NeZero q] (d : ℕ) [Fact d.Prime] :
    lambdaClass d (18480 * q) (fnPrimeAtRank (0 + 1)) = 0 := by
  have h3 : fnPrimeAtRank (0 + 1) = 3 := by
    unfold fnPrimeAtRank
    exact Nat.nth_count (p := Nat.Prime) (n := 3) Nat.prime_three
  apply lambdaClass_meeting_eq_zero_of_not_class
  rw [h3]
  intro h
  have h' : ((3 : ℕ) : ZMod (18480 * q)) = ((1 : ℕ) : ZMod (18480 * q)) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff] at h'
  have h2 : (18480 * q) ∣ 2 := by
    have := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 3)).1 h'.symm
    simpa using this
  have := Nat.le_of_dvd (by norm_num) h2
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  omega


/-- **Le lemme manquant, vrai pour une infinité de rangs (catégorie (i)).** Pour `d` premier avec `d % 8 = 7` et `M`
premier avec `d`, il existe une infinité de rangs `n` avec `lambdaClass d M (p_{n+1}) ≠ 0` : théorème de Dirichlet
(Mathlib) pour la classe `≡ 1 (mod M)`, non-résidu modulo `d`, par restes chinois. -/
theorem lambdaClass_meeting_ne_zero_frequently (d : ℕ) [hd : Fact d.Prime] (M : ℕ) [NeZero M] (h8 : d % 8 = 7)
    (hc : M.Coprime d) :
    ∃ᶠ n : ℕ in atTop, lambdaClass d M (fnPrimeAtRank (n + 1)) ≠ 0 := by
  have hd2 : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod d) hd2
  have : NeZero d := ⟨hd.out.ne_zero⟩
  let e := ZMod.chineseRemainder hc
  let a : ZMod (M * d) := e.symm (1, r)
  have hrunit : IsUnit r := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ hr ?_
    rw [h0]; exact ⟨0, by simp⟩
  have ha : IsUnit a := by
    have : IsUnit ((1 : ZMod M), r) := by
      rw [Prod.isUnit_iff]; exact ⟨isUnit_one, hrunit⟩
    exact (MulEquiv.isUnit_map e.symm.toMulEquiv).2 this
  have hchi : chiK d r = -1 := by
    unfold chiK
    convert (quadraticChar_neg_one_iff_not_isSquare (F := ZMod d)).2 hr
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hpgt, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha (Nat.nth Nat.Prime (N + 1))
  have hk : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hpp
  have hkN : N + 1 < Nat.count Nat.Prime p := by
    by_contra hcon
    have hle : Nat.count Nat.Prime p ≤ N + 1 := not_lt.1 hcon
    have : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime (N + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
    rw [hk] at this
    omega
  refine ⟨Nat.count Nat.Prime p - 1, by omega, ?_⟩
  have hidx : Nat.count Nat.Prime p - 1 + 1 = Nat.count Nat.Prime p := by omega
  have hp' : fnPrimeAtRank (Nat.count Nat.Prime p - 1 + 1) = p := by
    rw [hidx]; exact hk
  rw [hp', lambdaClass_prime_ne_zero_iff d M hpp]
  have h1 := congrArg e hpa
  have h2 : e (p : ZMod (M * d)) = ((p : ZMod M), (p : ZMod d)) := by
    rw [map_natCast]; rfl
  have h3 : e a = (1, r) := e.apply_symm_apply _
  rw [h2, h3] at h1
  have hM : (p : ZMod M) = 1 := (Prod.mk.inj h1).1
  have hdr : (p : ZMod d) = r := (Prod.mk.inj h1).2
  refine ⟨hM, ?_⟩
  rw [hdr, hchi]
  norm_num


/-- **Le lemme manquant pour `d` de la classe (catégorie (i)).** Pour tout `q`, tout `d` de la classe : le poids à la
rencontre est non nul pour une infinité de rangs, et nul pour d'autres (rang 0). Aucune version « tout rang ». -/
theorem lambdaClass_meeting_ne_zero_frequently_class (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) :
    ∃ᶠ n : ℕ in atTop, lambdaClass d (18480 * q) (fnPrimeAtRank (n + 1)) ≠ 0 := by
  obtain ⟨ε, hε, -⟩ := epsilon_of_exponent (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
  obtain ⟨h8, hc⟩ := (classCeiling q hε d hd).1
  have : Fact (d : ℕ).Prime := ⟨d.2⟩
  exact lambdaClass_meeting_ne_zero_frequently (d : ℕ) (18480 * q) h8 hc

end RHClosure

assert_avoids RHClosure.ceiling_all_exponents : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.raccord_obligation_at_meetings_all_exponents : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.ceiling_all_exponents
#print axioms RHClosure.classCeiling_all_exponents
#print axioms RHClosure.ceiling_at_meetings_all_exponents
#print axioms RHClosure.entireL_ne_zero_of_half_lt
#print axioms RHClosure.meetingCeiling_of_everywhereCeiling
#print axioms RHClosure.everywhereCeiling_of_meetingCeiling_and_gap
#print axioms RHClosure.everywhereCeiling_iff_meetingCeiling
#print axioms RHClosure.meetingCeiling_all_exponents
#print axioms RHClosure.no_zero_of_gap_and_meetings
#print axioms RHClosure.raccord_obligation_at_meetings_all_exponents
#print axioms RHClosure.chord_gap_bracket_at_meetings_all_exponents
#print axioms RHClosure.ceilingAtExponent_of_noCarrier
#print axioms RHClosure.ceilingAtExponent_without_carrier
#print axioms RHClosure.BV5.junctionPairDominates_of_noCarrier
#print axioms RHClosure.weight_branches_at_meeting
#print axioms RHClosure.lambdaClass_meeting_ne_zero_iff
#print axioms RHClosure.lambdaClass_meeting_zero_rank_zero
#print axioms RHClosure.lambdaClass_meeting_ne_zero_frequently
#print axioms RHClosure.lambdaClass_meeting_ne_zero_frequently_class
