/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26AKPrimeForcedRatioRecurrence

/-!
# Tour 10AM — fidélité première du caractère d'échelle, et direction dégénérée de la paire
réfléchie

Ce module attaque l'ATTAQUE C de la mission (F13-H3 / F13-H6 : caractère d'échelle sur le
porteur premier réel, avant tout quotient). Il ne crée aucune énergie, aucune norme, aucune
grammaire, aucun alphabet. Les objets sont ceux déjà compilés : `voiceScaleCharacter`,
`reflectConjZero`, la suite `p` des premiers.

## §1 — Fidélité première (SUBSTANTIF)

`voiceScaleCharacter_injective` (checkpoint 33) exige la coïncidence des caractères à TOUTE
échelle réelle, et sa preuve consomme l'irrationalité de `π` — aucun contenu arithmétique
premier.

On prouve ici strictement mieux, et sur le porteur premier :

```text
p ≠ q premiers,
caractères égaux à l'échelle log p ET à l'échelle log q
→ ρ₁ = ρ₂
```

DEUX échelles premières suffisent. Le contenu load-bearing est la factorisation unique :
`q^N = p^M` avec `M ≥ 1` force `p ∣ q`, donc `p = q`.

## §2 — La primalité est LOAD-BEARING au §1 (contre-modèle compilé)

Le §1 est FAUX pour deux échelles positives distinctes quelconques. Contre-modèle explicite
et compilé : `x = 2`, `y = 4`, `ρ₁ = 1/2 + 2πi/log 2`, `ρ₂ = 1/2`. Les deux caractères
coïncident aux DEUX échelles alors que `ρ₁ ≠ ρ₂`, parce que `2` et `4` sont
multiplicativement dépendants.

C'est, dans la portée exacte de cette classe de lemmes, un test de suppression au sens de
CLAUDE.md §17 exécuté sous forme compilée : retirer la primalité rend l'énoncé faux.

## §3 — Pourquoi cette force première n'est PAS exercée par la paire réfléchie

`reflectedPairRatio_exponent_eq_ofReal` (10AK) donne
`(1 - conj ρ) - ρ = 1 - 2·Re ρ`, un RÉEL. La paire réfléchie vit donc exactement dans la
direction réelle, celle où l'indépendance multiplicative des premiers n'a rien à séparer :
UNE seule échelle positive `≠ 1`, première ou non, suffit déjà (§3.b).

Portée exacte de ce constat, à ne pas dépasser :

```text
PRIME_HYPOTHESIS_NOT_NEEDED_ON_THE_REFLECTED_PAIR = PROVED
NO_PRIME_LAW_CAN_CONSTRAIN_THE_REFLECTED_PAIR     = NOT_PROVED
```

« L'hypothèse première n'est pas nécessaire ici » n'est PAS « aucune loi première ne peut
contraindre cet objet ». Voir CLAUDE.md §13 et §17.

## §4 — Arête terminale resserrée

Le §3 permet de resserrer le verrou terminal de 10AK : au lieu de DEUX échelles, UNE seule
échelle première suffit (`SinglePrimeScaleCharacterCoincidence`). Cette proposition est
prouvée ÉQUIVALENTE à `RiemannHypothesis` (§4) : c'est une reformulation exacte, plus courte,
et non une réduction. Aucun `False` n'est dérivé de la spine dans ce module : F13 reste
OUVERT.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — Fidélité première du caractère d'échelle -/

/-- **§1.a — Cœur arithmétique.** Une relation entière entre logarithmes de deux premiers
DISTINCTS est impossible dès que le coefficient de droite est non nul. C'est exactement la
factorisation unique : `q ^ N = p ^ M` avec `M ≥ 1` force `p ∣ q`. -/
theorem nat_prime_log_relation_absurd {a b : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a ≠ b)
    {N M : ℕ} (hM : 0 < M)
    (h : (N : ℝ) * Real.log b = (M : ℝ) * Real.log a) : False := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha.one_lt)
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb.one_lt)
  -- Passage aux puissances entières réelles.
  have hlog : Real.log ((b : ℝ) ^ N) = Real.log ((a : ℝ) ^ M) := by
    rw [Real.log_pow, Real.log_pow]
    exact h
  have hbpos : (0 : ℝ) < (b : ℝ) ^ N := pow_pos (by exact_mod_cast hb.pos) N
  have hapos : (0 : ℝ) < (a : ℝ) ^ M := pow_pos (by exact_mod_cast ha.pos) M
  have hpowR : (b : ℝ) ^ N = (a : ℝ) ^ M := by
    rw [← Real.exp_log hbpos, ← Real.exp_log hapos, hlog]
  -- Descente en ℕ, puis factorisation unique.
  have hpowN : b ^ N = a ^ M := by
    have : ((b ^ N : ℕ) : ℝ) = ((a ^ M : ℕ) : ℝ) := by push_cast; exact hpowR
    exact_mod_cast this
  have hdvd : a ∣ b ^ N := by
    rw [hpowN]
    exact dvd_pow_self a hM.ne'
  exact hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow hdvd))

/-- **§1.b — Version entière.** Une relation `n · log b = m · log a` entre deux premiers
distincts force `n = 0` et `m = 0`. -/
theorem int_prime_log_relation_forces_zero {a b : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a ≠ b)
    {n m : ℤ} (h : (n : ℝ) * Real.log b = (m : ℝ) * Real.log a) :
    n = 0 ∧ m = 0 := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha.one_lt)
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb.one_lt)
  -- Forme naturelle du cœur arithmétique, sur des entiers de signes contrôlés.
  have key : ∀ n' m' : ℤ, 0 ≤ n' → 0 < m' →
      (n' : ℝ) * Real.log b = (m' : ℝ) * Real.log a → False := by
    intro n' m' hn' hm' hrel
    lift n' to ℕ using hn' with N
    lift m' to ℕ using hm'.le with M
    have hM : 0 < M := by exact_mod_cast hm'
    exact nat_prime_log_relation_absurd ha hb hab hM (by exact_mod_cast hrel)
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · exfalso
      -- Signes opposés : on travaille avec `-n`, `-m`.
      have hn : 0 ≤ -n := by
        by_contra hcon
        push_neg at hcon
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
        have hmneg : ((m : ℝ)) < 0 := by exact_mod_cast hm
        have h1 : 0 < (n : ℝ) * Real.log b := mul_pos hnpos hlb
        have h2 : (m : ℝ) * Real.log a < 0 := mul_neg_of_neg_of_pos hmneg hla
        linarith [h]
      exact key (-n) (-m) hn (by omega) (by push_cast; linarith [h])
    · exact hm
    · exfalso
      have hn : 0 ≤ n := by
        by_contra hcon
        push_neg at hcon
        have hnneg : (n : ℝ) < 0 := by exact_mod_cast hcon
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have h1 : (n : ℝ) * Real.log b < 0 := mul_neg_of_neg_of_pos hnneg hlb
        have h2 : 0 < (m : ℝ) * Real.log a := mul_pos hmpos hla
        linarith [h]
      exact key n m hn hm h
  refine ⟨?_, hm0⟩
  rw [hm0] at h
  simp only [Int.cast_zero, zero_mul] at h
  rcases mul_eq_zero.mp h with hn | hlb0
  · exact_mod_cast hn
  · exact absurd hlb0 hlb.ne'

/-- **§1.c — FIDÉLITÉ PREMIÈRE DU CARACTÈRE D'ÉCHELLE (théorème stratégique).**

Si deux nombres complexes agissent avec le MÊME caractère d'échelle aux DEUX échelles
`log p` et `log q` de deux nombres premiers DISTINCTS, ils sont égaux.

C'est un renforcement strict de `voiceScaleCharacter_injective`, qui exige la coïncidence à
TOUTE échelle réelle. Ici deux échelles premières suffisent, et le contenu load-bearing est
la factorisation unique (§1.a), non l'irrationalité de `π`. -/
theorem voiceScaleCharacter_two_prime_scales_injective {ρ₁ ρ₂ : ℂ} {a b : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a ≠ b)
    (h₁ : voiceScaleCharacter ρ₁ (Real.log a) = voiceScaleCharacter ρ₂ (Real.log a))
    (h₂ : voiceScaleCharacter ρ₁ (Real.log b) = voiceScaleCharacter ρ₂ (Real.log b)) :
    ρ₁ = ρ₂ := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha.one_lt)
  unfold voiceScaleCharacter at h₁ h₂
  rw [Complex.exp_eq_exp_iff_exists_int] at h₁ h₂
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  set w : ℂ := ρ₁ - ρ₂ with hw
  have hwa : w * ((Real.log a : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hw]; linear_combination hn
  have hwb : w * ((Real.log b : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hw]; linear_combination hm
  -- Élimination de `w` : `n · log b = m · log a` dans ℂ, puis dans ℝ.
  have hcross : (n : ℂ) * (2 * Real.pi * Complex.I) * ((Real.log b : ℝ) : ℂ)
      = (m : ℂ) * (2 * Real.pi * Complex.I) * ((Real.log a : ℝ) : ℂ) := by
    rw [← hwa, ← hwb]; ring
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hlogC : (n : ℂ) * ((Real.log b : ℝ) : ℂ) = (m : ℂ) * ((Real.log a : ℝ) : ℂ) := by
    refine mul_right_cancel₀ h2pi ?_
    linear_combination hcross
  have hlogR : (n : ℝ) * Real.log b = (m : ℝ) * Real.log a := by
    have hc : (((n : ℝ) * Real.log b : ℝ) : ℂ) = (((m : ℝ) * Real.log a : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_intCast]
      exact hlogC
    exact Complex.ofReal_inj.mp hc
  obtain ⟨hn0, _⟩ := int_prime_log_relation_forces_zero ha hb hab hlogR
  -- `n = 0` donne `w · log a = 0`, et `log a ≠ 0`.
  rw [hn0] at hwa
  simp only [Int.cast_zero, zero_mul] at hwa
  rcases mul_eq_zero.mp hwa with hwz | hlz
  · exact sub_eq_zero.mp (by rw [← hw]; exact hwz)
  · exact absurd (Complex.ofReal_eq_zero.mp hlz) hla.ne'

/-! ## §2 — La primalité est load-bearing au §1 : contre-modèle compilé -/

/-- **§2.a — CONTRE-MODÈLE.** Le §1.c est FAUX si l'on remplace « deux échelles premières »
par « deux échelles positives distinctes ». Témoin explicite : les échelles `2` et `4`, qui
sont multiplicativement dépendantes, et le couple `ρ₁ = 1/2 + 2πi/log 2`, `ρ₂ = 1/2`.

Portée : ce contre-modèle réfute la variante générique de cette CLASSE de lemmes, sur ℂ tout
entier. Il ne dit rien sur les zéros de zêta (les témoins ne sont pas des zéros) et ne réfute
aucune autre route. -/
theorem generic_two_scales_do_not_separate_scale_characters :
    ∃ ρ₁ ρ₂ : ℂ, ρ₁ ≠ ρ₂ ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      voiceScaleCharacter ρ₁ (Real.log x) = voiceScaleCharacter ρ₂ (Real.log x) ∧
      voiceScaleCharacter ρ₁ (Real.log y) = voiceScaleCharacter ρ₂ (Real.log y) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2C : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl2.ne'
  set w : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / ((Real.log 2 : ℝ) : ℂ) with hwdef
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hwne : w ≠ 0 := div_ne_zero h2pi hl2C
  have hwmul : w * ((Real.log 2 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
    rw [hwdef]; field_simp
  refine ⟨((1 / 2 : ℝ) : ℂ) + w, ((1 / 2 : ℝ) : ℂ), ?_, 2, 4, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · intro hcon
    exact hwne (by linear_combination hcon)
  · -- échelle `x = 2`
    unfold voiceScaleCharacter
    have hL : ((Real.log ((2 : ℝ)) : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) := rfl
    rw [show (((1 / 2 : ℝ) : ℂ) + w) - ((1 / 2 : ℝ) : ℂ) = w by ring,
      show ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = 0 by ring, hL, hwmul, zero_mul,
      Complex.exp_zero, Complex.exp_two_pi_mul_I]
  · -- échelle `y = 4 = 2²`
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    unfold voiceScaleCharacter
    rw [show (((1 / 2 : ℝ) : ℂ) + w) - ((1 / 2 : ℝ) : ℂ) = w by ring,
      show ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = 0 by ring, hlog4, zero_mul,
      Complex.exp_zero]
    have hcast : (((2 * Real.log 2 : ℝ)) : ℂ) = 2 * ((Real.log 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, show w * (2 * ((Real.log 2 : ℝ) : ℂ))
        = (w * ((Real.log 2 : ℝ) : ℂ)) + (w * ((Real.log 2 : ℝ) : ℂ)) by ring, hwmul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- **§2.b — Énoncé du test de suppression, sous forme d'implication compilée.** La
conjonction « §1.c vrai » ∧ « §2.a vrai » est exactement l'assertion que l'hypothèse de
primalité de §1.c ne peut pas être affaiblie en « deux échelles positives distinctes ». -/
theorem prime_hypothesis_is_load_bearing_in_two_scale_faithfulness :
    (∀ (ρ₁ ρ₂ : ℂ) (a b : ℕ), Nat.Prime a → Nat.Prime b → a ≠ b →
        voiceScaleCharacter ρ₁ (Real.log a) = voiceScaleCharacter ρ₂ (Real.log a) →
        voiceScaleCharacter ρ₁ (Real.log b) = voiceScaleCharacter ρ₂ (Real.log b) →
        ρ₁ = ρ₂)
      ∧ ¬ (∀ (ρ₁ ρ₂ : ℂ) (x y : ℝ), 0 < x → 0 < y → x ≠ y →
        voiceScaleCharacter ρ₁ (Real.log x) = voiceScaleCharacter ρ₂ (Real.log x) →
        voiceScaleCharacter ρ₁ (Real.log y) = voiceScaleCharacter ρ₂ (Real.log y) →
        ρ₁ = ρ₂) := by
  refine ⟨fun ρ₁ ρ₂ a b ha hb hab h₁ h₂ =>
    voiceScaleCharacter_two_prime_scales_injective ha hb hab h₁ h₂, ?_⟩
  intro hgen
  obtain ⟨ρ₁, ρ₂, hne, x, y, hx, hy, hxy, h₁, h₂⟩ :=
    generic_two_scales_do_not_separate_scale_characters
  exact hne (hgen ρ₁ ρ₂ x y hx hy hxy h₁ h₂)

/-! ## §3 — La paire réfléchie vit dans la direction réelle : la force première n'y est pas
exercée -/

/-- **§3.a — Une seule échelle suffit, sur le caractère.** Pour un réel `t`, `exp(t·L) = 1`
avec `L ≠ 0` force `t = 0`. Version utile : le caractère d'échelle de la paire réfléchie a un
exposant RÉEL (`reflectedPairRatio_exponent_eq_ofReal`), donc aucune périodicité `2πi` ne peut
le masquer. -/
theorem real_exponent_scale_character_eq_forces_zero
    {t L : ℝ} (hL : L ≠ 0)
    (h : Complex.exp (((t : ℝ) : ℂ) * ((L : ℝ) : ℂ)) = 1) : t = 0 := by
  have hcast : ((t : ℝ) : ℂ) * ((L : ℝ) : ℂ) = (((t * L : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_exp, ← Complex.ofReal_one, Complex.ofReal_inj] at h
  have : t * L = 0 := by
    have h0 : Real.exp (t * L) = Real.exp 0 := by rw [Real.exp_zero]; exact h
    exact Real.exp_eq_exp.mp h0
  rcases mul_eq_zero.mp this with ht | hL0
  · exact ht
  · exact absurd hL0 hL

/-- **§3.b — DÉGÉNÉRESCENCE DE LA PAIRE RÉFLÉCHIE.** Pour la paire réfléchie, la coïncidence
des caractères d'échelle à UNE SEULE échelle positive `≠ 1` — première ou non — force déjà la
ligne critique.

L'hypothèse de primalité du §1.c n'est donc jamais exercée sur cet objet : la paire réfléchie
est exactement la direction RÉELLE (`(1-conj ρ) - ρ = 1 - 2·Re ρ`), celle où l'indépendance
multiplicative des premiers n'a rien à séparer. -/
theorem reflectedPair_single_scale_character_eq_forces_critical_line
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (h : voiceScaleCharacter
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) (Real.log x)
        = voiceScaleCharacter (ρ : ℂ) (Real.log x)) :
    (ρ : ℂ).re = 1 / 2 := by
  have hL : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  unfold voiceScaleCharacter at h
  have hexp : Complex.exp
      ((((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        * ((Real.log x : ℝ) : ℂ)) = 1 := by
    rw [show ((((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        * ((Real.log x : ℝ) : ℂ))
      = ((((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
            - ((1 / 2 : ℝ) : ℂ)) * ((Real.log x : ℝ) : ℂ))
        - (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ)) * ((Real.log x : ℝ) : ℂ)) by ring,
      Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  rw [reflectedPairRatio_exponent_eq_ofReal ρ] at hexp
  have ht := real_exponent_scale_character_eq_forces_zero (t := 1 - 2 * (ρ : ℂ).re) hL hexp
  linarith

/-- **§3.c — Forme « point fixe » de §3.b**, directement composable avec la spine. -/
theorem reflectedPair_single_scale_character_eq_forces_reflect_fixed
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (h : voiceScaleCharacter
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) (Real.log x)
        = voiceScaleCharacter (ρ : ℂ) (Real.log x)) :
    reflectConjZero ρ = ρ :=
  reflectConjZero_eq_self_iff.mpr
    (reflectedPair_single_scale_character_eq_forces_critical_line hx hx1 h)

/-- **§3.d — AUDIT DE CHARGE, portée exacte.** Sur la paire réfléchie, la conclusion du §1.c
est atteinte avec UNE échelle non première : la primalité n'est pas load-bearing ICI.

Ce théorème n'affirme PAS qu'aucune loi première ne peut contraindre la paire réfléchie ; il
affirme exactement que ce mécanisme-ci n'a pas besoin de la primalité sur cet objet. -/
theorem reflectedPair_prime_hypothesis_not_needed
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ∀ x : ℝ, 0 < x → x ≠ 1 →
      (voiceScaleCharacter
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) (Real.log x)
        = voiceScaleCharacter (ρ : ℂ) (Real.log x)) →
      reflectConjZero ρ = ρ :=
  fun _ hx hx1 h =>
    reflectedPair_single_scale_character_eq_forces_reflect_fixed hx hx1 h

/-! ## §4 — Arête terminale resserrée : UNE échelle première -/

/-- **Verrou terminal 10AM.** Pour chaque zéro non trivial, il existe UNE échelle première à
laquelle les deux membres de la paire réfléchie agissent avec le même caractère d'échelle.

Plus court que `PrimeForcedTwoScaleRatioRecurrence` (10AK) : une échelle au lieu de deux, et
énoncé sur le caractère PRÉ-QUOTIENT, sans jamais former `reflectedPairRatio`. -/
def SinglePrimeScaleCharacterCoincidence : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, ∃ n : ℕ,
    voiceScaleCharacter
        ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) (Real.log (p n))
      = voiceScaleCharacter (ρ : ℂ) (Real.log (p n))

/-- **§4.a — Le verrou donne la ligne critique.** -/
theorem critical_line_of_singlePrimeScaleCharacterCoincidence
    (h : SinglePrimeScaleCharacterCoincidence)
    (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) : ρ.re = 1 / 2 := by
  obtain ⟨n, hn⟩ := h ⟨ρ, hρ⟩
  have hp2 : 2 ≤ p n := two_le_p n
  refine reflectedPair_single_scale_character_eq_forces_critical_line
    (x := (p n : ℝ)) (by exact_mod_cast (p_prime n).pos) ?_ hn
  intro hcon
  have : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp2
  rw [hcon] at this
  linarith

/-- **§4.b — Le verrou donne RH.** -/
theorem riemannHypothesis_of_singlePrimeScaleCharacterCoincidence
    (h : SinglePrimeScaleCharacterCoincidence) : RiemannHypothesis :=
  fun _ hz hs ht => critical_line_of_singlePrimeScaleCharacterCoincidence h _ ⟨hz, hs, ht⟩

/-- **§4.c — Réciproque : RH donne le verrou.** Sur la ligne critique
`reflectConjZero ρ = ρ`, donc les deux caractères coïncident à toute échelle, en particulier
à l'échelle `p 0 = 2`. -/
theorem singlePrimeScaleCharacterCoincidence_of_riemannHypothesis
    (h : RiemannHypothesis) : SinglePrimeScaleCharacterCoincidence := by
  intro ρ
  refine ⟨0, ?_⟩
  have hon : (ρ : ℂ).re = 1 / 2 := h (ρ : ℂ) ρ.2.1 ρ.2.2.1 ρ.2.2.2
  rw [reflectConjZero_eq_self_iff.mpr hon]

/-- **§4.d — ÉQUIVALENCE EXACTE.** Le verrou 10AM est une REFORMULATION de RH, pas une
réduction. Conformément à la doctrine du dépôt, cela n'interdit pas de le prouver ; cela
interdit de le présenter comme une sous-étape strictement plus faible. -/
theorem singlePrimeScaleCharacterCoincidence_iff_riemannHypothesis :
    SinglePrimeScaleCharacterCoincidence ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_singlePrimeScaleCharacterCoincidence,
   singlePrimeScaleCharacterCoincidence_of_riemannHypothesis⟩

/-! ## §5 — Ce que le module N'établit PAS

Aucun `False` n'est dérivé de `lossless_offline_rigidity_spine` : F13 reste OUVERT.

Le §1.c est une loi première authentique (test de suppression compilé au §2.b), mais le §3
prouve qu'elle n'est pas exercée par la paire réfléchie, dont la différence est réelle. Pour
exercer réellement la force du §1.c, il faut un couple de zéros dont la DIFFÉRENCE n'est pas
réelle — donc PAS la paire réfléchie, qui a la même hauteur (item 2 de la spine).

C'est l'opération mathématique suivante, et elle est nouvelle :

```text
trouver une loi, issue des vrais premiers, forçant la coïncidence des caractères d'échelle
à deux échelles premières distinctes pour un couple de zéros de HAUTEURS DIFFÉRENTES
```

Statuts à ne pas dépasser :

```text
PRIME_STRUCTURE_LOAD_BEARING_ON_THE_SCALE_CHARACTER      = PROVED (§1.c + §2.b)
PRIME_HYPOTHESIS_NOT_NEEDED_ON_THE_REFLECTED_PAIR        = PROVED (§3.b)
NO_PRIME_LAW_CAN_CONSTRAIN_THE_REFLECTED_PAIR            = NOT_PROVED
F13_CLOSED                                               = false
```
-/

end RhGap

/-!
## Audit des axiomes
-/

#print axioms RhGap.nat_prime_log_relation_absurd
#print axioms RhGap.int_prime_log_relation_forces_zero
#print axioms RhGap.voiceScaleCharacter_two_prime_scales_injective
#print axioms RhGap.generic_two_scales_do_not_separate_scale_characters
#print axioms RhGap.prime_hypothesis_is_load_bearing_in_two_scale_faithfulness
#print axioms RhGap.reflectedPair_single_scale_character_eq_forces_critical_line
#print axioms RhGap.reflectedPair_single_scale_character_eq_forces_reflect_fixed
#print axioms RhGap.singlePrimeScaleCharacterCoincidence_iff_riemannHypothesis
