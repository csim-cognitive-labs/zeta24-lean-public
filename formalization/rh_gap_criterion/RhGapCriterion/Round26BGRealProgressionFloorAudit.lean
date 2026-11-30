/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26BBLocalPassageRigidityAudit
import RhGapCriterion.Round26B4TrueAbelVariation

/-!
# Tour 10BG — audit scientifique de la progression réelle : H-A, H-B, H-C, H-D

Ce module ne crée aucune loi terminale et ne ferme pas RH.  Il n'élimine AUCUNE route : les
quatre hypothèses restent OUVERTES.  Il établit seulement des acquis positifs et des
insuffisances portant sur des objets NOMMÉS et précisément quantifiés.

```text
H-A = OPEN                 acquis : le majorant Abel ACTUEL est insuffisant
H-B = OPEN                 acquis : la positivité BRUTE de la forme close est exponent-blind
H-C = OPEN / PARTIAL       acquis : le simple transport par égalité est redondant ;
                           l'admissibilité forte n'est PAS tranchée
H-D = OPEN

LOCAL_ROUTE             = OPEN
MULTI_COLUMN_ROUTE      = OPEN
GLOBAL_ASYMPTOTIC_ROUTE = OPEN
UNIQUE_SURVIVING_ROUTE  = NOT PROVED
```

## Ce qui est nouveau ici

La forme close 10AV

```text
‖Dρ(x)‖² = A x^(2β) + B x^(2(1-β)) + 2 C x,   A > 0, B > 0, C de signe libre
```

est réécrite dans sa variable naturelle `t = x^(2β-1)` :

```text
‖Dρ(x)‖² / x = A t + B / t + 2 C.
```

Deux faits exacts en découlent, aucun des deux n'était énoncé dans le corpus :

* **plancher AM-GM atteint** : la quantité normalisée au poids critique admet le minimum
  `F ρ = 2 √(A B) + 2 C ≥ 0`, et hors ligne ce minimum est **atteint à une échelle finie** ;
* **non-bornitude** : la même quantité est non bornée supérieurement hors ligne.

## PORTÉE DU MINIMUM ATTEINT — restriction essentielle

`reflectedNormSqProfile_floor_attained` fournit un réel `x > 0` **quelconque**, en aucun cas
une colonne première.  Le contrôle numérique E034 bloc B donne l'échelle réalisante

```text
x* = √(B/A) ^ (1/(2β-1)) ,   γ ≈ 14.13 → x* ≈ 1.00997 ;   γ = 1000 → x* ≈ 1.000002
```

donc `x* < 2` dans tous les cas testés : **l'échelle réalisante n'est jamais une colonne
première**.  Aucune conclusion du type « le minimum est atteint ⇒ une lecture locale à une
colonne première ne peut pas séparer » n'est donc licite, et aucune n'est tirée ici.  La route
locale reste OUVERTE.

## Ce que chaque théorème établit, exactement

* **H-A** — `trueAbel_majorant_ge_row_size` et `rpow_gt_half_beats_critical_order` montrent que
  le majorant d'Abel **tel qu'il est actuellement écrit** est minoré par la taille d'une seule
  entrée de ligne, donc ne peut pas certifier l'ordre critique hors ligne.  Cela concerne CE
  majorant et lui seul : rien n'est démontré sur une borne pondérée future, ni sur le porteur
  `reflectedGrammarCovariation` de 10BF.  H-A reste OUVERTE.
* **H-B** — `closedForm_nonneg_is_exponent_blind` montre que la positivité **brute** de cette
  forme close précise vaut pour tout exposant réel.  Cela concerne cette famille de certificats
  et elle seule ; une non-compensation obtenue autrement n'est pas visée.  H-B reste OUVERTE.
  Le module `Round26BGCorrectivePhaseCandidate.lean` exploite d'ailleurs une information de
  PHASE que ce certificat brut ignore.
* **H-C** — `transport_adds_no_exclusion` montre que le simple transport par égalité est
  redondant.  L'admissibilité forte (classe restreinte de sources) n'est PAS tranchée.
  H-C reste OUVERTE / PARTIELLE.
* **H-D** — `sound_complete_member_detector_iff_critical_line` est une remarque logique : une
  équivalence à la cible n'est pas à elle seule une preuve de circularité.  Elle n'élimine ni
  ne valide aucune candidate.  H-D reste OUVERTE.

Aucun théorème de ce fichier n'utilise `hoff` comme prémisse cachée d'une conclusion
inconditionnelle, et aucun n'assume `ReflectedChangeFamilyCompatibility`.  Aucun ne doit être
présenté comme éliminant une classe plus large que ses quantificateurs réels.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## BG-1 — l'inégalité AM-GM exacte et son égalité -/

/-- Minoration AM-GM : `A t + B / t ≥ 2 √(A B)` pour `A, B, t > 0`. -/
theorem two_sqrt_mul_le_add_div {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    2 * Real.sqrt (A * B) ≤ A * t + B / t := by
  have hAt : (0 : ℝ) ≤ A * t := by positivity
  have hBt : (0 : ℝ) ≤ B / t := by positivity
  have hu : Real.sqrt (A * t) ^ 2 = A * t := Real.sq_sqrt hAt
  have hv : Real.sqrt (B / t) ^ 2 = B / t := Real.sq_sqrt hBt
  have huv : Real.sqrt (A * t) * Real.sqrt (B / t) = Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul hAt]
    congr 1
    field_simp
  nlinarith [sq_nonneg (Real.sqrt (A * t) - Real.sqrt (B / t))]

/-- Le minimum AM-GM est **atteint** en `t = √(B/A)` : l'inégalité précédente est une égalité
là, donc le plancher n'est jamais strictement meilleur que la valeur réelle. -/
theorem add_div_eq_two_sqrt_mul {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * Real.sqrt (B / A) + B / Real.sqrt (B / A) = 2 * Real.sqrt (A * B) := by
  have hBA : (0 : ℝ) < B / A := by positivity
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = B / A :=
    ⟨Real.sqrt (B / A), Real.sqrt_pos.mpr hBA, Real.sq_sqrt hBA.le⟩
  have hsv : Real.sqrt (B / A) = s := by rw [← hs2, Real.sqrt_sq hs.le]
  have hBs : B = A * s ^ 2 := by rw [hs2]; field_simp
  have hAB : Real.sqrt (A * B) = A * s := by
    have hsq : A * B = (A * s) ^ 2 := by rw [hBs]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsv, hAB, hBs]
  field_simp
  ring

/-! ## BG-2 — la positivité BRUTE de cette forme close est aveugle à l'exposant

Portée exacte : le certificat `0 ≤ A x^(1+e) + B x^(1-e) + 2 C x` suit de `A, B > 0` et de
`F = 2√(AB) + 2C ≥ 0` seuls, donc il vaut pour tout `e` et ne sépare pas `e = 0` de `e ≠ 0`.

Ceci concerne CE certificat brut et lui seul.  Il n'est PAS démontré qu'aucune non-compensation
n'existe : `Round26BGCorrectivePhaseCandidate.lean` exploite précisément une information de
PHASE que ce certificat brut jette.  H-B reste OUVERTE. -/

/-- La positivité brute de la forme close vaut pour **tout** exposant réel `e`, donc elle ne
contient aucune information sur `e`, donc aucune sur `Re ρ`. -/
theorem closedForm_nonneg_is_exponent_blind
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hfloor : 0 ≤ 2 * Real.sqrt (A * B) + 2 * C)
    (e : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ A * x ^ (1 + e) + B * x ^ (1 - e) + 2 * C * x := by
  have ht : (0 : ℝ) < x ^ e := Real.rpow_pos_of_pos hx e
  have h1 : x ^ (1 + e) = x * x ^ e := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have h2 : x ^ (1 - e) = x / x ^ e := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hkey : 2 * Real.sqrt (A * B) ≤ A * x ^ e + B / x ^ e :=
    two_sqrt_mul_le_add_div hA hB ht
  have hexp : A * x ^ (1 + e) + B * x ^ (1 - e) + 2 * C * x
      = x * (A * x ^ e + B / x ^ e + 2 * C) := by
    rw [h1, h2]; ring
  rw [hexp]
  have : 0 ≤ A * x ^ e + B / x ^ e + 2 * C := by linarith
  positivity

/-! ## BG-3 — le plancher canonique du profil réfléchi -/

/-- Plancher canonique du défaut réfléchi normalisé au poids critique.  Construit à partir de
`ρ` seul, via les trois coefficients déjà compilés en 10AV. -/
noncomputable def reflectedFloor (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  2 * Real.sqrt (reflectedCoeffA ρ * reflectedCoeffB ρ) + 2 * reflectedCoeffC ρ

/-- Réécriture du profil 10AV dans sa variable naturelle `t = x^(2 Re ρ - 1)`. -/
theorem reflectedNormSqProfile_factor {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedNormSqProfile ρ x
      = x * (reflectedCoeffA ρ * x ^ (2 * (ρ : ℂ).re - 1)
          + reflectedCoeffB ρ / x ^ (2 * (ρ : ℂ).re - 1)
          + 2 * reflectedCoeffC ρ) := by
  have key1 : x ^ ((1 : ℝ) + (2 * (ρ : ℂ).re - 1))
      = x ^ (1 : ℝ) * x ^ (2 * (ρ : ℂ).re - 1) := Real.rpow_add hx _ _
  rw [Real.rpow_one] at key1
  have h1 : x ^ (2 * (ρ : ℂ).re) = x * x ^ (2 * (ρ : ℂ).re - 1) := by
    rw [← key1]; congr 1; ring
  have key2 : x ^ ((1 : ℝ) - (2 * (ρ : ℂ).re - 1))
      = x ^ (1 : ℝ) / x ^ (2 * (ρ : ℂ).re - 1) := Real.rpow_sub hx _ _
  rw [Real.rpow_one] at key2
  have h2 : x ^ (2 * (1 - (ρ : ℂ).re)) = x / x ^ (2 * (ρ : ℂ).re - 1) := by
    rw [← key2]; congr 1; ring
  unfold reflectedNormSqProfile
  rw [h1, h2]
  ring

/-- **Le plancher est valide à toute échelle.**  Minoration inconditionnelle du défaut
réfléchi exact par une quantité d'**ordre critique** `x`. -/
theorem reflectedNormSqProfile_ge_floor {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedFloor ρ * x ≤ reflectedNormSqProfile ρ x := by
  have ht : (0 : ℝ) < x ^ (2 * (ρ : ℂ).re - 1) := Real.rpow_pos_of_pos hx _
  have hkey := two_sqrt_mul_le_add_div (reflectedCoeffA_pos ρ) (reflectedCoeffB_pos ρ) ht
  rw [reflectedNormSqProfile_factor hx ρ, reflectedFloor]
  nlinarith [hx.le, hkey]

/-- **Le plancher est positif ou nul.**  Identité exacte : `reflectedFloor ρ` vaut
`2 (‖aρ‖ ‖bρ‖ - Re (aρ conj bρ))`, donc sa positivité est exactement `Re z ≤ ‖z‖`.  Sur la
ligne critique les deux amplitudes coïncident et le plancher vaut `0`. -/
theorem reflectedFloor_nonneg (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    0 ≤ reflectedFloor ρ := by
  have hsq : Real.sqrt (reflectedCoeffA ρ * reflectedCoeffB ρ)
      = ‖reflectedRowCoeff ρ‖ * ‖reflectedRowCoeff (reflectConjZero ρ)‖ := by
    unfold reflectedCoeffA reflectedCoeffB
    rw [show ‖reflectedRowCoeff ρ‖ ^ 2 * ‖reflectedRowCoeff (reflectConjZero ρ)‖ ^ 2
        = (‖reflectedRowCoeff ρ‖ * ‖reflectedRowCoeff (reflectConjZero ρ)‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hre := Complex.re_le_norm
    (reflectedRowCoeff ρ * (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ)))
  rw [norm_mul, Complex.norm_conj] at hre
  unfold reflectedFloor reflectedCoeffC
  rw [hsq]
  linarith

/-! ## BG-4 — hors ligne, le plancher est ATTEINT à une échelle réelle finie

Portée exacte, à ne pas dépasser : l'échelle produite est un réel `x > 0` quelconque.  Le
contrôle E034 bloc B montre `x* < 2` dans tous les cas testés, donc cette échelle n'est JAMAIS
une colonne première.  Aucune conséquence sur les lectures locales à une colonne première ne
peut en être tirée ; la route locale reste OUVERTE. -/

/-- **Le plancher est atteint hors ligne.**  Il existe une échelle finie `x > 0` où le carré
du défaut réfléchi vaut exactement `reflectedFloor ρ * x`, c'est-à-dire est **d'ordre critique
exact**.  L'échelle est `x = √(B/A) ^ (1 / (2 Re ρ - 1))`, licite précisément parce que
`Re ρ ≠ 1/2`. -/
theorem reflectedNormSqProfile_floor_attained
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ x : ℝ, 0 < x ∧ reflectedNormSqProfile ρ x = reflectedFloor ρ * x := by
  have hA := reflectedCoeffA_pos ρ
  have hB := reflectedCoeffB_pos ρ
  have he : 2 * (ρ : ℂ).re - 1 ≠ 0 := by
    intro h; apply hoff; linarith
  set s : ℝ := Real.sqrt (reflectedCoeffB ρ / reflectedCoeffA ρ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  refine ⟨s ^ (1 / (2 * (ρ : ℂ).re - 1)), Real.rpow_pos_of_pos hs _, ?_⟩
  have hx : (0 : ℝ) < s ^ (1 / (2 * (ρ : ℂ).re - 1)) := Real.rpow_pos_of_pos hs _
  have hback : (s ^ (1 / (2 * (ρ : ℂ).re - 1))) ^ (2 * (ρ : ℂ).re - 1) = s := by
    rw [← Real.rpow_mul hs.le, one_div_mul_cancel he, Real.rpow_one]
  rw [reflectedNormSqProfile_factor hx ρ, hback, reflectedFloor,
    add_div_eq_two_sqrt_mul hA hB]
  ring

/-- **Forme `IsLeast`.**  Hors ligne, l'ensemble des valeurs du défaut réfléchi normalisé au
poids critique admet `reflectedFloor ρ` comme **plus petit élément** : minoration valide ET
atteinte.  L'ordre critique n'est donc jamais violé « à toute échelle ». -/
theorem normalizedReflectedDefect_isLeast
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    IsLeast {y : ℝ | ∃ x : ℝ, 0 < x ∧ ‖reflectedResidueDifference ρ x‖ ^ 2 / x = y}
      (reflectedFloor ρ) := by
  constructor
  · obtain ⟨x, hx, hval⟩ := reflectedNormSqProfile_floor_attained ρ hoff
    refine ⟨x, hx, ?_⟩
    rw [norm_reflectedResidueDifference_sq hx ρ, hval]
    field_simp
  · rintro y ⟨x, hx, rfl⟩
    rw [norm_reflectedResidueDifference_sq hx ρ, le_div_iff₀ hx]
    exact reflectedNormSqProfile_ge_floor hx ρ

/-- Contrepartie exacte : hors ligne la même quantité normalisée est **non bornée
supérieurement**.  La signature hors ligne est donc l'étendue de la quantité sur toutes les
échelles, jamais sa valeur à une échelle. -/
theorem normalizedReflectedDefect_unbounded
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ M < ‖reflectedResidueDifference ρ x‖ ^ 2 / x := by
  have hA := reflectedCoeffA_pos ρ
  have hB := reflectedCoeffB_pos ρ
  have he : 2 * (ρ : ℂ).re - 1 ≠ 0 := by
    intro h; apply hoff; linarith
  -- choisir `t` assez grand, puis remonter à `x` par la bijection `x ↦ x ^ (2 Re ρ - 1)`.
  obtain ⟨t, ht0, htM⟩ : ∃ t : ℝ, 0 < t ∧ M < reflectedCoeffA ρ * t + 2 * reflectedCoeffC ρ := by
    refine ⟨max 1 ((M - 2 * reflectedCoeffC ρ + 1) / reflectedCoeffA ρ), ?_, ?_⟩
    · exact lt_of_lt_of_le one_pos (le_max_left _ _)
    · have hge : (M - 2 * reflectedCoeffC ρ + 1) / reflectedCoeffA ρ
          ≤ max 1 ((M - 2 * reflectedCoeffC ρ + 1) / reflectedCoeffA ρ) := le_max_right _ _
      have := (div_le_iff₀ hA).mp hge
      nlinarith [this]
  refine ⟨t ^ (1 / (2 * (ρ : ℂ).re - 1)), Real.rpow_pos_of_pos ht0 _, ?_⟩
  have hx : (0 : ℝ) < t ^ (1 / (2 * (ρ : ℂ).re - 1)) := Real.rpow_pos_of_pos ht0 _
  have hback : (t ^ (1 / (2 * (ρ : ℂ).re - 1))) ^ (2 * (ρ : ℂ).re - 1) = t := by
    rw [← Real.rpow_mul ht0.le, one_div_mul_cancel he, Real.rpow_one]
  rw [norm_reflectedResidueDifference_sq hx ρ, lt_div_iff₀ hx,
    reflectedNormSqProfile_factor hx ρ, hback]
  have hpos : 0 < reflectedCoeffB ρ / t := by positivity
  nlinarith [hx, htM, hpos]

/-! ## BG-5 — le majorant d'Abel ACTUEL est de taille de ligne

Aucune loi quantitative de cancellation n'est affirmée ici.  L'expérience E033 bloc 2 mesurait
`Σ wₖ D(pₖ)`, qui n'est PAS le porteur de 10BF ; elle est invalidée et remplacée par E034
bloc A, qui mesure le vrai porteur `Σ wₖ (D(p_{k+1}) - D(pₖ))` et n'y observe aucune
cancellation anormale par rapport au contrôle à signes aléatoires.

Le théorème ci-dessous porte donc uniquement sur le majorant d'Abel **tel qu'il est
actuellement écrit** (`grammarVoiceRow_norm_le_true_abel`) : il est minoré par la taille d'une
seule entrée de ligne, `‖aρ‖ · x^(Re ρ)`.  Rien n'est démontré sur une borne pondérée future
ni sur le porteur `reflectedGrammarCovariation`.  H-A reste OUVERTE. -/

/-- Taille exacte d'une entrée de ligne à l'échelle `x > 0`. -/
theorem norm_rowEntry_eq_coeff_rpow {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖nontrivialZeroResidueTerm x ρ‖ = ‖reflectedRowCoeff ρ‖ * x ^ ((ρ : ℂ).re) := by
  rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]

/-- Le majorant d'Abel ACTUEL de la ligne grammaire-voix est toujours au moins égal à la taille
d'une seule entrée de ligne, donc au moins `‖aρ‖ · p(n+K)^(Re ρ)`.  Insuffisance de CE majorant,
pas d'une classe plus large. -/
theorem trueAbel_majorant_ge_row_size
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    ‖reflectedRowCoeff ρ‖ * (p (n + K) : ℝ) ^ ((ρ : ℂ).re)
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
          + (2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
              + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖) := by
  have hp : (0 : ℝ) < (p (n + K) : ℝ) := by exact_mod_cast (p_prime (n + K)).pos
  rw [← norm_rowEntry_eq_coeff_rpow hp ρ]
  have hrest : (0 : ℝ) ≤ 2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
      + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : (0 : ℝ) ≤ ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖ :=
      norm_nonneg _
    linarith
  linarith

/-- Fait réel générique : une puissance d'exposant `> 1/2` finit par dépasser toute borne
d'ordre critique `x^(1/2)`.  Combiné au théorème précédent, cela prouve qu'aucun majorant issu
de l'alternance `2/4` ne peut certifier l'ordre critique hors ligne. -/
theorem rpow_gt_half_beats_critical_order {b c C : ℝ} (hb : 1 / 2 < b) (hc : 0 < c) :
    ∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → C * x ^ ((1 : ℝ) / 2) < c * x ^ b := by
  have hd : 0 < b - 1 / 2 := by linarith
  have hev : ∀ᶠ y : ℝ in Filter.atTop, C / c < y ^ (b - 1 / 2) :=
    (tendsto_rpow_atTop hd).eventually_gt_atTop _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 X₀, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hgt : C / c < x ^ (b - 1 / 2) := hX₀ x (le_trans (le_max_right _ _) hx)
  have hsplit : x ^ b = x ^ (b - 1 / 2) * x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hhalf : (0 : ℝ) < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  rw [hsplit]
  have hC : C < c * x ^ (b - 1 / 2) := by
    rw [div_lt_iff₀ hc] at hgt; linarith
  calc C * x ^ ((1 : ℝ) / 2)
      < (c * x ^ (b - 1 / 2)) * x ^ ((1 : ℝ) / 2) := by
        exact mul_lt_mul_of_pos_right hC hhalf
    _ = c * (x ^ (b - 1 / 2) * x ^ ((1 : ℝ) / 2)) := by ring

/-! ## BG-6 — H-C : le transport n'apporte aucune exclusion

L'injectivité sur la classe des sources admissibles se ramène à l'égalité déjà compilée
`primeDeterminedZeroSource F = canonicalZetaZeroSource`.  Une propriété transportée le long
d'une égalité est une propriété du **même terme** : elle ne peut donc pas fournir simultanément
`P` et `¬ P`.  H-C est REDONDANTE. -/

/-- Le transport d'une propriété le long d'une égalité est une équivalence : il n'ajoute
strictement rien à ce qui est déjà vrai de la cible. -/
theorem transport_adds_no_exclusion {α : Sort*} {S T : α} (h : S = T) (P : α → Prop) :
    P S ↔ P T := by rw [h]

/-- **H-C REDONDANTE, forme appliquée.**  Toute propriété établie de la source déterminée par
les premiers est exactement une propriété de la source canonique — jamais une contrainte
supplémentaire sur elle. -/
theorem primeDetermined_transport_adds_no_exclusion
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K)
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (P : ZeroSource → Prop) :
    P (primeDeterminedZeroSource F) ↔ P canonicalZetaZeroSource :=
  transport_adds_no_exclusion (G.primes_determine_zero_source F hF) P

/-! ## BG-7 — remarque logique : une équivalence à la cible n'est pas une preuve de circularité

Ce résultat ne réfute rien et ne valide rien.  Il dit seulement qu'une équivalence à la cible
ne suffit PAS, à elle seule, à établir la circularité d'une candidate. -/

/-- **Certificat de classe.**  Si une propriété `P` des membres de la constellation est correcte
(vraie sur la ligne) et détectrice (fausse hors ligne), alors « `P` pour tout membre » est
**logiquement équivalent** à la ligne critique globale.

Conséquence méthodologique : une équivalence avec la ligne critique n'est pas, À ELLE SEULE, un
motif de rejet, puisque toute candidate qui fermerait est nécessairement de cette forme.  Elle
reste un motif d'interdiction d'ASSUMER la propriété comme prémisse.  Ce théorème n'autorise
aucune candidate et n'en élimine aucune. -/
theorem sound_complete_member_detector_iff_critical_line
    (P : {ρ : ℂ // IsNontrivialZetaZero ρ} → Prop)
    (hon : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2 → P ρ)
    (hoff : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re ≠ 1 / 2 → ¬ P ρ) :
    (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, P ρ)
      ↔ ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  constructor
  · intro hall ρ hρ
    by_contra hne
    exact hoff ⟨ρ, hρ⟩ hne (hall ⟨ρ, hρ⟩)
  · intro hline ρ
    exact hon ρ (hline (ρ : ℂ) ρ.property)

/-- Forme d'interface : une telle `P`, si elle est prouvée inconditionnellement, donne la ligne
critique globale.  Le fichier ne fournit AUCUNE telle preuve. -/
theorem global_critical_line_of_sound_complete_detector
    (P : {ρ : ℂ // IsNontrivialZetaZero ρ} → Prop)
    (hon : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2 → P ρ)
    (hoff : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re ≠ 1 / 2 → ¬ P ρ)
    (hproved : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, P ρ) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 :=
  (sound_complete_member_detector_iff_critical_line P hon hoff).mp hproved

/-! ## BG-8 — résumé compilé du tour

Aucune loi terminale n'est produite et AUCUNE route n'est éliminée.  Acquis : la factorisation
10AV, le plancher AM-GM, `reflectedFloor_nonneg`, le minimum continu atteint hors ligne, la
non-bornitude continue, l'aveuglement à l'exposant de CETTE positivité brute, l'insuffisance du
majorant d'Abel ACTUEL, et la redondance du SIMPLE transport par égalité. -/

/-- Résumé formel : hors ligne, la quantité normalisée admet un plus petit élément atteint ET
n'est pas majorée.  C'est la caractérisation exacte de la signature hors ligne de la paire. -/
theorem offline_normalized_defect_least_and_unbounded
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    IsLeast {y : ℝ | ∃ x : ℝ, 0 < x ∧ ‖reflectedResidueDifference ρ x‖ ^ 2 / x = y}
        (reflectedFloor ρ)
      ∧ ∀ M : ℝ, ∃ x : ℝ, 0 < x ∧ M < ‖reflectedResidueDifference ρ x‖ ^ 2 / x :=
  ⟨normalizedReflectedDefect_isLeast ρ hoff, normalizedReflectedDefect_unbounded ρ hoff⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.two_sqrt_mul_le_add_div
#print axioms RhGap.add_div_eq_two_sqrt_mul
#print axioms RhGap.closedForm_nonneg_is_exponent_blind
#print axioms RhGap.reflectedNormSqProfile_factor
#print axioms RhGap.reflectedNormSqProfile_ge_floor
#print axioms RhGap.reflectedFloor_nonneg
#print axioms RhGap.reflectedNormSqProfile_floor_attained
#print axioms RhGap.normalizedReflectedDefect_isLeast
#print axioms RhGap.normalizedReflectedDefect_unbounded
#print axioms RhGap.norm_rowEntry_eq_coeff_rpow
#print axioms RhGap.trueAbel_majorant_ge_row_size
#print axioms RhGap.rpow_gt_half_beats_critical_order
#print axioms RhGap.transport_adds_no_exclusion
#print axioms RhGap.primeDetermined_transport_adds_no_exclusion
#print axioms RhGap.sound_complete_member_detector_iff_critical_line
#print axioms RhGap.global_critical_line_of_sound_complete_detector
#print axioms RhGap.offline_normalized_defect_least_and_unbounded
