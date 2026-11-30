/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# Round 26-EP / Tour 10DW — TERMINAL FIDELITY : COMPOSITION ARITHMÉTIQUE PORTEUSE DE PHASE

Objectif unique : tenter de DÉRIVER `orientedFidelitySurface` (le champ terminal du TDD
`GrammarTowerZeroFidelityObject`, Tour 10DU) depuis les objets DÉJÀ PRÉSENTS au dépôt.

Le TDD 10DU est FIGÉ : ce fichier ne le modifie pas, n'ajoute aucun socket, et ne suppose
jamais `orientedFidelitySurface`, la normalité, l'unitarité, la ligne critique ou RH.

Ce que 10DV avait laissé : `MISSING_COMPOSITION` = l'égalité des caractères orientés doit être
FOURNIE par la vraie structure première. Ce tour construit donc :

* la SIGNATURE BRUTE d'un vrai zéro à une échelle première (`rawZeroPrimeSignature`) ;
* les RÉDUCTEURS single-prime et inter-échelles, et leur classification exacte
  `GENERIC_Z_VALID` / `TRUE_ZERO_ONLY` ;
* la réparation de l'orientation signée (τ15/τ51) et son relèvement COMPLEXE ;
* le Gram HERMITIEN complet avec les DEUX polarisations (réelle et imaginaire, tests ±i) ;
* le Gram inter-échelles d'un vrai zéro (`rawHermitian`), qui est le premier objet de ce
  dépôt à retenir SIMULTANÉMENT `beta`, `gamma` ET la provenance zéro ;
* le test de suppression du vieux contre-modèle sectoriel `(c+t, -t, 0, 0)`.

Aucun `sorry`, aucun `admit`, aucun axiome nouveau.
-/
import RhGapCriterion.Round26EOComplexZeroTowerReconstruction
import RhGapCriterion.Round26B4GrammarSpectralSectors
import RhGapCriterion.Round26B4ProjectedAnnularAccumulation

open Complex

noncomputable section

namespace RhGap

/-! ## §B — PRIORITÉ 1 : la SIGNATURE BRUTE d'un vrai zéro à une échelle première

Helper purement formulaire, extrait de la ligne complexe de 10DV. On ne quotiente JAMAIS
`ρ` par `reflectConjZero ρ` : les deux signatures sont conservées séparément. -/

/-- **La signature brute du vrai zéro `ρ` à l'échelle `P`.**
Amplitude propre du membre × inverse du caractère de tour. -/
def rawZeroPrimeSignature (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (P : ℝ) : ℂ :=
  reflectedRowCoeff ρ * (towerCharacter P (ρ : ℂ))⁻¹

/-- **La signature brute EST la ligne complexe de 10DV, à n'importe quel étage `m > 0`.** -/
theorem rawZeroPrimeSignature_eq_floorNormalizedZeroRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) {m : ℕ} (hm : 0 < m) :
    floorNormalizedZeroRow ρ m ((m : ℝ) * Real.log P) = rawZeroPrimeSignature ρ P := by
  rw [floorNormalizedZeroRow_at_primePower ρ hP hm, rawZeroPrimeSignature]

/-- **`rawZeroPrimeSignature_floor_independent`.**  La signature brute ne dépend d'AUCUN
étage : deux étages quelconques, lus chacun à sa coordonnée première-puissance propre,
donnent la même valeur complexe.  (Pour tout `ρ`, sans hypothèse de ligne critique.) -/
theorem rawZeroPrimeSignature_floor_independent
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    floorNormalizedZeroRow ρ m ((m : ℝ) * Real.log P)
      = floorNormalizedZeroRow ρ k ((k : ℝ) * Real.log P) :=
  floorNormalizedZeroRow_floor_independent_at_primePower ρ hP hm hk

/-- Forme fermée en caractère d'échelle : `C(ρ) · e^{(ρ-1/2) log P}`. -/
theorem rawZeroPrimeSignature_eq_coeff_mul_character
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) :
    rawZeroPrimeSignature ρ P
      = reflectedRowCoeff ρ * voiceScaleCharacter (ρ : ℂ) (Real.log P) := by
  rw [rawZeroPrimeSignature, towerCharacter, cpow_ofReal_pos_eq_exp hP, ← Complex.exp_neg,
    voiceScaleCharacter]
  congr 2
  push_cast
  ring

theorem rawZeroPrimeSignature_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) :
    rawZeroPrimeSignature ρ P ≠ 0 := by
  rw [rawZeroPrimeSignature_eq_coeff_mul_character ρ hP]
  exact mul_ne_zero (reflectedRowCoeff_ne_zero ρ) (Complex.exp_ne_zero _)

/-- **La signature brute est `TRUE_ZERO_ONLY`** : elle porte le facteur `reflectedRowCoeff`,
construit à partir de la MULTIPLICITÉ ANALYTIQUE du zéro, qui n'existe pour aucun point
générique.  On l'atteste par son module, non nul, égal à `‖C(ρ)‖ · e^{(β-1/2) log P}`. -/
theorem norm_rawZeroPrimeSignature
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) :
    ‖rawZeroPrimeSignature ρ P‖
      = ‖reflectedRowCoeff ρ‖ * Real.exp (((ρ : ℂ).re - 1 / 2) * Real.log P) := by
  rw [rawZeroPrimeSignature_eq_coeff_mul_character ρ hP, norm_mul, voiceScaleCharacter,
    Complex.norm_exp]
  congr 2
  simp

/-! ## §C — PRIORITÉ 1A : le TEST SINGLE PRIME

Le réducteur single-prime existe DÉJÀ au dépôt
(`reflectedPair_single_scale_character_eq_forces_critical_line`, Round26AM). On le rebranche
ici sur la signature brute, puis on cherche — sans la supposer — une source PREMIÈRE ou
GRAMMATICALE de son hypothèse. -/

/-- Le caractère nu porté par la signature brute (amplitude divisée). -/
def rawZeroPrimeCharacter (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (P : ℝ) : ℂ :=
  rawZeroPrimeSignature ρ P / reflectedRowCoeff ρ

theorem rawZeroPrimeCharacter_eq
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) :
    rawZeroPrimeCharacter ρ P = voiceScaleCharacter (ρ : ℂ) (Real.log P) := by
  rw [rawZeroPrimeCharacter, rawZeroPrimeSignature_eq_coeff_mul_character ρ hP,
    mul_comm, mul_div_assoc, div_self (reflectedRowCoeff_ne_zero ρ), mul_one]

/-- **RÉDUCTEUR SINGLE PRIME.**  À UNE SEULE échelle première, l'accord des caractères
orientés des deux membres réfléchis force déjà la ligne critique.

Ce théorème est SEULEMENT le réducteur : son hypothèse n'est produite par aucune source
de ce tour. -/
theorem character_agreement_at_one_prime_reflect_forces_critical
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ)
    (h : rawZeroPrimeCharacter (reflectConjZero ρ) (p n)
          = rawZeroPrimeCharacter ρ (p n)) :
    (ρ : ℂ).re = 1 / 2 := by
  have hp0 : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (p_prime n).pos
  have hp2 : (2 : ℕ) ≤ p n := two_le_p n
  have hp1 : ((p n : ℕ) : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ ((p n : ℕ) : ℝ) := by exact_mod_cast hp2
    intro hcon; rw [hcon] at this; linarith
  rw [rawZeroPrimeCharacter_eq _ hp0, rawZeroPrimeCharacter_eq _ hp0] at h
  exact reflectedPair_single_scale_character_eq_forces_critical_line hp0 hp1 h

/-- **CLASSIFICATION `M` DU RÉDUCTEUR SINGLE PRIME : `GENERIC_Z_VALID`.**

La même conclusion s'obtient pour un point complexe ARBITRAIRE : l'exposant de la paire
réfléchie est `1 - 2·Re z`, réel pour tout `z`.  Le réducteur n'utilise donc AUCUNE propriété
de vrai zéro — il ne peut pas, à lui seul, être une source de fidélité. -/
theorem generic_single_scale_character_eq_forces_critical
    (z : ℂ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (h : voiceScaleCharacter (1 - (starRingEnd ℂ) z) (Real.log x)
          = voiceScaleCharacter z (Real.log x)) :
    z.re = 1 / 2 := by
  have hL : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  unfold voiceScaleCharacter at h
  have hexp : Complex.exp (((1 - (starRingEnd ℂ) z) - z) * ((Real.log x : ℝ) : ℂ)) = 1 := by
    rw [show ((1 - (starRingEnd ℂ) z) - z) * ((Real.log x : ℝ) : ℂ)
        = ((1 - (starRingEnd ℂ) z) - ((1 / 2 : ℝ) : ℂ)) * ((Real.log x : ℝ) : ℂ)
          - (z - ((1 / 2 : ℝ) : ℂ)) * ((Real.log x : ℝ) : ℂ) by ring,
      Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hreal : (1 - (starRingEnd ℂ) z) - z = (((1 - 2 * z.re : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hreal] at hexp
  have ht := real_exponent_scale_character_eq_forces_zero
    (t := 1 - 2 * z.re) (L := Real.log x) hL hexp
  linarith

/-! ## §D — PRIORITÉ 1B : la SIGNATURE INTER-ÉCHELLES -/

/-- **La signature inter-échelles d'un vrai zéro.**  Quotient des deux signatures brutes. -/
def crossScaleSignature (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (P Q : ℝ) : ℂ :=
  rawZeroPrimeSignature ρ P / rawZeroPrimeSignature ρ Q

/-- **FORME FERMÉE EXACTE.**  `crossScaleSignature ρ P Q = (P/Q)^(ρ - 1/2)`.

L'amplitude `reflectedRowCoeff ρ` — SEULE porteuse de la provenance zéro — s'annule
identiquement dans le quotient. -/
theorem crossScaleSignature_eq
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    crossScaleSignature ρ P Q = voiceScaleCharacter (ρ : ℂ) (Real.log (P / Q)) := by
  rw [crossScaleSignature, rawZeroPrimeSignature_eq_coeff_mul_character ρ hP,
    rawZeroPrimeSignature_eq_coeff_mul_character ρ hQ, voiceScaleCharacter,
    voiceScaleCharacter, voiceScaleCharacter, Real.log_div hP.ne' hQ.ne']
  rw [mul_div_mul_left _ _ (reflectedRowCoeff_ne_zero ρ), ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Forme `cpow` de la forme fermée. -/
theorem crossScaleSignature_eq_cpow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    crossScaleSignature ρ P Q = ((P / Q : ℝ) : ℂ) ^ ((ρ : ℂ) - 1 / 2) := by
  rw [crossScaleSignature_eq ρ hP hQ, cpow_ofReal_pos_eq_exp (div_pos hP hQ),
    voiceScaleCharacter]
  congr 1
  push_cast
  ring

/-- **RÉDUCTEUR INTER-ÉCHELLES, dans les deux sens.**

Pour deux échelles positives DISTINCTES, l'accord des signatures inter-échelles des deux
membres réfléchis ÉQUIVAUT à la ligne critique.

Ce théorème est SEULEMENT le réducteur.  Aucune RH, aucune normalité, aucune fidélité
orientée n'est supposée : son hypothèse reste à produire. -/
theorem crossScaleSignature_reflect_eq_iff_critical
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P ≠ Q) :
    (crossScaleSignature (reflectConjZero ρ) P Q = crossScaleSignature ρ P Q)
      ↔ (ρ : ℂ).re = 1 / 2 := by
  have hpos : (0 : ℝ) < P / Q := div_pos hP hQ
  have hne1 : P / Q ≠ 1 := by
    intro hcon
    exact hPQ (by field_simp at hcon; linarith [hcon])
  constructor
  · intro h
    rw [crossScaleSignature_eq _ hP hQ, crossScaleSignature_eq _ hP hQ] at h
    exact reflectedPair_single_scale_character_eq_forces_critical_line hpos hne1 h
  · intro h
    rw [reflectConjZero_eq_self_iff.mpr h]

/-- **CLASSIFICATION `M` DU RÉDUCTEUR INTER-ÉCHELLES : `GENERIC_Z_VALID`.**

Le contre-modèle hors-ligne de 10DV survit intégralement : la forme fermée
`(P/Q)^(z-1/2)` est définie pour tout `z`, et le réducteur se prouve à l'identique pour un
point arbitraire.  L'amplitude du vrai zéro s'étant annulée dans le quotient, la signature
inter-échelles ne peut PAS être la source terminale. -/
theorem crossScaleSignature_is_generic_z_valid
    (z : ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P ≠ Q)
    (h : voiceScaleCharacter (1 - (starRingEnd ℂ) z) (Real.log (P / Q))
          = voiceScaleCharacter z (Real.log (P / Q))) :
    z.re = 1 / 2 := by
  have hpos : (0 : ℝ) < P / Q := div_pos hP hQ
  have hne1 : P / Q ≠ 1 := by
    intro hcon
    exact hPQ (by field_simp at hcon; linarith [hcon])
  exact generic_single_scale_character_eq_forces_critical z hpos hne1 h

/-- **La provenance zéro s'annule dans la signature inter-échelles** — énoncé explicite,
compilé : le quotient ne dépend plus de `reflectedRowCoeff`. -/
theorem crossScaleSignature_forgets_true_zero_amplitude
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hre : (ρ : ℂ) = (σ : ℂ)) :
    crossScaleSignature ρ P Q = crossScaleSignature σ P Q := by
  rw [crossScaleSignature_eq ρ hP hQ, crossScaleSignature_eq σ hP hQ, hre]

/-! ## §E — ORIENTATION SIGNÉE : réparation de l'ancienne énergie

Tout le matériel est DÉJÀ compilé au dépôt (`Round26B4GrammarSpectralSectors`,
`Round26B4ProjectedAnnularAccumulation`).  On l'assemble ici sous la forme demandée. -/

/-- Le cobord signé de la grammaire : `Δφ_n = φ_{n+1} - φ_n`. -/
def signedGrammarCoboundary (n : ℕ) : ℝ := phiOf (n + 1) - phiOf n

/-- **`I15 + I51 = cross`.** -/
theorem tau15_add_tau51_eq_cross {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      + grammarTransformIndicator Transform6.tau51 n
      = (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) :=
  grammar_tau15_add_tau51_eq_cross hn

/-- **`I15 - I51 = signedCoboundary`.** -/
theorem tau15_sub_tau51_eq_signedCoboundary {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      - grammarTransformIndicator Transform6.tau51 n
      = signedGrammarCoboundary n := by
  rw [signedGrammarCoboundary, phiOf, phiOf]
  exact grammar_tau15_sub_tau51_eq_potential_coboundary hn

/-- **`I15 = (cross + signedCoboundary)/2`.** -/
theorem tau15_eq_half_cross_add_signed {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      = ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) + signedGrammarCoboundary n) / 2 := by
  have h1 := tau15_add_tau51_eq_cross hn
  have h2 := tau15_sub_tau51_eq_signedCoboundary hn
  linarith

/-- **`I51 = (cross - signedCoboundary)/2`.** -/
theorem tau51_eq_half_cross_sub_signed {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      = ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) - signedGrammarCoboundary n) / 2 := by
  have h1 := tau15_add_tau51_eq_cross hn
  have h2 := tau15_sub_tau51_eq_signedCoboundary hn
  linarith

/-- **LE PASSAGE HISTORIQUE `signedCoboundary → signedCoboundary²` EST EXACTEMENT
L'EFFACEMENT DE L'ORIENTATION.**  Le canal `cross` est le carré du cobord signé : il ne
retient que `|Δφ|`, jamais son signe, c'est-à-dire jamais la distinction τ15 / τ51. -/
theorem cross_eq_signedCoboundary_sq {n : ℕ} (hn : 2 ≤ n) :
    (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) = (signedGrammarCoboundary n) ^ 2 := by
  rw [signedGrammarCoboundary]
  exact grammarCross_eq_coboundary_sq hn

/-- **TÉMOIN COMPILÉ SUR DE VRAIS PREMIERS : même `cross` scalaire, orientations OPPOSÉES.**

`n = 3` : `(p 3, p 4) = (7, 11)`, état `1 → 5`, donc `I15 = 1`, `I51 = 0`, `Δφ = +1`.
`n = 2` : `(p 2, p 3) = (5, 7)`, état `5 → 1`, donc `I15 = 0`, `I51 = 1`, `Δφ = -1`.
Les deux positions ont `cross = 1`.  L'ancienne énergie scalaire les confond ; l'orientation
signée les sépare. -/
theorem orientation_witness_same_cross_opposite_orientation :
    (grammarCrossV2 (p 3 % 6) (p 4 % 6) : ℝ) = (grammarCrossV2 (p 2 % 6) (p 3 % 6) : ℝ)
      ∧ signedGrammarCoboundary 3 = 1
      ∧ signedGrammarCoboundary 2 = -1
      ∧ grammarTransformIndicator Transform6.tau15 3 = 1
      ∧ grammarTransformIndicator Transform6.tau51 3 = 0
      ∧ grammarTransformIndicator Transform6.tau15 2 = 0
      ∧ grammarTransformIndicator Transform6.tau51 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [signedGrammarCoboundary, phiOf, grammarTransformIndicator, transformOf,
      grammarCrossV2, grammarPotentialV2, p_two, p_three, p_four]

/-! ## §F — LIFT COMPLEXE DES ORIENTATIONS

On relève τ15 / τ51 sur les VRAIS poids premiers, sans norme et sans carré. -/

/-- Lift complexe de l'orientation `τ15` à la position `n` et à l'échelle `P`. -/
def orientedPrimeComplex15 (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) (P : ℝ) : ℂ :=
  ((grammarTransformIndicator Transform6.tau15 n : ℝ) : ℂ) * rawZeroPrimeSignature ρ P

/-- Lift complexe de l'orientation `τ51` à la position `n` et à l'échelle `P`. -/
def orientedPrimeComplex51 (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) (P : ℝ) : ℂ :=
  ((grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * rawZeroPrimeSignature ρ P

/-- **`oriented15 + oriented51 = complexCross`** — à toute échelle. -/
theorem orientedPrimeComplex_add
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {n : ℕ} (hn : 2 ≤ n) (P : ℝ) :
    orientedPrimeComplex15 ρ n P + orientedPrimeComplex51 ρ n P
      = ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ) * rawZeroPrimeSignature ρ P := by
  rw [orientedPrimeComplex15, orientedPrimeComplex51, ← add_mul, ← Complex.ofReal_add,
    tau15_add_tau51_eq_cross hn]

/-- **`oriented15 - oriented51 = complexSignedCoboundary`** — à toute échelle. -/
theorem orientedPrimeComplex_sub
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {n : ℕ} (hn : 2 ≤ n) (P : ℝ) :
    orientedPrimeComplex15 ρ n P - orientedPrimeComplex51 ρ n P
      = ((signedGrammarCoboundary n : ℝ) : ℂ) * rawZeroPrimeSignature ρ P := by
  rw [orientedPrimeComplex15, orientedPrimeComplex51, ← sub_mul, ← Complex.ofReal_sub,
    tau15_sub_tau51_eq_signedCoboundary hn]

/-- **§N — L'INVERSION τ15 ↔ τ51 AGIT SUR L'INDEX GRAMMATICAL, JAMAIS SUR `ρ`.**

Aux deux positions réelles `n = 3` (état `1→5`) et `n = 2` (état `5→1`), les lifts complexes
s'échangent EXACTEMENT, à `ρ` et à l'échelle `P` inchangés.  La rigidité grammaticale ne
transporte donc rien vers le côté zéro : elle permute des étiquettes premières.

C'est le retest, demandé sur l'objet PORTEUR DE PHASE, du constat scalaire de 10DK. -/
theorem oriented_lift_inversion_acts_on_grammar_only
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (P : ℝ) :
    orientedPrimeComplex15 ρ 3 P = orientedPrimeComplex51 ρ 2 P
      ∧ orientedPrimeComplex51 ρ 3 P = orientedPrimeComplex15 ρ 2 P
      ∧ orientedPrimeComplex15 ρ 3 P = rawZeroPrimeSignature ρ P := by
  obtain ⟨_, _, _, h15_3, h51_3, h15_2, h51_2⟩ :=
    orientation_witness_same_cross_opposite_orientation
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [orientedPrimeComplex15, orientedPrimeComplex51, h15_3, h51_3, h15_2, h51_2]

/-- **§O — RÔLE DE χ3 : `COUPLES`.**  Le lift orienté s'exprime intégralement dans la base
de Walsh `σ_n = grammarPrimeStateChi3 n` : χ3 apparaît dans la SOMME comme dans la
DIFFÉRENCE, et n'est donc jamais silencieusement supprimé. -/
theorem oriented_lift_walsh_expansion
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {n : ℕ} (hn : 2 ≤ n) (P : ℝ) :
    orientedPrimeComplex15 ρ n P + orientedPrimeComplex51 ρ n P
        = (((1 - grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1)) / 2 : ℝ) : ℂ)
            * rawZeroPrimeSignature ρ P
      ∧ orientedPrimeComplex15 ρ n P - orientedPrimeComplex51 ρ n P
        = (((grammarPrimeStateChi3 n - grammarPrimeStateChi3 (n + 1)) / 2 : ℝ) : ℂ)
            * rawZeroPrimeSignature ρ P := by
  refine ⟨?_, ?_⟩
  · rw [orientedPrimeComplex_add ρ hn P, grammarCross_eq_walsh hn]
  · rw [orientedPrimeComplex_sub ρ hn P, signedGrammarCoboundary,
      phiOf_coboundary_eq_walsh]

/-! ## §H — PRIORITÉ 3 : le GRAM HERMITIEN COMPLET

On abandonne `Σ |v_τ|²` au profit de `H_{τσ} = v_τ · conj(v_σ)`, avec les DEUX
polarisations. Les tests `±i` sont obligatoires et sont ici compilés. -/

/-- Le coefficient de Gram hermitien d'une paire orientée. -/
def hermitianGram (v w : ℂ) : ℂ := v * (starRingEnd ℂ) w

/-- **POLARISATION RÉELLE.**  `Re H = (‖v+w‖² - ‖v-w‖²)/4`. -/
theorem hermitianGram_re_polarization (v w : ℂ) :
    (hermitianGram v w).re = (‖v + w‖ ^ 2 - ‖v - w‖ ^ 2) / 4 := by
  simp only [hermitianGram, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **POLARISATION IMAGINAIRE — LE TEST `±i`, OBLIGATOIRE.**
`Im H = (‖v + i·w‖² - ‖v - i·w‖²)/4`. -/
theorem hermitianGram_im_polarization (v w : ℂ) :
    (hermitianGram v w).im
      = (‖v + Complex.I * w‖ ^ 2 - ‖v - Complex.I * w‖ ^ 2) / 4 := by
  simp only [hermitianGram, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **PERTE EXACTE DE L'ANCIENNE ÉNERGIE SCALAIRE, TÉMOIN COMPILÉ.**

Les deux paires `(1, 1)` et `(1, -1)` ont exactement la même énergie scalaire
`‖v15‖² + ‖v51‖² = 2`, mais des Gram hermitiens OPPOSÉS.  `Σ |v_τ|²` ne détermine donc pas
`H_{15,51}` : l'ancienne énergie perd strictement de l'information. -/
theorem old_scalar_energy_does_not_determine_hermitian_gram :
    ‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2
      ∧ hermitianGram (1 : ℂ) (1 : ℂ) ≠ hermitianGram (1 : ℂ) (-1 : ℂ) := by
  refine ⟨by norm_num, ?_⟩
  simp [hermitianGram]
  norm_num

/-! ## §I — GRAM INTER-ÉCHELLES D'UN VRAI ZÉRO

Le premier objet de ce dépôt qui retient SIMULTANÉMENT `beta`, `gamma` ET la provenance
zéro : contrairement à `crossScaleSignature`, l'amplitude ne s'annule PAS. -/

/-- **Le Gram hermitien inter-échelles du vrai zéro `ρ`.** -/
def rawHermitian (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (P Q : ℝ) : ℂ :=
  hermitianGram (rawZeroPrimeSignature ρ P) (rawZeroPrimeSignature ρ Q)

/-- **FORME FERMÉE EXACTE.**

```text
rawHermitian ρ P Q
  = ‖C(ρ)‖²  ·  e^{(β-1/2)(log P + log Q)}  ·  e^{i γ (log P - log Q)}
```

Classification des trois facteurs : `‖C(ρ)‖²` porte la PROVENANCE ZÉRO (multiplicité
analytique) ; le module porte `beta` via `log(PQ)` ; la phase porte `gamma` via `log(P/Q)`.
Aucun des trois ne s'annule. -/
theorem rawHermitian_eq
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    rawHermitian ρ P Q
      = ((Complex.normSq (reflectedRowCoeff ρ) : ℝ) : ℂ)
          * Complex.exp (((((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q) : ℝ) : ℂ))
          * Complex.exp (((((ρ : ℂ).im * (Real.log P - Real.log Q) : ℝ) : ℂ)) * Complex.I) := by
  rw [rawHermitian, hermitianGram, rawZeroPrimeSignature_eq_coeff_mul_character ρ hP,
    rawZeroPrimeSignature_eq_coeff_mul_character ρ hQ, map_mul, voiceScaleCharacter,
    voiceScaleCharacter, ← Complex.exp_conj]
  rw [show reflectedRowCoeff ρ * Complex.exp (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ))
        * ((Real.log P : ℝ) : ℂ))
      * ((starRingEnd ℂ) (reflectedRowCoeff ρ)
          * Complex.exp ((starRingEnd ℂ) (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ))
              * ((Real.log Q : ℝ) : ℂ))))
      = (reflectedRowCoeff ρ * (starRingEnd ℂ) (reflectedRowCoeff ρ))
          * (Complex.exp (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ)) * ((Real.log P : ℝ) : ℂ))
             * Complex.exp ((starRingEnd ℂ) (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ))
                 * ((Real.log Q : ℝ) : ℂ)))) by ring,
    Complex.mul_conj, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- **`RAW_HERMITIAN_RETAINS_BETA`** — le module lit exactement `β - 1/2` à travers
`log(PQ)`, pondéré par la provenance zéro. -/
theorem norm_rawHermitian
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ‖rawHermitian ρ P Q‖
      = Complex.normSq (reflectedRowCoeff ρ)
          * Real.exp (((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q)) := by
  rw [rawHermitian_eq ρ hP hQ, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
  simp

/-- **`RAW_HERMITIAN_RETAINS_GAMMA`** — la phase lit exactement `γ` à travers `log(P/Q)`, et
elle est NON TRIVIALE dès que les deux échelles diffèrent et que la hauteur est non nulle. -/
theorem rawHermitian_phase_carries_gamma
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    rawHermitian ρ P Q
      = ((‖rawHermitian ρ P Q‖ : ℝ) : ℂ)
          * Complex.exp (((((ρ : ℂ).im * (Real.log P - Real.log Q) : ℝ) : ℂ)) * Complex.I) := by
  rw [norm_rawHermitian ρ hP hQ, rawHermitian_eq ρ hP hQ]
  push_cast
  ring

/-- **`RAW_HERMITIAN_TRUE_ZERO_ONLY`** — la provenance zéro NE s'annule PAS : le module du
Gram inter-échelles est proportionnel à `‖C(ρ)‖²`, construit sur la multiplicité analytique.
C'est la différence structurelle exacte avec `crossScaleSignature`. -/
theorem rawHermitian_retains_true_zero_provenance
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ‖rawHermitian ρ P Q‖
        / Real.exp (((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q))
      = Complex.normSq (reflectedRowCoeff ρ)
      ∧ 0 < Complex.normSq (reflectedRowCoeff ρ) := by
  refine ⟨?_, Complex.normSq_pos.mpr (reflectedRowCoeff_ne_zero ρ)⟩
  rw [norm_rawHermitian ρ hP hQ, mul_div_assoc, div_self (Real.exp_ne_zero _), mul_one]

/-- **LE NOUVEAU RÉDUCTEUR DE CE TOUR — INSENSIBLE À L'AMPLITUDE INCONNUE.**

Si le Gram inter-échelles du membre et celui de son réfléchi coïncident sur DEUX produits
d'échelles `log P + log Q ≠ log P' + log Q'`, alors `Re ρ = 1/2`.

Point crucial : le rapport d'amplitudes `‖C(reflect ρ)‖² / ‖C(ρ)‖²` est INCONNU et n'a pas
besoin d'être connu — il est le même dans les deux équations et s'élimine.  C'est
strictement plus faible comme hypothèse que l'accord des caractères nus, qui exigeait déjà
l'égalité des amplitudes.

Aucune RH, aucune normalité, aucune fidélité orientée n'est supposée. -/
theorem rawHermitian_reflect_eq_two_products_forces_critical
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q P' Q' : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hP' : 0 < P') (hQ' : 0 < Q')
    (hL : Real.log P + Real.log Q ≠ Real.log P' + Real.log Q')
    (h1 : ‖rawHermitian (reflectConjZero ρ) P Q‖ = ‖rawHermitian ρ P Q‖)
    (h2 : ‖rawHermitian (reflectConjZero ρ) P' Q'‖ = ‖rawHermitian ρ P' Q'‖) :
    (ρ : ℂ).re = 1 / 2 := by
  have hApos : (0 : ℝ) < Complex.normSq (reflectedRowCoeff ρ) :=
    Complex.normSq_pos.mpr (reflectedRowCoeff_ne_zero ρ)
  -- normalisation : sur le réfléchi, `re - 1/2 = -(ρ.re - 1/2)`
  have hrefl : ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re - 1 / 2
      = -((ρ : ℂ).re - 1 / 2) := by rw [reflectConjZero_re]; ring
  have key : ∀ x y : ℝ, 0 < x → 0 < y →
      ‖rawHermitian (reflectConjZero ρ) x y‖ = ‖rawHermitian ρ x y‖ →
      Complex.normSq (reflectedRowCoeff (reflectConjZero ρ))
        = Complex.normSq (reflectedRowCoeff ρ)
            * Real.exp (2 * ((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y)) := by
    intro x y hx hy h
    rw [norm_rawHermitian _ hx hy, norm_rawHermitian _ hx hy, hrefl] at h
    have hmul := congrArg
      (fun r : ℝ => r * Real.exp (((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y))) h
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y)
          + ((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y) = 0 by ring,
      Real.exp_zero, mul_one,
      show ((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y)
            + ((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y)
          = 2 * ((ρ : ℂ).re - 1 / 2) * (Real.log x + Real.log y) by ring] at hmul
    exact hmul
  have e1 := key P Q hP hQ h1
  have e2 := key P' Q' hP' hQ' h2
  have hexp : Real.exp (2 * ((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q))
      = Real.exp (2 * ((ρ : ℂ).re - 1 / 2) * (Real.log P' + Real.log Q')) :=
    mul_left_cancel₀ hApos.ne' (e1.symm.trans e2)
  have hlin : 2 * ((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q)
      = 2 * ((ρ : ℂ).re - 1 / 2) * (Real.log P' + Real.log Q') :=
    Real.exp_eq_exp.mp hexp
  rcases mul_eq_zero.mp (by linarith [hlin] :
      (2 * ((ρ : ℂ).re - 1 / 2))
        * ((Real.log P + Real.log Q) - (Real.log P' + Real.log Q')) = 0) with h | h
  · linarith
  · exact absurd (by linarith [h] : Real.log P + Real.log Q
      = Real.log P' + Real.log Q') hL

/-! ## §L — TEST DE SUPPRESSION DU VIEUX CONTRE-MODÈLE SECTORIEL `(c+t, -t, 0, 0)` -/

/-- Le vieux témoin sectoriel : `(τ11, τ15, τ51, τ55) ↦ (c+t, -t, 0, 0)`. -/
def spreadWitness (c t : ℝ) : Transform6 → ℝ
  | Transform6.tau11 => c + t
  | Transform6.tau15 => -t
  | Transform6.tau51 => 0
  | Transform6.tau55 => 0

/-- **COUCHE L0 — résidu global.**  La somme vaut `c` pour TOUT `t` : le témoin survit. -/
theorem spreadWitness_L0_global_residue_free (c t : ℝ) :
    spreadWitness c t Transform6.tau11 + spreadWitness c t Transform6.tau15
      + spreadWitness c t Transform6.tau51 + spreadWitness c t Transform6.tau55 = c := by
  simp [spreadWitness]

/-- **COUCHE L1 — énergie scalaire.**  Le témoin SURVIT encore : deux valeurs distinctes de
`t` donnent exactement la même énergie scalaire (`t` et `-c-t`), donc l'énergie ne détermine
pas `t`.  C'est la perte historique. -/
theorem spreadWitness_L1_scalar_energy_free (c t : ℝ) :
    (spreadWitness c t Transform6.tau11) ^ 2 + (spreadWitness c t Transform6.tau15) ^ 2
      = (spreadWitness c (-c - t) Transform6.tau11) ^ 2
        + (spreadWitness c (-c - t) Transform6.tau15) ^ 2 := by
  simp [spreadWitness]; ring

/-- Les deux paramètres du témoin L1 sont bien DISTINCTS dès que `c + 2t ≠ 0`. -/
theorem spreadWitness_L1_two_distinct_parameters {c t : ℝ} (h : c + 2 * t ≠ 0) :
    t ≠ -c - t := by
  intro hcon; apply h; linarith

/-- **COUCHE L2 — orientation signée : PREMIÈRE COUCHE QUI TUE LE TÉMOIN.**

La coordonnée orientée `v15 - v51` lit `-t` directement : deux valeurs distinctes de `t`
donnent des orientations signées distinctes.  `t` cesse donc d'être libre dès L2, avant le
Gram hermitien (L3), avant les deux échelles (L4) et avant toute couche de provenance. -/
theorem spreadWitness_L2_signed_orientation_pins_t (c t t' : ℝ)
    (h : spreadWitness c t Transform6.tau15 - spreadWitness c t Transform6.tau51
        = spreadWitness c t' Transform6.tau15 - spreadWitness c t' Transform6.tau51) :
    t = t' := by
  simp [spreadWitness] at h
  linarith

/-- **PORTÉE EXACTE DE L2 — ce que la couche tueuse ne donne PAS.**

L2 fixe une liberté du côté PREMIER (le paramètre `t` du témoin sectoriel).  Elle ne touche
en rien la liberté du côté ZÉRO : le contre-modèle hors-ligne de 10DV
(`offline_deformation_survives_all_floor_relations`) reste intact, car aucune des relations
de tour complexes ne mentionne `t`.

Autrement dit : tuer `(c+t, -t, 0, 0)` ne produit pas `orientedFidelitySurface`. -/
theorem killing_spread_witness_does_not_constrain_the_zero_side (d γ : ℝ) (hd : d ≠ 0) :
    ∃ z : ℂ, z.re = 1 / 2 + d ∧ z.re ≠ 1 / 2 ∧
      ∀ (P : ℝ), 0 < P → ∀ m : ℕ, 0 < m →
        floorTowerPrimitive z m ((m : ℝ) * Real.log P) = towerCharacter P z := by
  refine ⟨⟨1 / 2 + d, γ⟩, rfl, ?_, ?_⟩
  · simp only []
    intro hcon
    exact hd (by linarith [hcon])
  · intro P hP m hm
    exact floorTowerPrimitive_at_primePower hP _ hm

/-! ## §M — CLASSIFICATION `GENERIC_Z` VS `TRUE_ZERO_ONLY` : le bilan compilé du tour -/

/-- **BILAN EXACT DE 10DW.**

1. la signature brute est `TRUE_ZERO_ONLY` (facteur d'amplitude non nul) ;
2. la signature INTER-ÉCHELLES est `GENERIC_Z_VALID` : l'amplitude s'y annule ;
3. le Gram hermitien inter-échelles est `TRUE_ZERO_ONLY` : l'amplitude y SURVIT ;
4. le réducteur inter-échelles est un `↔`, donc pas une source ;
5. le côté zéro reste libre hors ligne pour toutes les relations de tour. -/
theorem tour10DW_exact_diagnosis
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P ≠ Q) :
    rawZeroPrimeSignature ρ P ≠ 0
      ∧ crossScaleSignature ρ P Q = voiceScaleCharacter (ρ : ℂ) (Real.log (P / Q))
      ∧ 0 < Complex.normSq (reflectedRowCoeff ρ)
      ∧ ‖rawHermitian ρ P Q‖
          = Complex.normSq (reflectedRowCoeff ρ)
              * Real.exp (((ρ : ℂ).re - 1 / 2) * (Real.log P + Real.log Q))
      ∧ ((crossScaleSignature (reflectConjZero ρ) P Q = crossScaleSignature ρ P Q)
          ↔ (ρ : ℂ).re = 1 / 2) := by
  exact ⟨rawZeroPrimeSignature_ne_zero ρ hP, crossScaleSignature_eq ρ hP hQ,
    Complex.normSq_pos.mpr (reflectedRowCoeff_ne_zero ρ), norm_rawHermitian ρ hP hQ,
    crossScaleSignature_reflect_eq_iff_critical ρ hP hQ hPQ⟩

/-! ## §T — CRITÈRE DE SUCCÈS : NON ATTEINT

`orientedFidelity_unconditional` n'est PAS prouvé dans ce fichier.  Aucun habitant de
`GrammarTowerZeroFidelityObject` n'est construit.  `RH_FOUND = false`. -/

end RhGap

#check @RhGap.rawZeroPrimeSignature
#check @RhGap.rawZeroPrimeSignature_floor_independent
#check @RhGap.character_agreement_at_one_prime_reflect_forces_critical
#check @RhGap.crossScaleSignature_eq
#check @RhGap.crossScaleSignature_reflect_eq_iff_critical
#check @RhGap.crossScaleSignature_is_generic_z_valid
#check @RhGap.tau15_add_tau51_eq_cross
#check @RhGap.tau15_sub_tau51_eq_signedCoboundary
#check @RhGap.cross_eq_signedCoboundary_sq
#check @RhGap.orientation_witness_same_cross_opposite_orientation
#check @RhGap.orientedPrimeComplex_add
#check @RhGap.orientedPrimeComplex_sub
#check @RhGap.hermitianGram_re_polarization
#check @RhGap.hermitianGram_im_polarization
#check @RhGap.old_scalar_energy_does_not_determine_hermitian_gram
#check @RhGap.rawHermitian_eq
#check @RhGap.norm_rawHermitian
#check @RhGap.rawHermitian_retains_true_zero_provenance
#check @RhGap.rawHermitian_reflect_eq_two_products_forces_critical
#check @RhGap.spreadWitness_L2_signed_orientation_pins_t
#check @RhGap.killing_spread_witness_does_not_constrain_the_zero_side
#check @RhGap.tour10DW_exact_diagnosis

#print axioms RhGap.rawHermitian_reflect_eq_two_products_forces_critical
#print axioms RhGap.crossScaleSignature_reflect_eq_iff_critical
#print axioms RhGap.tour10DW_exact_diagnosis
