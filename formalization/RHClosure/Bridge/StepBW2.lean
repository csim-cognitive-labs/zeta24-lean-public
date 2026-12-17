import Bridge.StepN
import Bridge.StepH
import Bridge.StepA
import Bridge.StepB
import Bridge.StepAQ
import Bridge.StepAD
import RHV6Fresh.Terminal.RawSpectralChannel
import RHV6Fresh.Terminal.RawMeetingRemainder
import RHV6Fresh.Terminal.BreakMechanismOnLine
import RHV6Fresh.Terminal.BoundaryContactReading
import RHV6Fresh.Terminal.CollectiveContactAccumulation
import RHV6Fresh.Terminal.FirstGainPremise

/-!
# E522 BW2 : test d'intégration de la limite au raccord, SANS la contrainte

Types identiques au pré-enregistrement E522 §1 (espace de noms `RHClosure.BW2`).
Aucun théorème de ce fichier n'appelle la preuve externe ni les plafonds ni l'exclusion du porteur (liste vérifiée par
`assert_avoids` en fin de fichier) ; la Tour `K` est une hypothèse active.
Rien ici ne démontre la limite au raccord : les énoncés manquants sont des définitions nommées NON supposées.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure.BW2

/-- Moitié S : somme sur les premiers, au premier partagé. -/
def JunctionLimitS (K : RHV6Fresh.OffCarrier) (a : ℝ) : Prop :=
  ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ a * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- Moitié O : somme des autres termes, au premier partagé. -/
def JunctionLimitO (K : RHV6Fresh.OffCarrier) (b : ℝ) : Prop :=
  ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
    b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- Limite quantitative au raccord, constantes liées à la Tour. -/
def JunctionLimit (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ a b : ℝ, a + b < 1 ∧
    ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ a * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift)) ∧
    ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

theorem junctionLimit_iff (K : RHV6Fresh.OffCarrier) :
    JunctionLimit K ↔ ∃ a b : ℝ, a + b < 1 ∧ JunctionLimitS K a ∧ JunctionLimitO K b := Iff.rfl

/-- L'amplitude de la Tour miroir au premier partagé est strictement positive. -/
theorem amplitude_pos (K : RHV6Fresh.OffCarrier) :
    0 < mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) :=
  mul_pos (mirrorWeight_pos K) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_sharedPrime K)) _)

/-- **A.** La limite au raccord produit la contradiction : identité `imposed_contribution_eq`,
norme du terme miroir (`mirror_term_norm_at_sharedPrime`), inégalité triangulaire. Sans la contrainte. -/
theorem junction_contradiction (K : RHV6Fresh.OffCarrier) (h : JunctionLimit K) : False := by
  obtain ⟨a, b, hab, hS, hO⟩ := h
  have hx : 1 < sharedPrime K := one_lt_sharedPrime K
  have hid := RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) hx
  have hn := mirror_term_norm_at_sharedPrime K
  have htri := norm_sub_le (RHV6Fresh.smoothedRemainder (sharedPrime K))
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))
  have hA := amplitude_pos K
  have hid' : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) := hid
  rw [← hid', hn] at htri
  nlinarith

/-- Énoncé manquant n° 1 (NON supposé) : borne arithmétique de la somme sur les premiers au raccord. -/
def MissingArithmeticCeilingAtJunction (K : RHV6Fresh.OffCarrier) (a : ℝ) : Prop := JunctionLimitS K a

/-- Énoncé manquant n° 2 (NON supposé) : borne des autres termes au raccord, sous l'hypothèse OFF. -/
def MissingOthersBoundAtJunction (K : RHV6Fresh.OffCarrier) (b : ℝ) : Prop := JunctionLimitO K b

/-- **D.** Chaîne conditionnelle : les deux énoncés manquants et `a + b < 1` sont des HYPOTHÈSES
explicites ; ce n'est PAS une fermeture. -/
theorem conditional_chain (K : RHV6Fresh.OffCarrier) {a b : ℝ}
    (hS : MissingArithmeticCeilingAtJunction K a) (hO : MissingOthersBoundAtJunction K b)
    (hab : a + b < 1) : False :=
  junction_contradiction K ⟨a, b, hab, hS, hO⟩


/-! ## B. Moitié S : la meilleure borne par l'arithmétique seule -/

section Arith
open RHV6Fresh

/-- Tchebychev : `|ψ(k) − k| ≤ (log 4 + 5) k`. -/
theorem psiRemainder_abs_le_chebyshev (k : ℕ) :
    |psiRemainder k| ≤ (Real.log 4 + 5) * (k : ℝ) := by
  unfold psiRemainder
  rw [massA_eq_psi]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (k : ℝ)) (Nat.cast_nonneg k)
  have h2 : 0 ≤ Chebyshev.psi (k : ℝ) := Chebyshev.psi_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le]; constructor <;> nlinarith

/-- Tchebychev seul : `‖S(M)‖ ≤ c · M` aux entiers `M ≥ 2`, `c` constante absolue. -/
theorem smoothedRemainder_nat_le_linear {M : ℕ} (hM : 2 ≤ M) :
    ‖smoothedRemainder (M : ℝ)‖ ≤ (Real.log 4 + 5 + 1 / 2 + backgroundConstant) * (M : ℝ) := by
  have hC : 0 ≤ Real.log 4 + 5 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have h := norm_smoothedRemainder_nat_le (θ := 1) (C := Real.log 4 + 5) zero_le_one hC
    (fun k _ => by simpa using psiRemainder_abs_le_chebyshev k) hM
  simpa using h

/-- Le premier partagé est un entier `≥ 2`. -/
theorem sharedPrime_eq_nat (K : OffCarrier) : sharedPrime K = ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) := rfl

theorem two_le_sharedPrime_nat (K : OffCarrier) : 2 ≤ fnPrimeAtRank (K.n + 1) :=
  (thm_primeAtRank_isPrime (K.n + 1)).two_le

/-- **B1.** Au premier partagé, `‖S(p)‖ ≤ c · p` (Tchebychev, exposant 1). -/
theorem smoothedRemainder_sharedPrime_le_linear (K : OffCarrier) :
    ‖smoothedRemainder (sharedPrime K)‖ ≤
      (Real.log 4 + 5 + 1 / 2 + backgroundConstant) * sharedPrime K :=
  smoothedRemainder_nat_le_linear (two_le_sharedPrime_nat K)

/-- Forme affine : si `|ψ(k) − k| ≤ ε k + B` pour `k ≥ 1`, alors `‖S(M)‖ ≤ ε M + B + 1/2 + fond`. -/
theorem norm_smoothedRemainder_nat_le_affine {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (h : ∀ k : ℕ, 1 ≤ k → |psiRemainder k| ≤ ε * (k : ℝ) + B) {M : ℕ} (hM : 2 ≤ M) :
    ‖smoothedRemainder (M : ℝ)‖ ≤ ε * (M : ℝ) + B + 1 / 2 + backgroundConstant := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hMpos : (0 : ℝ) < M := by linarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hr0 : psiRemainder 0 = 0 := by simp [psiRemainder, massA]
  have hsum : |∑ k ∈ range M, psiRemainder k| ≤ (ε * (M : ℝ) + B) * M := by
    calc |∑ k ∈ range M, psiRemainder k| ≤ ∑ k ∈ range M, |psiRemainder k| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range M, (ε * (M : ℝ) + B) := by
          refine sum_le_sum fun k hk => ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · rw [hr0, abs_zero]; positivity
          · refine (h k hk1).trans ?_
            have : (k : ℝ) ≤ M := by exact_mod_cast (mem_range.mp hk).le
            nlinarith
      _ = (ε * (M : ℝ) + B) * M := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hS : smoothedVonMangoldtSum (M : ℝ) = ((rawCumulative M / M : ℝ) : ℂ) := by
    have hid := natMul_smoothedVonMangoldtSum_eq M
    push_cast
    rw [← hid, mul_div_cancel_left₀ _ hMc]
  have hrc : rawCumulative M / M - (M : ℝ) / 2 = (∑ k ∈ range M, psiRemainder k) / M - 1 / 2 := by
    rw [sum_psiRemainder]
    field_simp
    ring
  have hmain : |rawCumulative M / M - (M : ℝ) / 2| ≤ (ε * (M : ℝ) + B) + 1 / 2 := by
    rw [hrc]
    have h1 : |(∑ k ∈ range M, psiRemainder k) / M| ≤ ε * (M : ℝ) + B := by
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]; exact hsum
    have h2 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have h3 := abs_sub ((∑ k ∈ range M, psiRemainder k) / M) (1 / 2 : ℝ)
    linarith
  have hBg := norm_background_sub_half_le hM1
  have hdecomp : smoothedRemainder (M : ℝ) =
      ((rawCumulative M / M - (M : ℝ) / 2 : ℝ) : ℂ) -
        (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2) := by
    unfold smoothedRemainder; rw [hS]; push_cast; ring
  rw [hdecomp]
  calc ‖((rawCumulative M / M - (M : ℝ) / 2 : ℝ) : ℂ) -
        (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2)‖
      ≤ ‖((rawCumulative M / M - (M : ℝ) / 2 : ℝ) : ℂ)‖ +
        ‖smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2‖ := norm_sub_le _ _
    _ ≤ ((ε * (M : ℝ) + B) + 1 / 2) + backgroundConstant := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add hmain hBg
    _ = ε * (M : ℝ) + B + 1 / 2 + backgroundConstant := by ring

/-- **B2 (PNT porté).** `‖S(M)‖ = o(M)` le long des entiers : pour tout `ε > 0`, `‖S(M)‖ ≤ ε M`
pour `M` assez grand. Le seuil dépend de `ε` seulement, non de la Tour. -/
theorem smoothedRemainder_nat_littleO {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ‖smoothedRemainder (M : ℝ)‖ ≤ ε * (M : ℝ) := by
  have ht := rawDemand_div_tendsto_zero
  have hev : ∀ᶠ x : ℝ in atTop, |rawDemand x / x| < ε / 2 := by
    have := (Metric.tendsto_nhds.mp ht) (ε / 2) (by linarith)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq, abs_div] using hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  -- pour k ≥ max X 1 : |ψ_k| ≤ (ε/2) k ; en dessous : borné par une constante B
  set N₀ : ℕ := ⌈max X 1⌉₊ with hN₀
  set B : ℝ := ∑ k ∈ range N₀, |psiRemainder k| with hB
  have hB0 : 0 ≤ B := sum_nonneg fun k _ => abs_nonneg _
  have hcase : ∀ k : ℕ, 1 ≤ k → |psiRemainder k| ≤ (ε / 2) * (k : ℝ) + B := by
    intro k hk
    by_cases hkN : N₀ ≤ k
    · have hkX : X ≤ (k : ℝ) := by
        have : max X 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
        have h2 : (N₀ : ℝ) ≤ k := by exact_mod_cast hkN
        exact le_trans (le_max_left _ _) (this.trans h2)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 := hX (k : ℝ) hkX
      rw [rawDemand_nat, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0] at h1
      nlinarith
    · push Not at hkN
      have : |psiRemainder k| ≤ B := by
        rw [hB]
        exact single_le_sum (f := fun k => |psiRemainder k|) (fun _ _ => abs_nonneg _) (mem_range.mpr hkN)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  refine ⟨max 2 (⌈(B + 1 / 2 + backgroundConstant) / (ε / 2)⌉₊), fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMc : (⌈(B + 1 / 2 + backgroundConstant) / (ε / 2)⌉₊ : ℕ) ≤ M := le_trans (le_max_right _ _) hM
  have h := norm_smoothedRemainder_nat_le_affine (by linarith : 0 ≤ ε / 2) hB0 hcase hM2
  have hc : (B + 1 / 2 + backgroundConstant) / (ε / 2) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hMc)
  rw [div_le_iff₀ (by linarith)] at hc
  nlinarith

/-- **B3.** Quantifié sur un premier `p` assez grand : `‖S(p)‖ ≤ ε p` (valable pour toute suite de
premiers qui tend vers l'infini ; pour le premier partagé d'une Tour FIXE, le seuil n'est pas connu). -/
theorem smoothedRemainder_littleO_at_prime {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → ‖smoothedRemainder (p : ℝ)‖ ≤ ε * (p : ℝ) :=
  smoothedRemainder_nat_littleO hε

/-- L'exposant du terme miroir est strictement inférieur à 1 (la Tour est dans la bande ouverte). -/
theorem mirror_exponent_lt_one (K : OffCarrier) : 1 / 2 + K.radialShift < 1 := by
  have := mirrorIndex_re K
  have h2 := (isNontrivialZetaZero_re_mem_Ioo (mirrorIndex K).property).2
  rw [← this]; exact h2

/-- **B4.** Pourquoi la borne `c · p` n'atteint pas `a · w · p^(1/2+δ)` : si `c · p ≤ a w p^e` avec
`c > 0` et `e < 1`, alors `p^(1−e) ≤ a w / c`, c'est-à-dire `p` est majoré par une quantité fixée
par `a, w, c, e` : la comparaison ne peut valoir qu'aux petits premiers, jamais « pour `p` grand ». -/
theorem linear_bound_forces_small_prime {c A p e : ℝ} (hc : 0 < c) (hp : 1 < p)
    (h : c * p ≤ A * p ^ e) : p ^ (1 - e) ≤ A / c := by
  have hp0 : 0 < p := by linarith
  have hpe : 0 < p ^ e := Real.rpow_pos_of_pos hp0 e
  have hsplit : p = p ^ (1 - e) * p ^ e := by
    rw [← Real.rpow_add hp0]; simp
  rw [le_div_iff₀ hc]
  nlinarith [hsplit]

end Arith


/-! ## C. Moitié O : majoration terme à terme, conjugué du miroir, paire réelle -/

section Others
open RHV6Fresh

theorem summable_norm_residueTerm {x : ℝ} (hx : 1 < x) :
    Summable fun σ : ExplicitIndex => ‖nontrivialZeroResidueTerm x σ‖ :=
  (nontrivial_zero_residue_series_summable hx).norm

/-- Les autres termes, rendus par leur norme, sont sommables. -/
theorem summable_norm_others (z : TrueZero) {x : ℝ} (hx : 1 < x) :
    Summable fun σ : ExplicitIndex => ‖if σ = memberIndex z then 0 else nontrivialZeroResidueTerm x σ‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun σ => ?_) (summable_norm_residueTerm hx)
  split_ifs <;> simp

/-- **C1.** Majoration terme à terme par les normes (inégalité triangulaire infinie). -/
theorem norm_othersSum_le_tsum_norm (z : TrueZero) {x : ℝ} (hx : 1 < x) :
    ‖othersSum z x‖ ≤ ∑' σ : ExplicitIndex, (if σ = memberIndex z then 0 else ‖nontrivialZeroResidueTerm x σ‖) := by
  have h := norm_tsum_le_tsum_norm (summable_norm_others z hx)
  have e : ∑' σ : ExplicitIndex, ‖if σ = memberIndex z then 0 else nontrivialZeroResidueTerm x σ‖ =
      ∑' σ : ExplicitIndex, (if σ = memberIndex z then 0 else ‖nontrivialZeroResidueTerm x σ‖) :=
    tsum_congr fun σ => by split_ifs <;> simp
  rw [e] at h
  unfold othersSum
  convert h

/-- Les poids sont sommables. -/
theorem summable_indexWeight : Summable fun σ : ExplicitIndex => indexWeight σ := by
  refine Summable.of_nonneg_of_le (fun σ => indexWeight_nonneg σ) (fun σ => ?_)
    (summable_norm_residueTerm (x := 2) (by norm_num))
  rw [norm_residueTerm_eq σ (by norm_num : (0 : ℝ) < 2)]
  have hre : 0 ≤ (σ : ℂ).re := (isNontrivialZetaZero_re_mem_Ioo σ.property).1.le
  have h1 : (1 : ℝ) ≤ 2 ^ (σ : ℂ).re := Real.one_le_rpow (by norm_num) hre
  have := indexWeight_nonneg σ
  nlinarith

/-- Somme des poids. -/
noncomputable def weightSum : ℝ := ∑' σ : ExplicitIndex, indexWeight σ

/-- **C1b.** Sans placer les zéros sur la ligne (parties réelles seulement dans `]0,1[`) :
`‖O(x)‖ ≤ (Σ poids) · x`, ordre `x^1`. -/
theorem norm_othersSum_le_linear (z : TrueZero) {x : ℝ} (hx : 1 < x) :
    ‖othersSum z x‖ ≤ weightSum * x := by
  refine (norm_othersSum_le_tsum_norm z hx).trans ?_
  have hs : Summable fun σ : ExplicitIndex => indexWeight σ * x := summable_indexWeight.mul_right x
  have hle : ∀ σ : ExplicitIndex,
      (if σ = memberIndex z then 0 else ‖nontrivialZeroResidueTerm x σ‖) ≤ indexWeight σ * x := by
    intro σ
    have hx0 : 0 < x := by linarith
    split_ifs
    · exact mul_nonneg (indexWeight_nonneg σ) hx0.le
    · rw [norm_residueTerm_eq σ hx0]
      refine mul_le_mul_of_nonneg_left ?_ (indexWeight_nonneg σ)
      calc x ^ (σ : ℂ).re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (explicitIndex_re_le_one σ)
        _ = x := Real.rpow_one x
  have hsum1 : Summable fun σ : ExplicitIndex =>
      (if σ = memberIndex z then 0 else ‖nontrivialZeroResidueTerm x σ‖) := by
    refine (summable_norm_others z hx).congr fun σ => ?_
    split_ifs <;> simp
  calc ∑' σ : ExplicitIndex, (if σ = memberIndex z then 0 else ‖nontrivialZeroResidueTerm x σ‖)
      ≤ ∑' σ : ExplicitIndex, indexWeight σ * x := hsum1.tsum_le_tsum hle hs
    _ = weightSum * x := by unfold weightSum; rw [tsum_mul_right]

/-- Le zéro conjugué du miroir. -/
noncomputable def mirrorConjIndex (K : OffCarrier) : ExplicitIndex := conjIndex (mirrorMember K.zero)

theorem mirrorConjIndex_ne_mirrorIndex (K : OffCarrier) : mirrorConjIndex K ≠ mirrorIndex K :=
  OffCarrier.conjIndex_ne_memberIndex _ _

/-- **C2a.** Le terme de l'indice conjugué du miroir est le conjugué du terme du miroir. -/
theorem mirrorConj_term_eq_conj (K : OffCarrier) {x : ℝ} (hx : 0 < x) :
    nontrivialZeroResidueTerm x (mirrorConjIndex K) = (starRingEnd ℂ) (nontrivialZeroResidueTerm x (mirrorIndex K)) :=
  residueTerm_conjIndex (mirrorMember K.zero) hx

/-- **C2b.** Même norme : `w · x^(1/2+δ)`. -/
theorem mirrorConj_term_norm (K : OffCarrier) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (mirrorConjIndex K)‖ = mirrorWeight K * x ^ (1 / 2 + K.radialShift) := by
  rw [mirrorConj_term_eq_conj K hx, Complex.norm_conj]
  exact mirror_term_norm K hx

/-- **C2c.** Le majorant terme à terme des autres termes contient le conjugué du miroir : il vaut au moins
l'amplitude `w · x^(1/2+δ)`. -/
theorem tsum_norm_others_ge_amplitude (K : OffCarrier) {x : ℝ} (hx : 1 < x) :
    mirrorWeight K * x ^ (1 / 2 + K.radialShift) ≤
      ∑' σ : ExplicitIndex, (if σ = memberIndex (mirrorMember K.zero) then 0 else ‖nontrivialZeroResidueTerm x σ‖) := by
  have hs : Summable fun σ : ExplicitIndex =>
      (if σ = memberIndex (mirrorMember K.zero) then 0 else ‖nontrivialZeroResidueTerm x σ‖) :=
    (summable_norm_others (mirrorMember K.zero) hx).congr fun σ => by split_ifs <;> simp
  have hne : mirrorConjIndex K ≠ memberIndex (mirrorMember K.zero) := mirrorConjIndex_ne_mirrorIndex K
  have h := hs.le_tsum (mirrorConjIndex K) (fun j _ => by split_ifs <;> simp [norm_nonneg])
  simp only [hne, ↓reduceIte] at h
  rw [mirrorConj_term_norm K (by linarith)] at h
  exact h

/-- **C2d. Ce que cela interdit.** Aucune majoration de `‖O(p)‖` par la somme des normes des autres termes
ne peut donner `b < 1` : le majorant vaut au moins `1 · w · p^(1/2+δ)`. -/
theorem no_norm_majorant_below_amplitude (K : OffCarrier) {b : ℝ} (hb : b < 1) :
    ¬ (∑' σ : ExplicitIndex, (if σ = memberIndex (mirrorMember K.zero) then 0 else
        ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))) := by
  intro h
  have h1 := tsum_norm_others_ge_amplitude K (one_lt_sharedPrime K)
  have hA := amplitude_pos K
  nlinarith

/-! ### C3. La paire réelle et la dernière lecture de la Tour -/

/-- **C3a.** `terme(miroir) + terme(conjugué) = 2 · partie réelle` (nombre réel). -/
theorem pair_term_eq_two_re (K : OffCarrier) {x : ℝ} (hx : 0 < x) :
    nontrivialZeroResidueTerm x (mirrorIndex K) + nontrivialZeroResidueTerm x (mirrorConjIndex K) =
      ((2 * (nontrivialZeroResidueTerm x (mirrorIndex K)).re : ℝ) : ℂ) := by
  rw [mirrorConj_term_eq_conj K hx, Complex.add_conj]

/-- **Lemme de liaison (compilé, obtenu par composition).** La partie réelle du terme lissé d'un indice,
par la valeur réelle de sa Tour au dernier contact avant `x`, la croissance depuis ce contact et le retard
d'angle `(β+1)cos(π f) + T sin(π f)` (f = fraction de cellule). Composition de
`integratedTowerTerm_eq_residue` (rfl) et `integratedTower_re_from_lastContact`. Aucun fichier du corpus ne
contient les deux noms `nontrivialZeroResidueTerm` et `contactRealValue` ; ce lemme est la liaison. -/
theorem residueTerm_re_from_lastContact (σ : ExplicitIndex) (hβ : 0 < (σ : ℂ).re) (hT : 0 < (σ : ℂ).im)
    {x : ℝ} (hx : 0 < x) :
    (nontrivialZeroResidueTerm x σ).re =
      -(zetaZeroMultiplicity (σ : ℂ) : ℝ) *
        (contactRealValue (σ : ℂ).re (σ : ℂ).im (lastContactBefore (σ : ℂ).re (σ : ℂ).im x) *
          (x / contactAt (σ : ℂ).re (σ : ℂ).im (lastContactBefore (σ : ℂ).re (σ : ℂ).im x)) ^ (σ : ℂ).re *
          (((σ : ℂ).re + 1) * Real.cos (Real.pi * cellFraction (σ : ℂ).re (σ : ℂ).im x) +
            (σ : ℂ).im * Real.sin (Real.pi * cellFraction (σ : ℂ).re (σ : ℂ).im x)) /
          Complex.normSq ((⟨(σ : ℂ).re, (σ : ℂ).im⟩ : ℂ) + 1)) := by
  have h1 : nontrivialZeroResidueTerm x σ = -(zetaZeroMultiplicity (σ : ℂ) : ℂ) * integratedTower (σ : ℂ) x :=
    (integratedTowerTerm_eq_residue σ x).symm
  have h2 : (σ : ℂ) = (⟨(σ : ℂ).re, (σ : ℂ).im⟩ : ℂ) := Complex.ext rfl rfl
  rw [h1, Complex.mul_re]
  have h3 := integratedTower_re_from_lastContact hβ hT hx
  rw [← h2] at h3
  simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im, neg_zero, zero_mul, sub_zero]
  rw [h3]


/-- Forme en phase : `Re terme(σ)(x) = −poids · x^β · cos(T log x − θ)`, `θ = arg ρ + arg(ρ+1)`. -/
theorem residueTerm_re_eq_cos (σ : ExplicitIndex) {x : ℝ} (hx : 0 < x) :
    (nontrivialZeroResidueTerm x σ).re =
      -(indexWeight σ) * x ^ (σ : ℂ).re * Real.cos ((σ : ℂ).im * Real.log x - smoothingPhase (σ : ℂ)) := by
  rw [residueTerm_joint σ hx]
  unfold jointTerm
  have h : -((zetaZeroMultiplicity (σ : ℂ) : ℝ) : ℂ) *
        ((x ^ (σ : ℂ).re / (‖(σ : ℂ)‖ * ‖(σ : ℂ) + 1‖) : ℝ) : ℂ) *
        Complex.exp ((((σ : ℂ).im * Real.log x - smoothingPhase (σ : ℂ) : ℝ) : ℂ) * Complex.I) =
      ((-((zetaZeroMultiplicity (σ : ℂ) : ℝ) * (x ^ (σ : ℂ).re / (‖(σ : ℂ)‖ * ‖(σ : ℂ) + 1‖))) : ℝ) : ℂ) *
        Complex.exp ((((σ : ℂ).im * Real.log x - smoothingPhase (σ : ℂ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  unfold indexWeight
  ring

/-- **C3b.** Valeur exacte de la paire réelle au point `x > 0` :
`terme(miroir)(x) + terme(conjugué)(x) = −2 · w_σ · x^β · cos(T log x − θ)`, `β = 1/2 + δ`
pour le miroir ; dépend de la phase `T log x`, donc de la fraction de cellule au point. -/
theorem pair_value_exact (K : OffCarrier) {x : ℝ} (hx : 0 < x) :
    nontrivialZeroResidueTerm x (mirrorIndex K) + nontrivialZeroResidueTerm x (mirrorConjIndex K) =
      ((-2 * mirrorWeight K * x ^ (1 / 2 + K.radialShift) *
        Real.cos (((mirrorIndex K : ExplicitIndex) : ℂ).im * Real.log x -
          smoothingPhase ((mirrorIndex K : ExplicitIndex) : ℂ)) : ℝ) : ℂ) := by
  rw [pair_term_eq_two_re K hx, residueTerm_re_eq_cos _ hx, mirrorIndex_re]
  unfold mirrorWeight
  push_cast
  ring_nf

theorem mirror_im_pos (K : OffCarrier) : 0 < ((mirrorIndex K : ExplicitIndex) : ℂ).im := by
  have : ((mirrorIndex K : ExplicitIndex) : ℂ).im = rZeroHeight (mirrorMember K.zero).1 := zeroPoint_im _
  rw [this]; exact (mirrorMember K.zero).2

/-- **C3c.** La paire au premier partagé lue par la dernière lecture de la Tour (dernier contact avant `p`,
fraction de cellule en `p`), avec `β = 1/2 + δ`, `T` la hauteur du miroir : `2 · Re terme(miroir)(p)`
est le produit de `−2 m` par la valeur réelle au dernier contact, la croissance depuis ce contact et le
retard d'angle. Valeur exacte ; elle ne borne pas `O(p)` (la paire n'est qu'une partie de `O(p)`). -/
theorem pair_at_sharedPrime_from_lastContact (K : OffCarrier) :
    (nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re =
      -(zetaZeroMultiplicity ((mirrorIndex K : ExplicitIndex) : ℂ) : ℝ) *
        (contactRealValue (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im
            (lastContactBefore (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im (sharedPrime K)) *
          (sharedPrime K / contactAt (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im
            (lastContactBefore (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im (sharedPrime K))) ^
              (1 / 2 + K.radialShift) *
          ((1 / 2 + K.radialShift + 1) *
              Real.cos (Real.pi * cellFraction (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im
                (sharedPrime K)) +
            ((mirrorIndex K : ExplicitIndex) : ℂ).im *
              Real.sin (Real.pi * cellFraction (1 / 2 + K.radialShift) ((mirrorIndex K : ExplicitIndex) : ℂ).im
                (sharedPrime K))) /
          Complex.normSq ((⟨1 / 2 + K.radialShift, ((mirrorIndex K : ExplicitIndex) : ℂ).im⟩ : ℂ) + 1)) := by
  have hβ : 0 < ((mirrorIndex K : ExplicitIndex) : ℂ).re := by
    rw [mirrorIndex_re]; linarith [K.radialShift_pos]
  have h := residueTerm_re_from_lastContact (mirrorIndex K) hβ (mirror_im_pos K)
    (lt_trans zero_lt_one (one_lt_sharedPrime K))
  rw [mirrorIndex_re] at h
  exact h

end Others

end RHClosure.BW2

/-! ## E. Audit : aucune des constantes interdites n'est atteinte -/

assert_avoids RHClosure.BW2.conditional_chain : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.junction_contradiction : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.amplitude_pos : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.psiRemainder_abs_le_chebyshev : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.smoothedRemainder_nat_le_linear : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.smoothedRemainder_sharedPrime_le_linear : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.norm_smoothedRemainder_nat_le_affine : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.smoothedRemainder_nat_littleO : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.smoothedRemainder_littleO_at_prime : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.mirror_exponent_lt_one : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.linear_bound_forces_small_prime : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.norm_othersSum_le_tsum_norm : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.norm_othersSum_le_linear : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.mirrorConj_term_norm : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.tsum_norm_others_ge_amplitude : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.no_norm_majorant_below_amplitude : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.pair_term_eq_two_re : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.residueTerm_re_from_lastContact : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.residueTerm_re_eq_cos : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.pair_value_exact : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.pair_at_sharedPrime_from_lastContact : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line
assert_avoids RHClosure.BW2.summable_indexWeight : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.classCeiling RHClosure.classCeiling_at_meetings RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.explicitIndex_on_line

#print axioms RHClosure.BW2.conditional_chain
#print axioms RHClosure.BW2.junction_contradiction
#print axioms RHClosure.BW2.amplitude_pos
#print axioms RHClosure.BW2.psiRemainder_abs_le_chebyshev
#print axioms RHClosure.BW2.smoothedRemainder_nat_le_linear
#print axioms RHClosure.BW2.smoothedRemainder_sharedPrime_le_linear
#print axioms RHClosure.BW2.norm_smoothedRemainder_nat_le_affine
#print axioms RHClosure.BW2.smoothedRemainder_nat_littleO
#print axioms RHClosure.BW2.smoothedRemainder_littleO_at_prime
#print axioms RHClosure.BW2.mirror_exponent_lt_one
#print axioms RHClosure.BW2.linear_bound_forces_small_prime
#print axioms RHClosure.BW2.norm_othersSum_le_tsum_norm
#print axioms RHClosure.BW2.norm_othersSum_le_linear
#print axioms RHClosure.BW2.mirrorConj_term_norm
#print axioms RHClosure.BW2.tsum_norm_others_ge_amplitude
#print axioms RHClosure.BW2.no_norm_majorant_below_amplitude
#print axioms RHClosure.BW2.pair_term_eq_two_re
#print axioms RHClosure.BW2.residueTerm_re_from_lastContact
#print axioms RHClosure.BW2.residueTerm_re_eq_cos
#print axioms RHClosure.BW2.pair_value_exact
#print axioms RHClosure.BW2.pair_at_sharedPrime_from_lastContact
#print axioms RHClosure.BW2.summable_indexWeight
