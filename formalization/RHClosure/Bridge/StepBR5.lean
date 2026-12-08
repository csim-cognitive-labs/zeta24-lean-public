import Bridge.StepBQ5
import Bridge.StepBQ8

/-!
# E517 (BR5) : les entrées externes restantes de `Data.crude_rows`, par nos preuves

Paquet externe : GRH (Levent Alpöge avec Claude).  Les définitions sont gardées ; les théorèmes sont redémontrés ici
ou listés en fin de fichier.

Étage (a) : nombre de crochets `hookNumber`.  Positivité et majoration `≤ (L^L)^3`, par :
* la formule `⟨p,p⟩ = Σ_d d! (coeff_d p)²` démontrée à partir de la définition de `jet` ;
* un ordre de domination des coefficients `Br5Dom` (`|coeff p| ≤ coeff P`), stable par somme, produit, puissance ;
* le polynôme dominant `br5Hp` (déterminants remplacés par la somme sur les permutations des monômes),
  de degré total `≤ Σ h κ` et de valeur `∏ (h!)^κ` en `1`.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option linter.deprecated false
set_option linter.unusedVariables false


namespace RHClosure
section HookNumber
open MvPolynomial Finset Matrix PolyRep Equiv Fintype

/-- Domination of coefficients: `|coeff d p| ≤ coeff d P` for every exponent `d`. -/
def Br5Dom {σ : Type} (p P : MvPolynomial σ ℤ) : Prop := ∀ d, |p.coeff d| ≤ P.coeff d

theorem br5_dom_zero {σ : Type} (P : MvPolynomial σ ℤ) (hP : Br5Dom P P) : Br5Dom 0 P := by
  intro d; simpa using (abs_nonneg _).trans (hP d)

theorem br5_dom_add {σ : Type} {p q P Q : MvPolynomial σ ℤ} (h : Br5Dom p P) (h' : Br5Dom q Q) :
    Br5Dom (p + q) (P + Q) := by
  intro d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h d) (h' d))

theorem br5_dom_mul {σ : Type} {p q P Q : MvPolynomial σ ℤ} (h : Br5Dom p P) (h' : Br5Dom q Q) :
    Br5Dom (p * q) (P * Q) := by
  intro d
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem br5_dom_one {σ : Type} : Br5Dom (1 : MvPolynomial σ ℤ) 1 := by
  intro d
  rw [coeff_one]; split_ifs <;> simp

theorem br5_dom_pow {σ : Type} {p P : MvPolynomial σ ℤ} (h : Br5Dom p P) (n : ℕ) : Br5Dom (p ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using br5_dom_one
  | succ n ih => rw [pow_succ, pow_succ]; exact br5_dom_mul ih h

theorem br5_dom_prod {σ ι : Type} (s : Finset ι) {f F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, Br5Dom (f i) (F i)) :
    Br5Dom (∏ i ∈ s, f i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using br5_dom_one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact br5_dom_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem br5_dom_sum {σ ι : Type} (s : Finset ι) {f F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, Br5Dom (f i) (F i)) :
    Br5Dom (∑ i ∈ s, f i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d; simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact br5_dom_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem br5_dom_X {σ : Type} (v : σ) : Br5Dom (X v : MvPolynomial σ ℤ) (X v) := by
  intro d
  rw [coeff_X]; split_ifs <;> simp

theorem br5_dom_refl_nonneg {σ : Type} {P : MvPolynomial σ ℤ} (h : Br5Dom P P) (d) : 0 ≤ P.coeff d :=
  (abs_nonneg _).trans (h d)

theorem br5_dom_smul_sign {σ : Type} {Q : MvPolynomial σ ℤ} (hQ : Br5Dom Q Q) (u : ℤˣ) :
    Br5Dom (u • Q) Q := by
  intro d
  rw [coeff_smul, Units.smul_def, smul_eq_mul, abs_mul]
  have : |((u : ℤˣ) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [this, one_mul]; exact hQ d

/-- The permutation-sum polynomial dominating the minor on rows `I`. -/
noncomputable def br5Perm {m : Type} {h : ℕ} (I : Fin h → m) : MvPolynomial (m × ℕ) ℤ :=
  ∑ π : Perm (Fin h), ∏ i : Fin h, X (I (π i), (i : ℕ))

theorem br5_dom_perm_refl {m : Type} {h : ℕ} (I : Fin h → m) : Br5Dom (br5Perm I) (br5Perm I) :=
  br5_dom_sum _ fun π _ => br5_dom_prod _ fun i _ => br5_dom_X _

theorem br5_dom_minor {m : Type} {h : ℕ} (I : Fin h → m) : Br5Dom (minor ℤ I) (br5Perm I) := by
  unfold minor br5Perm
  rw [det_apply]
  refine br5_dom_sum _ fun π _ => ?_
  have hπ : Br5Dom (∏ i : Fin h, (X (I (π i), (i : ℕ)) : MvPolynomial (m × ℕ) ℤ))
      (∏ i : Fin h, (X (I (π i), (i : ℕ)) : MvPolynomial (m × ℕ) ℤ)) :=
    br5_dom_prod _ fun i _ => br5_dom_X _
  exact br5_dom_smul_sign hπ _

theorem br5_jet_monomial {σ : Type} (d : σ →₀ ℕ) (a : ℤ) (F : MvPowerSeries σ ℤ) :
    jet ℤ (monomial d a) F = a * ((d.prod fun _ k => k.factorial : ℕ) * MvPowerSeries.coeff d F) := by
  have h1 : (monomial d a : MvPolynomial σ ℤ) = a • basisMonomials σ ℤ d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, LinearMap.smul_apply]
  unfold jet
  rw [Module.Basis.constr_basis]
  simp only [LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]

theorem br5_fock_self {σ : Type} (p : MvPolynomial σ ℤ) :
    fockPairing ℤ p p = ∑ d ∈ p.support, ((d.prod fun _ k => k.factorial : ℕ) : ℤ) * (p.coeff d) ^ 2 := by
  have hj : ∀ F : MvPowerSeries σ ℤ, jet ℤ p F = ∑ d ∈ p.support, jet ℤ (monomial d (p.coeff d)) F := by
    intro F
    have h2 : jet ℤ p F = jet ℤ (∑ d ∈ p.support, monomial d (p.coeff d)) F := by rw [← p.as_sum]
    rw [h2, map_sum, LinearMap.sum_apply]
  have hs : fockPairing ℤ p p = ∑ d ∈ p.support, jet ℤ (monomial d (p.coeff d))
      (coeToMvPowerSeries.algHom ℤ p) := hj _
  rw [hs]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [br5_jet_monomial]
  have : MvPowerSeries.coeff d (coeToMvPowerSeries.algHom ℤ p) = p.coeff d := by
    simp [coeff_coe]
  rw [this]; ring


theorem br5_eval_minor_castLE {Φ : Type} [Fintype Φ] (N : Φ → ℕ) (τ : Φ) (h : Fin (N τ)) :
    eval (fun x : ((τ : Φ) × Fin (N τ)) × ℕ => if x.1.2.val = x.2 then (1 : ℤ) else 0)
      (minor ℤ (fun i : Fin h => (⟨τ, Fin.castLE h.is_le' i⟩ : (τ : Φ) × Fin (N τ)))) = 1 := by
  unfold minor
  rw [RingHom.map_det]
  have : (eval (fun x : ((τ : Φ) × Fin (N τ)) × ℕ => if x.1.2.val = x.2 then (1 : ℤ) else 0)).mapMatrix
      (of fun (x1 x2 : Fin h) => (X ((⟨τ, Fin.castLE h.is_le' x1⟩ : (τ : Φ) × Fin (N τ)), (x2 : ℕ)) : MvPolynomial (((τ : Φ) × Fin (N τ)) × ℕ) ℤ)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  rw [this, det_one]

theorem br5_highestPoly_ne_zero {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : Φ → ℕ) :
    highestPoly ℤ κ N ≠ 0 := by
  intro h0
  have h1 := congrArg (eval (fun x : ((τ : Φ) × Fin (N τ)) × ℕ => if x.1.2.val = x.2 then (1 : ℤ) else 0)) h0
  rw [map_zero] at h1
  unfold highestPoly at h1
  rw [map_prod] at h1
  have h2 : ∀ τ ∈ (univ : Finset Φ), eval (fun x : ((τ : Φ) × Fin (N τ)) × ℕ => if x.1.2.val = x.2 then (1 : ℤ) else 0)
      (tableauPoly ℤ (Sigma.mk τ) (fun h _ => Fin.castLE h.is_le' : Tableau (Fin (N τ)) (N τ) (κ τ))) = 1 := by
    intro τ _
    unfold tableauPoly
    rw [map_prod]
    refine Finset.prod_eq_one fun h _ => ?_
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => br5_eval_minor_castLE N τ h
  rw [Finset.prod_eq_one h2] at h1
  exact one_ne_zero h1

theorem br5_hookNumber_pos {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} : 0 < hookNumber κ N := by
  have hne := br5_highestPoly_ne_zero κ N
  unfold hookNumber
  rw [br5_fock_self]
  have hnz : (highestPoly ℤ κ N).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  refine Finset.sum_pos (fun d hd => ?_) hnz
  have h1 : (0 : ℤ) < ((d.prod fun _ k => k.factorial : ℕ) : ℤ) := by
    exact_mod_cast Finset.prod_pos (fun a _ => Nat.factorial_pos _)
  have h2 : (0 : ℤ) < ((highestPoly ℤ κ N).coeff d) ^ 2 :=
    by
      have := mem_support_iff.1 hd
      positivity
  exact mul_pos h1 h2


theorem br5_eval_one_eq_sum {σ : Type} (P : MvPolynomial σ ℤ) :
    eval (fun _ => (1 : ℤ)) P = ∑ d ∈ P.support, P.coeff d := by
  rw [eval_eq]; simp

theorem br5_fock_le {σ : Type} {p P : MvPolynomial σ ℤ} (h : Br5Dom p P) (hP : Br5Dom P P) {L : ℕ}
    (hL : P.totalDegree ≤ L) :
    fockPairing ℤ p p ≤ (L.factorial : ℤ) * (eval (fun _ => (1 : ℤ)) P) ^ 2 := by
  rw [br5_fock_self, br5_eval_one_eq_sum]
  have hsubset : p.support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff] at hd ⊢
    intro h0
    have := h d
    rw [h0] at this
    exact hd (abs_nonpos_iff.1 this)
  have hterm : ∀ d ∈ p.support, ((d.prod fun _ k => k.factorial : ℕ) : ℤ) * (p.coeff d) ^ 2 ≤
      (L.factorial : ℤ) * (P.coeff d) ^ 2 := by
    intro d hd
    have h1 : (d.prod fun _ k => k.factorial) ≤ L.factorial := by
      have hdeg : (d.sum fun _ e => e) ≤ L := (le_totalDegree (hsubset hd)).trans hL
      have hdvd : (d.prod fun _ k => k.factorial) ∣ (d.sum fun _ e => e).factorial :=
        Nat.prod_factorial_dvd_factorial_sum d.support d
      exact (Nat.le_of_dvd (Nat.factorial_pos _) hdvd).trans (Nat.factorial_le hdeg)
    have h2 : (p.coeff d) ^ 2 ≤ (P.coeff d) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h d) 2
    have h3 : ((d.prod fun _ k => k.factorial : ℕ) : ℤ) ≤ L.factorial := by exact_mod_cast h1
    exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
  calc ∑ d ∈ p.support, ((d.prod fun _ k => k.factorial : ℕ) : ℤ) * (p.coeff d) ^ 2
      ≤ ∑ d ∈ p.support, (L.factorial : ℤ) * (P.coeff d) ^ 2 := Finset.sum_le_sum hterm
    _ = (L.factorial : ℤ) * ∑ d ∈ p.support, (P.coeff d) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (L.factorial : ℤ) * ∑ d ∈ P.support, (P.coeff d) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset
          fun _ _ _ => sq_nonneg _) (by positivity)
    _ ≤ (L.factorial : ℤ) * (∑ d ∈ P.support, P.coeff d) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun d _ => br5_dom_refl_nonneg hP d

theorem br5_eval_one_perm {m : Type} {h : ℕ} (I : Fin h → m) :
    eval (fun _ => (1 : ℤ)) (br5Perm I) = (h.factorial : ℤ) := by
  unfold br5Perm
  simp [map_sum, map_prod, Fintype.card_perm]

theorem br5_totalDegree_perm {m : Type} {h : ℕ} (I : Fin h → m) : (br5Perm I).totalDegree ≤ h := by
  unfold br5Perm
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  simp [totalDegree_X]

section Hook
variable {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : Φ → ℕ)

/-- The dominating polynomial of `highestPoly`. -/
noncomputable def br5Hp : MvPolynomial (((τ : Φ) × Fin (N τ)) × ℕ) ℤ :=
  ∏ τ : Φ, ∏ h : Fin (N τ), ∏ _j : Fin (κ τ h),
    br5Perm (fun i : Fin h => (⟨τ, Fin.castLE h.is_le' i⟩ : (τ : Φ) × Fin (N τ)))

theorem br5_dom_hp : Br5Dom (highestPoly ℤ κ N) (br5Hp κ N) := by
  unfold highestPoly tableauPoly br5Hp
  exact br5_dom_prod _ fun τ _ => br5_dom_prod _ fun h _ => br5_dom_prod _ fun j _ =>
    br5_dom_minor _

theorem br5_dom_hp_refl : Br5Dom (br5Hp κ N) (br5Hp κ N) :=
  br5_dom_prod _ fun τ _ => br5_dom_prod _ fun h _ => br5_dom_prod _ fun j _ => br5_dom_perm_refl _

theorem br5_eval_hp : eval (fun _ => (1 : ℤ)) (br5Hp κ N) =
    ∏ τ : Φ, ∏ h : Fin (N τ), ((h : ℕ).factorial : ℤ) ^ κ τ h := by
  unfold br5Hp
  simp only [map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, br5_eval_one_perm]

theorem br5_totalDegree_hp : (br5Hp κ N).totalDegree ≤ ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h := by
  unfold br5Hp
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun h => h * κ τ h) (N τ)]
  refine Finset.sum_le_sum fun h _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun j _ => br5_totalDegree_perm _).trans_eq (by simp [mul_comm])

theorem br5_term_le {h k L : ℕ} (hk : h * k ≤ L) : ((h.factorial : ℤ)) ^ k ≤ (L : ℤ) ^ (h * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hhL : h ≤ L := (Nat.le_mul_of_pos_right h hkpos).trans hk
    have h1 : h.factorial ≤ L ^ h := (Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hhL h)
    have h2 : (h.factorial : ℤ) ≤ (L : ℤ) ^ h := by exact_mod_cast h1
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 k

theorem br5_hookNumber_le {L : ℕ} (hL : ∑ τ : Φ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) :
    hookNumber κ N ≤ ((L : ℤ) ^ L) ^ 3 := by
  have hF := br5_fock_le (br5_dom_hp κ N) (br5_dom_hp_refl κ N) ((br5_totalDegree_hp κ N).trans hL)
  rw [br5_eval_hp] at hF
  set T : ℤ := ∏ τ : Φ, ∏ h : Fin (N τ), ((h : ℕ).factorial : ℤ) ^ κ τ h with hT
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun τ _ => Finset.prod_nonneg fun h _ => by positivity
  have hterm : ∀ τ : Φ, ∀ h : Fin (N τ), (h : ℕ) * κ τ h ≤ L := by
    intro τ h
    refine le_trans ?_ hL
    have h1 : (h : ℕ) * κ τ h ≤ ∑ h' ∈ range (N τ), h' * κ τ h' :=
      Finset.single_le_sum (f := fun h' => h' * κ τ h') (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 h.is_lt)
    exact h1.trans (Finset.single_le_sum (f := fun τ' => ∑ h' ∈ range (N τ'), h' * κ τ' h')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ))
  have hTle : T ≤ (L : ℤ) ^ L := by
    have h1 : T ≤ ∏ τ : Φ, ∏ h : Fin (N τ), (L : ℤ) ^ ((h : ℕ) * κ τ h) :=
      Finset.prod_le_prod₀ (fun τ _ => Finset.prod_nonneg fun h _ => by positivity) fun τ _ =>
        Finset.prod_le_prod₀ (fun h _ => by positivity) fun h _ => br5_term_le (hterm τ h)
    refine h1.trans ?_
    simp only [Finset.prod_pow_eq_pow_sum]
    have hS : ∑ τ : Φ, ∑ h : Fin (N τ), (h : ℕ) * κ τ h ≤ L := by
      refine le_trans (le_of_eq ?_) hL
      exact Finset.sum_congr rfl fun τ _ => Fin.sum_univ_eq_sum_range (fun h => h * κ τ h) (N τ)
    rcases Nat.eq_zero_or_pos L with hL0 | hLpos
    · subst hL0
      have : ∑ τ : Φ, ∑ h : Fin (N τ), (h : ℕ) * κ τ h = 0 := Nat.le_zero.1 hS
      simp [this]
    · exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hS
  have hfac : (L.factorial : ℤ) ≤ (L : ℤ) ^ L := by exact_mod_cast Nat.factorial_le_pow L
  have hL0 : (0 : ℤ) ≤ (L : ℤ) ^ L := by positivity
  calc hookNumber κ N ≤ (L.factorial : ℤ) * T ^ 2 := hF
    _ ≤ (L : ℤ) ^ L * ((L : ℤ) ^ L) ^ 2 :=
        mul_le_mul hfac (pow_le_pow_left₀ hT0 hTle 2) (by positivity) hL0
    _ = ((L : ℤ) ^ L) ^ 3 := by ring

end Hook


theorem own_hookNumber_pos {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} : 0 < hookNumber κ N :=
  br5_hookNumber_pos

theorem own_hookNumber_ne_zero {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} : hookNumber κ N ≠ 0 :=
  (br5_hookNumber_pos).ne'

theorem own_hookNumber_le {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}
    (h : ∑ τ, ∑ h ∈ range (N τ), h * κ τ h ≤ L) : hookNumber κ N ≤ ((L : ℤ) ^ L) ^ 3 :=
  br5_hookNumber_le κ N h

end HookNumber

section Levels
open Function Matrix NumberField IsLocalRing Subgroup Kf Gf Ideal Valued algebraMap

theorem own_map_eq_one_of_principalLevel {n S E : Type*} [Fintype n] [CommRing S] [Field E] [NumberField E]
    {a : 𝓞 E} [IsCMField E] {f : ↥(Ô E) →+* S} {k : Gf E n} (hk : k ∈ principalLevel n a)
    (e : f ↑a = 0) : Kf.map n f ⟨k, hk.1⟩ = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Kf.map_apply]
  obtain ⟨y, hy, hyeq⟩ := hk.2 i j
  have h1 : (⟨k.1.1 i j, mem_Kf.1 hk.1 i j⟩ : Ô E) =
      ⟨(1 : Matrix n n (𝔸f E)) i j, mem_Kf.1 (one_mem _) i j⟩ + (a : Ô E) * ⟨y, hy⟩ := by
    refine Subtype.ext ?_
    have := hyeq
    simp only [Matrix.sub_apply] at this
    show k.1.1 i j = (1 : Matrix n n (𝔸f E)) i j + (algebraMap (𝓞 E) (𝔸f E)) a * y
    rw [← this]; ring
  have h2 : (⟨(1 : Matrix n n (𝔸f E)) i j, mem_Kf.1 (one_mem _) i j⟩ : Ô E) =
      (1 : Matrix n n (Ô E)) i j := by
    by_cases hij : i = j
    · subst hij; exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp [Matrix.one_apply_ne hij])
  rw [h1, map_add, map_mul, e, zero_mul, add_zero, h2, Units.val_one]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]
theorem own_algebraMap_resField_eq_zero {E : Type*} [Field E] [NumberField E] (w : FinPlace E) (a : 𝓞 E) (h : a ∈ w.asIdeal) :
    algebraMap (𝓞 E) (ResField w) a = 0 := by
  have h1 : algebraMap (𝓞 E) (ResField w) a = IsLocalRing.residue (LocInt w) (algebraMap (𝓞 E) (LocInt w) a) := rfl
  rw [h1, IsLocalRing.residue_eq_zero_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hv : Valued.v ((algebraMap (𝓞 E) (LocInt w) a : LocInt w) : LocField w) < 1 := by
    have : ((algebraMap (𝓞 E) (LocInt w) a : LocInt w) : LocField w) = ((a : E) : LocField w) := rfl
    rw [this]; erw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem w a).2 h
  have hu1 : Valued.v (((u⁻¹ : (LocInt w)ˣ) : LocInt w) : LocField w) ≤ 1 := ((u⁻¹ : (LocInt w)ˣ) : LocInt w).2
  have hmul : ((algebraMap (𝓞 E) (LocInt w) a : LocInt w) : LocField w) *
      (((u⁻¹ : (LocInt w)ˣ) : LocInt w) : LocField w) = 1 := by
    rw [← hu]
    exact congrArg (fun z : LocInt w => (z : LocField w)) u.mul_inv
  have := congrArg Valued.v hmul
  rw [map_mul, map_one] at this
  exact absurd this (ne_of_lt (mul_lt_of_lt_of_le_one hv hu1 |>.trans_eq' rfl))

theorem br5_principalLevel_le_levelOf {n ι E : Type*} [Fintype n] [Field E] [NumberField E] {a : 𝓞 E} [IsCMField E]
    {w : ι → FinPlace E} {H : Subgroup ((i : ι) → GL n (ResField (w i)))}
    (h : ∀ i, a ∈ (w i).asIdeal) : principalLevel n a ≤ levelOf w H := by
  intro k hk
  refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
  have hone : Kf.reduceFamily w ⟨k, hk.1⟩ = 1 := by
    funext i
    have := own_map_eq_one_of_principalLevel (f := _root_.reduceAt (w i)) hk ?_
    · exact this
    · have h1 : (_root_.reduceAt (w i)) ↑a = algebraMap (𝓞 E) (ResField (w i)) a := rfl
      rw [h1]
      exact own_algebraMap_resField_eq_zero (w i) a (h i)
  show Kf.reduceFamily w ⟨k, hk.1⟩ ∈ H
  rw [hone]; exact one_mem _

theorem own_principalLevel_le_chosenLevel {P : Parameters} {D : Data P} {n : Type} [Fintype n] {a : 𝓞 D.E}
    (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel :=
  br5_principalLevel_le_levelOf fun i => by
    exact Ideal.mem_of_dvd _ h i.2.2.1

end Levels

section GridLevels
open Function Matrix NumberField IsLocalRing Subgroup Kf Gf Ideal Valued algebraMap
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} {D : Data P}

theorem own_endLevel_le_principalLevel (ϑ₁ : D.MFoldTwist) (z : Bool) (b' : ℕ) :
    Data.endLevel ϑ₁ z b' ≤ principalLevel (D.EndIndex z b') Data.gridLevelGen := by
  rintro _ ⟨k, hk, rfl⟩
  have hker : Modulus.reductionK₀ (Data.gridModulus ϑ₁) k ∈
      (GeneralLinearGroup.map (Data.reduceToTriangle ϑ₁ true)).ker := by
    have hk' : Modulus.reductionK₀ (Data.gridModulus ϑ₁) k ∈ Data.nodeLevel ϑ₁ (z, b', D.m) := hk
    unfold Data.nodeLevel at hk'
    split_ifs at hk' with h
    · rw [Subgroup.mem_bot] at hk'; rw [hk']; exact one_mem _
    · exact hk'
  refine ⟨k.2, fun i j => ?_⟩
  have hij := congrArg (fun M : GL (D.EndIndex z b') (𝓞 D.E ⧸ (Data.triangleModulus true ϑ₁).ideal) => M.1 i j) (MonoidHom.mem_ker.1 hker)
  simp only [GeneralLinearGroup.map_apply, Units.val_one] at hij
  set 𝔪1 : Modulus D.E := Data.gridModulus (1 : D.MFoldTwist) with h𝔪1
  have hk1 : (⟨(k.1.1.1 : Matrix _ _ (𝔸f D.E)) i j, mem_Kf.1 k.2 i j⟩ : Ô D.E) = ⟨_, mem_Kf.1 k.2 i j⟩ := rfl
  have hred : 𝔪1.reduction ⟨(k.1.1.1 : Matrix _ _ (𝔸f D.E)) i j, mem_Kf.1 k.2 i j⟩ =
      (1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝓞 D.E ⧸ 𝔪1.ideal)) i j := by
    rw [← hij]
    exact (Modulus.factor_reduction (Data.triangleModulus true ϑ₁) _ _).symm
  have hone : 𝔪1.reduction ⟨(1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝔸f D.E)) i j,
      mem_Kf.1 (one_mem _) i j⟩ = (1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝓞 D.E ⧸ 𝔪1.ideal)) i j := by
    by_cases hij' : i = j
    · subst hij'
      have : (⟨(1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝔸f D.E)) i i, mem_Kf.1 (one_mem _) i i⟩ : Ô D.E) = 1 :=
        Subtype.ext (by simp)
      rw [this, map_one]; simp
    · have : (⟨(1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝔸f D.E)) i j, mem_Kf.1 (one_mem _) i j⟩ : Ô D.E) = 0 :=
        Subtype.ext (by simp [Matrix.one_apply_ne hij'])
      rw [this, map_zero]; simp [Matrix.one_apply_ne hij']
  have hzero : 𝔪1.reduction (⟨(k.1.1.1 : Matrix _ _ (𝔸f D.E)) i j, mem_Kf.1 k.2 i j⟩ -
      ⟨(1 : Matrix (D.EndIndex z b') (D.EndIndex z b') (𝔸f D.E)) i j, mem_Kf.1 (one_mem _) i j⟩) = 0 := by
    rw [map_sub, hred, hone, sub_self]
  rw [Modulus.reduction_eq_zero_iff, h𝔪1, Data.gridModulus_one_ideal, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at hzero
  obtain ⟨y, hy⟩ := hzero
  refine ⟨y.1, y.2, ?_⟩
  have h3 := congrArg Subtype.val hy
  refine Eq.trans (Eq.trans rfl h3.symm) (mul_comm _ _)

end GridLevels

section InnerAt
open Function Matrix NumberField IsLocalRing Subgroup Kf Gf Ideal Valued algebraMap LevelPlaces
set_option synthInstance.maxHeartbeats 200000

section
variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {S : LevelPlaces E} {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : ↥H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)
theorem br5_conj_mul_self (σ : ℂ ≃+* ℂ) {c : ℂ} {N : ℕ} (hN : N ≠ 0) (h : c ^ N = 1) :
    σ⁻¹ ((starRingEnd ℂ) (σ c)) * c = 1 := by
  have h1 : (σ c) ^ N = 1 := by rw [← map_pow, h, map_one]
  have h2 : ‖σ c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hN
  have h3 : (starRingEnd ℂ) (σ c) * σ c = 1 := by
    rw [Complex.conj_mul', h2]; simp
  apply σ.injective
  rw [map_mul, map_one]
  have h4 : σ (σ⁻¹ ((starRingEnd ℂ) (σ c))) = (starRingEnd ℂ) (σ c) := σ.apply_symm_apply _
  rw [h4]
  exact h3

theorem br5_levelForm_eigen (φ : S.LevelForm H χ κ e) (k : levelOf S.placeAt H) (g : Gf E n) :
    (φ.1.1 (g * k) : WeylIndex n (κ) → ℂ) = (χ (levelOf.reduction S.placeAt H k)) • φ.1.1 g := by
  have := congr($(φ.2 k).1 g)
  exact this

theorem br5_gram_conj (σ : ℂ ≃+* ℂ) (u v : WeylIndex n (κ) → ℂ) :
    (toLinearMapₛₗ₂' ℂ ((↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp ↑σ)) (RingHom.id ℂ) weylGramOver) u v =
    σ⁻¹ (gramForm (σ ∘ u) (σ ∘ v)) := by
  simp only [Matrix.toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, map_sum, map_mul, Function.comp_apply, map_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, RingHom.comp_apply, RingHom.id_apply, RingEquiv.symm_apply_apply]
  have h1 : σ⁻¹ (σ (v j)) = v j := σ.symm_apply_apply _
  rw [h1]
  show σ⁻¹ ((starRingEnd ℂ) (σ (u i))) * (v j * _) = σ⁻¹ (star (σ (u i))) * (_ * v j)
  rw [mul_comm (v j)]
  rfl

theorem br5_gram_smul (σ : ℂ ≃+* ℂ) {c : ℂ} {N : ℕ} (hN : N ≠ 0) (hc : c ^ N = 1)
    (u v : WeylIndex n κ → ℂ) :
    σ⁻¹ (gramForm (σ ∘ (c • u)) (σ ∘ (c • v))) = σ⁻¹ (gramForm (σ ∘ u) (σ ∘ v)) := by
  have h1 : σ ∘ (c • u) = (σ c) • (σ ∘ u) := by funext i; simp
  have h2 : σ ∘ (c • v) = (σ c) • (σ ∘ v) := by funext i; simp
  rw [h1, h2, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.smul_apply]
  have h3 : (starRingEnd ℂ) (σ c) * σ c = 1 := by
    have h4 : (σ c) ^ N = 1 := by rw [← map_pow, hc, map_one]
    rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one h4 hN]; simp
  simp only [smul_eq_mul, RingHom.id_apply]
  have h3' : σ c * (starRingEnd ℂ) (σ c) = 1 := by rw [mul_comm]; exact h3
  rw [← mul_assoc, h3', one_mul]

theorem own_innerAt_eq_stdClassSum :
    LevelForm.innerAt σ φ φ' = σ⁻¹ (stdClassSum (levelOf S.placeAt H) fun g =>
      (gramForm (⇑σ ∘ φ.1.1 g)) (⇑σ ∘ φ'.1.1 g)) := by
  have hN : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hroot : ∀ h : H, χ h ^ Nat.card H = 1 := by
    intro h
    rw [← map_pow, pow_card_eq_one', map_one]
  have hstab : ∀ k : levelOf S.placeAt H, ∀ g : Gf E n,
      σ⁻¹ (gramForm (σ ∘ φ.1.1 (g * k)) (σ ∘ φ'.1.1 (g * k))) =
      σ⁻¹ (gramForm (σ ∘ φ.1.1 g) (σ ∘ φ'.1.1 g)) := by
    intro k g
    rw [br5_levelForm_eigen φ k g, br5_levelForm_eigen φ' k g]
    exact br5_gram_smul σ hN (hroot _) _ _
  unfold LevelForm.innerAt; generalize_proofs; dsimp [smoothPairing]
  rw [classIntegral_eq_of_le (pairing_mem_smoothInvariants ‹_› ..).1 ?_ (levelOf_le_Kf (H := H))]
  · simp only [br5_gram_conj]
    have hidx : (((levelOf S.placeAt H).relIndex (Kf E n) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast relIndex_ne_zero_of_isLevel (levelOf S.placeAt H)
    rw [map_classSum (σ.symm : ℂ ≃+* ℂ)]
    have key : ∀ (s : ℂ), (((levelOf S.placeAt H).relIndex (Kf E n) : ℕ) : ℂ) *
        (((((levelOf S.placeAt H).relIndex (Kf E n) : ℕ) : ℚ))⁻¹ • s) = s := by
      intro s
      rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel_left₀ hidx]
    exact (key _).trans rfl
  · intro k hk g
    show (toLinearMapₛₗ₂' ℂ ((↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp ↑σ)) (RingHom.id ℂ) weylGramOver)
      (φ.1.1 (g * k)) (φ'.1.1 (g * k)) =
      (toLinearMapₛₗ₂' ℂ ((↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp ↑σ)) (RingHom.id ℂ) weylGramOver)
      (φ.1.1 g) (φ'.1.1 g)
    rw [br5_gram_conj, br5_gram_conj]
    exact hstab ⟨k, hk⟩ g

end
end InnerAt

section DeltaAndGauge
open Complex HasFiniteType ComplexOrder Finset Function PolyRep Matrix MatrixOrder

section
variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W] {e : Γ
  →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G] [IsTopologicalGroup G]
  [o : Fact (χ =ᶠ[nhds 1] 1)] [H : HasFiniteType e.range K] [i : Fact (Injective e)]

theorem br5_deltaForm_apply (x : G) (v : W) (g : G) :
    ∃ s : Finset Γ, (∀ γ, γ ∈ s ↔ e γ ∈ e.range ∧ x⁻¹ * e γ * g ∈ K) ∧
      #s = (if DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K g then Nat.card (classAut e.range K x) else 0) ∧
      (deltaForm e ρ χ x v).1.1 g = ∑ γ ∈ s, if h : x⁻¹ * e γ * g ∈ K then χ ⟨x⁻¹ * e γ * g, h⟩ • ρ γ⁻¹ v else 0 := by
  refine ⟨Classical.choose (exists_transporter e.range i.1 .rfl K x g), ?_⟩
  obtain ⟨hs1, hs2⟩ := Classical.choose_spec (exists_transporter e.range i.1 .rfl K x g)
  refine ⟨hs1, hs2, ?_⟩
  show (∑ γ ∈ Classical.choose (exists_transporter e.range i.1 .rfl K x g), (if h : x⁻¹ * e γ * g ∈ K then χ ⟨x⁻¹ * e γ * g, h⟩ • ρ γ⁻¹ else (0 : W →ₗ[ℂ] W))) v = _
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

theorem own_classSum_deltaForm (L : G → W →+ ℂ) {x : G} {v : W}
    (hL : ∀ γ (k : K), L (e γ * x * k) (χ k • ρ γ v) = L x v) :
    classSum e.range K (fun g => L g ((deltaForm e ρ χ x v).1.1 g)) = L x v := by
  classical
  -- chaque terme de la somme sur les classes
  have hterm : ∀ c : DoubleCosets e.range K,
      (Nat.card (classAut e.range K (Quotient.out c)) : ℚ)⁻¹ • L (Quotient.out c) ((deltaForm e ρ χ x v).1.1 (Quotient.out c)) =
      if c = DoubleCoset.mk e.range K x then L x v else 0 := by
    intro c
    obtain ⟨s, hs1, hs2, hval⟩ := br5_deltaForm_apply (e := e) (ρ := ρ) (χ := χ) x v (Quotient.out c)
    have hmk : DoubleCoset.mk e.range K (Quotient.out c) = c := Quotient.out_eq' c
    by_cases hc : c = DoubleCoset.mk e.range K x
    · rw [if_pos hc]
      have hxeq : DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K (Quotient.out c) := by rw [hmk, hc]
      rw [if_pos hxeq] at hs2
      have hcard : Nat.card (classAut e.range K (Quotient.out c)) = Nat.card (classAut e.range K x) := by
        rw [hc]; exact (card_classAut_out x).symm
      have hterms : ∀ γ ∈ s, L (Quotient.out c) (if h : x⁻¹ * e γ * Quotient.out c ∈ K then
          χ ⟨x⁻¹ * e γ * Quotient.out c, h⟩ • ρ γ⁻¹ v else 0) = L x v := by
        intro γ hγ
        have hk : x⁻¹ * e γ * Quotient.out c ∈ K := ((hs1 γ).1 hγ).2
        rw [dif_pos hk]
        have := hL γ⁻¹ ⟨x⁻¹ * e γ * Quotient.out c, hk⟩
        rw [map_inv] at this
        have hg : (e γ)⁻¹ * x * (x⁻¹ * e γ * Quotient.out c) = Quotient.out c := by group
        simpa [hg] using this
      rw [hval, map_sum, Finset.sum_congr rfl hterms, Finset.sum_const, hs2, hcard]
      have hpos : (Nat.card (classAut e.range K x) : ℚ) ≠ 0 := by
        have : 0 < Nat.card (classAut e.range K x) := Nat.card_pos
        exact_mod_cast this.ne'
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    · rw [if_neg hc]
      have hne : ¬ DoubleCoset.mk e.range K x = DoubleCoset.mk e.range K (Quotient.out c) := by
        rw [hmk]; exact fun h => hc h.symm
      rw [if_neg hne] at hs2
      have hs0 : s = ∅ := Finset.card_eq_zero.1 (by simpa using hs2)
      rw [hval, hs0]
      simp
  unfold classSum
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  rw [Finset.sum_ite_eq' Finset.univ (DoubleCoset.mk e.range K x)]
  exact if_pos (Finset.mem_univ _)

end

section
variable {E n : Type} [Field E] [CMType E] [Fintype n] {K : Subgroup (Gf E n)} [HasFiniteType stdRatPoints K]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ} {χ : K →* ℂ}
  [Fact (χ =ᶠ[nhds 1] 1)]

theorem own_weylNormSq_deltaForm_le (hχ : ∀ k, IsOfFinOrder (χ k)) (σ : ℂ ≃+* ℂ) (x : Gf E n)
    (v : WeylIndex n κ → ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e _) χ x v).1.1 g) ≤
      Nat.card (classAut stdEmbFin.range K x) ^ 2 * weylNormSq (σ ∘ v) := by
  obtain ⟨s, hs1, hs2, hval⟩ := br5_deltaForm_apply (e := stdEmbFin) (ρ := Space.weightRep κ e (stdSpace E n)) (χ := χ) x v g
  set N : ℝ := weylNormSq (σ ∘ v) with hN
  have hN0 : 0 ≤ N := weylNormSq_nonneg _
  -- la norme de Gram est invariante par la représentation (une forme de Gram invariante)
  have hρ : ∀ γ : ↥(U (stdSpace E n).J), weylNormSq (σ ∘ (Space.weightRep κ e (stdSpace E n)) γ⁻¹ v) = N := by
    intro γ
    have h1 := gramForm_map_weightRep (e := e) (σ : ℂ →+* ℂ) γ⁻¹ v v
    have h2 : ∀ w : WeylIndex n κ → ℂ, weylNormSq w = (gramForm w w).re := fun w => by
      rw [gramForm_apply]; rfl
    rw [h2]
    show _ = weylNormSq (σ ∘ v)
    rw [h2 (σ ∘ v)]
    exact congrArg Complex.re h1
  -- chaque terme de la somme a une norme au plus √N
  have hterm : ∀ γ ∈ s, √(weylNormSq (σ ∘ (if h : x⁻¹ * stdEmbFin γ * g ∈ K then
      χ ⟨x⁻¹ * stdEmbFin γ * g, h⟩ • (Space.weightRep κ e (stdSpace E n)) γ⁻¹ v else 0))) ≤ √N := by
    intro γ _
    apply Real.sqrt_le_sqrt
    split_ifs with hk
    · rw [own_weylNormSq_comp_smul, hρ]
      obtain ⟨m, hm, hmc⟩ := (isOfFinOrder_iff_pow_eq_one.1 (hχ ⟨x⁻¹ * stdEmbFin γ * g, hk⟩))
      have h1 : (σ (χ ⟨x⁻¹ * stdEmbFin γ * g, hk⟩)) ^ m = 1 := by rw [← map_pow, hmc, map_one]
      rw [Complex.norm_eq_one_of_pow_eq_one h1 hm.ne']
      simp
    · have : (σ ∘ (0 : WeylIndex n κ → ℂ)) = 0 := by funext i; simp
      rw [this]
      have : weylNormSq (0 : WeylIndex n κ → ℂ) = 0 := by simp [weylNormSq]
      rw [this]; exact hN0
  have hsum : √(weylNormSq (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e (stdSpace E n)) χ x v).1.1 g)) ≤
      #s * √N := by
    rw [hval]
    refine (own_sqrt_weylNormSq_sum_le σ s _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (#s : ℝ) ≤ Nat.card (classAut stdEmbFin.range K x) := by
    have : #s ≤ Nat.card (classAut stdEmbFin.range K x) := by
      rw [hs2]; split_ifs <;> simp
    exact_mod_cast this
  have hnn := weylNormSq_nonneg (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e (stdSpace E n)) χ x v).1.1 g)
  calc weylNormSq (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e (stdSpace E n)) χ x v).1.1 g)
      = (√(weylNormSq (σ ∘ (deltaForm stdEmbFin (Space.weightRep κ e (stdSpace E n)) χ x v).1.1 g))) ^ 2 :=
        (Real.sq_sqrt hnn).symm
    _ ≤ (#s * √N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
    _ = (#s : ℝ) ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN0]
    _ ≤ (Nat.card (classAut stdEmbFin.range K x) : ℝ) ^ 2 * N :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hN0
end

section
variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : NumberField.InfinitePlace E → ℤ} {p : ℕ} [Fact p.Prime]
  {k : Gf E n} [ι : PadicPlace p]

theorem br5_weylGauge_one (ξ : WeylIndexFam (fun τ => n) κ → ℂ) :
    weylGauge κ e (1 : Gf E n) ξ = ‖ιₚ ∘ ξ‖ := by
  unfold weylGauge
  have h0 : (((1 : Gf E n)⁻¹ : Gf E n) : Matrix.GeneralLinearGroup n (𝔸f E)) = 1 := by
    rw [inv_one]; rfl
  have h1 : (fun τ : NumberField.InfinitePlace E => Matrix.GeneralLinearGroup.map
      (adeleExtension (weightEmbedding ιₚ τ)) (((1 : Gf E n)⁻¹ : Gf E n) : Matrix.GeneralLinearGroup n (𝔸f E))) =
      (1 : ∀ _ : NumberField.InfinitePlace E, Matrix.GeneralLinearGroup n ℂ_[p]) := by
    funext τ
    rw [h0, map_one]; rfl
  rw [h1, map_one, Matrix.one_mulVec]

theorem own_weylGauge_le_one_iff (ξ : WeylIndexFam (fun τ => n) κ → ℂ)
    (hk : k ∈ integralAbove n p) :
    weylGauge κ e k ξ ≤ 1 ↔ ∀ i, ‖ιₚ (ξ i)‖ ≤ 1 := by
  have h1 : weylGauge κ e k ξ = weylGauge κ e (1 : Gf E n) ξ := by
    have := weylGauge_mul (κ := κ) (e := e) (1 : Gf E n) (ξ := ξ) hk
    rwa [one_mul] at this
  rw [h1, br5_weylGauge_one, pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

theorem own_weylGauge_le_one_of_integralAbove (φ : AlgForm n κ e)
    (h : ∀ g ∈ integralAbove n p, ∀ i, ‖ιₚ (φ.1 g i)‖ ≤ 1) (g : Gf E n) :
    weylGauge κ e g (φ.1 g) ≤ 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  have h1 : weylGauge κ e g (φ.1 g) =
      weylGauge κ e ((stdSpace E n).embFin γ * g) (Space.weightRep κ e _ γ (φ.1 g)) :=
    (weylGauge_embFin g γ).symm
  have h2 : Space.weightRep κ e _ γ (φ.1 g) = φ.1 ((stdSpace E n).embFin γ * g) := (φ.2.2 γ g).symm
  rw [h1, h2]
  exact (own_weylGauge_le_one_iff (φ.1 _) hγ).2 (h _ hγ)
end

section GaugeDelta
open NormedField Space IsUltrametricDist
variable {E n : Type} [Field E] [CMType E] [Fintype n] {K : Subgroup (Gf E n)} [HasFiniteType stdRatPoints K]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ} {χ : K →* ℂ}
  [Fact (χ =ᶠ[nhds 1] 1)]

theorem own_weylGauge_deltaForm_le [hK : IsLevel K] (hχ : ∀ k, IsOfFinOrder (χ k)) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {x : Gf E n} {v : WeylIndex n κ → ℂ} {g : Gf E n} :
    weylGauge κ e g ((deltaForm stdEmbFin (Space.weightRep κ e _) χ x v).1.1 g) ≤ weylGauge κ e x v := by
  obtain ⟨s, hs1, hs2, hval⟩ := br5_deltaForm_apply (e := stdEmbFin) (ρ := Space.weightRep κ e (stdSpace E n)) (χ := χ) x v g
  rw [hval]
  refine own_weylGauge_sum_le g (by unfold weylGauge; exact norm_nonneg _) fun γ hγ => ?_
  split_ifs with hk
  · rw [own_weylGauge_smul]
    have h1 : ‖ιₚ (χ ⟨x⁻¹ * stdEmbFin γ * g, hk⟩)‖ = 1 :=
      (ιₚ.isOfFinOrder (hχ _)).norm_eq_one
    rw [h1, one_mul]
    have hkK : x⁻¹ * stdEmbFin γ * g ∈ K := hk
    have hint : x⁻¹ * stdEmbFin γ * g ∈ integralAbove n p := Kf_le_localLevel (hK.1 hkK)
    have hg : g = (stdSpace E n).embFin γ⁻¹ * (x * (x⁻¹ * stdEmbFin γ * g)) := by
      show g = stdEmbFin γ⁻¹ * (x * (x⁻¹ * stdEmbFin γ * g))
      rw [map_inv]; group
    have h2 := weylGauge_embFin (κ := κ) (e := e) (x * (x⁻¹ * stdEmbFin γ * g)) γ⁻¹ (ξ := v)
    have h3 := weylGauge_mul (κ := κ) (e := e) x (ξ := v) hint
    rw [← hg] at h2
    rw [h2, h3]
  · have : weylGauge κ e g (0 : WeylIndex n κ → ℂ) = 0 := by
      unfold weylGauge; simp
    rw [this]; unfold weylGauge; exact norm_nonneg _
end GaugeDelta
end DeltaAndGauge

section GramMem
open NormedField Space IsUltrametricDist Matrix Function PolyRep

section
variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : NumberField.InfinitePlace E → ℤ} {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

theorem own_gramForm_mem_embValRing {g : Gf E n} {u v : WeylIndexFam (fun τ => n) κ → ℂ}
    (hu : weylGauge (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) κ e g u ≤ 1) (hv : weylGauge (ι := j) κ e g v ≤ 1) :
    gramForm (n := n) u v ∈ embValRing (ι := j) := by
  obtain ⟨γ, h, -⟩ := exists_mul_mem_integralAbove l g 1
  have hu1 : weylGauge (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) κ e ((stdSpace E n).embFin γ * g)
      (weightRep κ e _ γ u) ≤ 1 := by
    rw [weylGauge_embFin (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) g γ]; exact hu
  have hv1 : weylGauge (ι := j) κ e ((stdSpace E n).embFin γ * g) (weightRep κ e _ γ v) ≤ 1 := by
    rw [weylGauge_embFin g γ]; exact hv
  have hu2 := (own_weylGauge_le_one_iff (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) _ h).1 hu1
  have hv2 := (own_weylGauge_le_one_iff (ι := j) _ h).1 hv1
  have hinv : gramForm (n := n) (weightRep κ e _ γ u) (weightRep κ e _ γ v) = gramForm u v := by
    have := gramForm_map_weightRep (e := e) (RingHom.id ℂ) γ u v
    simpa using this
  rw [← hinv]
  rw [gramForm_apply]
  unfold dotProduct
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply]
  refine sum_mem fun a _ => mul_mem ?_ (sum_mem fun b _ => mul_mem ?_ ?_)
  · exact hu2 a
  · exact intCast_mem _ _
  · exact hv2 b
end
end GramMem

section CrudeRowsBR5
open Fintype Function Matrix MeasureTheory Real Space Submodule

section LevelFormInputs
open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup PolyRep Finset
open LevelPlaces Data
variable {P : Parameters}

theorem br5_norm_inner_le_one {E n : Type} [Field E] [CMType E] [Fintype n] {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ : ↥H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (φ φ' : S.LevelForm H χ κ e) {l : ℕ} [Fact (Nat.Prime l)] (j : PadicPlace l) {A : ℕ}
    (hA : ∀ (g : Gf E n), Nat.card ↥(classAut stdRatPoints (levelOf S.placeAt H) g) ∣ A)
    (a : φ ∈ LevelPlaces.LevelForm.integralForms { ιₚ := ιₚ.comp (starRingEnd ℂ) })
    (b : φ' ∈ LevelPlaces.LevelForm.integralForms j) : ‖ιₚ (A • inner ℂ φ φ')‖ ≤ 1 := by
  have hin : inner ℂ φ φ' = LevelPlaces.LevelForm.innerAt (1 : ℂ ≃+* ℂ) φ φ' := rfl
  have hcs := own_innerAt_eq_stdClassSum (1 : ℂ ≃+* ℂ) φ φ'
  have hmem : A • stdClassSum (levelOf S.placeAt H)
      (fun g => gramForm (((1 : ℂ ≃+* ℂ) : ℂ → ℂ) ∘ φ.1.1 g) (((1 : ℂ ≃+* ℂ) : ℂ → ℂ) ∘ φ'.1.1 g)) ∈
      (embValRing (ι := j)) :=
    own_smul_classSum_mem (embValRing (ι := j)) hA
      (fun g => own_gramForm_mem_embValRing j (a g) (b g))
  rw [hin, hcs]
  exact hmem


end LevelFormInputs

seal HCParam.dsKernel

section CrudeRows
open Data
variable {P : Parameters} (D : Data P)

theorem br5_crude_rows : ∃ c : _ → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧ span ℂ {y |
    (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
  (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ y ∈ LevelPlaces.LevelForm.integralForms (l := l) ι) ∧
  ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)} = ⊤ := by
  -- Étage 1 : entrées externes (existences), puis route de coût 2 m^2
  obtain ⟨Λ, hΛ, g, α, r, hr, J⟩ := D.exists_isTidy_integral_eq_gridPeriod
  obtain ⟨N, n, C, B⟩ := D.exists_mul_endPeriod_mem_embValRing
  obtain ⟨c, hc, Hroute⟩ := own_gridPeriod_climb D (le_refl D.m)
  obtain ⟨Φ, hΦ, Hper⟩ := Hroute _ Λ hΛ
  obtain ⟨A, L, l, m, o⟩ :=
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData _).2.2.2 0 bot_le)
  obtain ⟨β0, H⟩ := Hper _ (D.gridPeriod_eq_endPeriod Φ) g
  refine ⟨c, hc, eq_top_mono ?_ hr⟩
  have J2 := fun ϑ Ξ φ => (J ϑ Ξ φ).trans (congrArg (α * ·) (H (ϑ, Ξ, φ.1)))
  clear J
  set β := α * β0 with hβdef
  -- une unité t avec β t = β / β
  obtain ⟨t, f⟩ : ∃ t : ℂˣ, β * (t : ℂ) = β / β := by
    by_cases h0 : β = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨Units.mk0 β⁻¹ (inv_ne_zero h0), by
        rw [Units.val_mk0, div_self h0, mul_inv_cancel₀ h0]⟩
  choose a b _ using (boxes_endWeightData_le (D := D))
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).1
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).4 _
  -- les formes courtes engendrent tout l'espace de niveau principal
  have hS0 := span_isShort_eq_top (B := (D.x ^ 99 * D.b ^ 2).exp)
    (K := principalLevel (D.GridIndex true 0 D.m) D.gridLevelGen)
    (κ := (D.endWeightData true).1) (e := (D.endWeightData true).2.1 0)
    (own_classAut_eq_bot_of_le_chosenLevel D (own_principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen) (a _ zero_le)) P.cycloConductor_mem_different
    (M := 2 * D.n D.m * Fintype.card (NumberField.InfinitePlace D.E) + D.b₁ * D.r ^ 4)
    (by grw [b, a] <;> simp)
    (by
      grw [shortBasisConst, a _ zero_le]
      have hsc : (6 * (2 * D.n D.m * Fintype.card (NumberField.InfinitePlace D.E) + D.b₁ * D.r ^ 4) : ℝ) *
          Real.log ((6 * (P.N₁ D.s * P.d) * (numInfPlaces D.E * (2 * D.n D.m)) ^ 2 : ℕ) : ℝ) ≤
          D.x ^ 99 * D.b ^ 2 := own_le_of_hasLogBound D
      refine Real.le_exp_of_log_le ?_
      rw [Real.log_pow]
      push_cast at hsc ⊢
      exact hsc)
  have hSpre : span ℂ (⇑e.symm ⁻¹' {φ | IsShort ((D.x ^ 99 * D.b ^ 2).exp) φ.1}) = ⊤ := by
    have hm := congrArg (Submodule.map e.toLinearMap) hS0
    rw [Submodule.map_span, Submodule.map_top] at hm
    rw [← e.image_eq_preimage_symm]
    exact hm.trans (LinearMap.range_eq_top.2 e.surjective)
  refine (le_of_eq ?_).trans ((Submodule.map_span_le r
    (⇑e.symm ⁻¹' {φ | IsShort ((D.x ^ 99 * D.b ^ 2).exp) φ.1}) _).2 ?_)
  · rw [LinearMap.range_eq_map]
    exact congrArg (Submodule.map r) hSpre.symm
  have E : ∀ (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.1) := by
    intro ϑ x v φ z
    cases z
    · exact h' ϑ x v ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by
        simpa using! (congrArg (·.1.map (modulusResidue _ (places_levelModulus.ge ⟨i, rfl⟩))) b))
        (ξ ϑ x v).2
    · exact levelSpace_anti (own_endLevel_le_principalLevel ..) (e.symm φ).2
  have hδ0 : ∀ (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      v ⬝ᵥ A.map (↑) *ᵥ (D.ι ϑ (r φ)).1 x =
      (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) * (α * (β0 * (endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1) / c ϑ))) := by
    intro ϑ x v φ
    obtain ⟨p, q⟩ := J2 ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
    erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
      integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
      (l _ _), classIntegral_eq_classSum, own_classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
    have hidx : (stdLevelIndex (D.levelY ϑ D.m) : ℂ) ≠ 0 := by simp
    have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
    have p2 : (stdLevelIndex (D.levelY ϑ D.m) : ℂ) * (((card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) *
        (stdLevelIndex (D.levelY ϑ D.m) : ℂ))⁻¹ * (v ⬝ᵥ A.map (↑) *ᵥ (D.ι ϑ (r φ)).1 x)) =
        α * (β0 * (endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1) / c ϑ)) := p
    rw [← p2]
    field_simp
    · intro γ k
      rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]
      simpa using! L ..
    · intro _ h g
      simpa using! congr($((ξ ..).2 ⟨_, h⟩).1 g ⬝ᵥ _ *ᵥ $(q _ h).1 g)
  have hδ : ∀ (η : ℤ) (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m),
      v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).1 / c 1) • D.ι ϑ ((t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).1 x =
      η * (β / β * (N * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1))) := by
    intro η ϑ x v φ
    have h1 : (((c ϑ).1 / c 1 : ℂ)) • D.ι ϑ ((t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY)) • r φ) = (((c ϑ).1 / c 1 : ℂ) * (t.1 * c 1 * η * N / card
      (WeylIndex (D.Y D.m) D.columnsY))) • D.ι ϑ (r φ) := by
      rw [map_smul, smul_smul]
    rw [h1]
    have h2 : ∀ (S : ℂ), (S • D.ι ϑ (r φ)).1 x = S • (D.ι ϑ (r φ)).1 x := fun S => rfl
    rw [h2, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hδ0 ϑ x v φ]
    have hc1 : ((c ϑ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hc1' : ((c 1 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
    rw [← f]
    field_simp
    have hb : β = α * β0 := rfl
    rw [hb]
    ring
  obtain ⟨C0, hC0⟩ := m
  intro φ k
  have hhook : ((hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 own_hookNumber_ne_zero
  have hcard : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by simp [-card_pi]
  have hs₀ : (t.1 * c 1 * (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) * N /
      card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := by
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast n
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t.ne_zero (Units.ne_zero _)) hhook) hN) hcard
  refine (smul_mem_iff _ hs₀).1 (subset_span ⟨?_, ?_⟩)
  · intro ϑ p hp ι hq
    set F := (((c ϑ).1 / c 1 : ℂ) • D.iotaAtLevel ϑ.toTameChar ((t.1 * c 1 *
      (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℤ) * N /
      card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) • r φ)) with hF
    have hbd : ∀ x ∈ integralAbove (D.Y D.m) p, ∀ i, ‖ιₚ (F.1.1 x i)‖ ≤ 1 := by
      intro x hx i
      have e1 := congrFun (hC0 (F.1.1 x)) i
      have e2 := hδ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m)) ϑ x
        (fun j => (C0 i j : ℂ)) φ
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      have e3 : F.1.1 x i = β / β * (N * endPeriod (Φ ϑ)
          (·.rec (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)) φ.1)) :=
        mul_left_cancel₀ hhook (e1.symm.trans e2)
      have hNE : (N : ℂ) * endPeriod (Φ ϑ) (·.rec (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)) φ.1)
          ∈ embValRing := by
        refine B (hΦ ϑ) (E ϑ x _ φ) hq (fun z g => ?_)
        cases z
        · show weylGauge _ _ g ((D.endToAlgForm false (Ξ ϑ.toTameChar x fun j => (C0 i j : ℂ))).1 g) ≤ 1
          rw [h' ϑ.toTameChar x (fun j => (C0 i j : ℂ))]
          have hd : weylGauge (D.endWeightData false).fst (D.endDetExp false 0) g
              ((ξ ϑ.toTameChar x fun j => (C0 i j : ℂ)).1.1 g) ≤
              weylGauge (D.endWeightData false).fst (D.endDetExp false 0) x (fun j => (C0 i j : ℂ)) :=
            own_weylGauge_deltaForm_le (K := D.levelY ϑ.toTameChar D.m) (χ := 1) (by simp)
          refine hd.trans ?_
          exact (own_weylGauge_le_one_iff _ hx).2 (fun j => by
            rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _)
        · simpa using! k.1 p g
      have hbb : (β / β : ℂ) ∈ embValRing := by
        by_cases h0 : β = 0
        · rw [h0, div_zero]; exact zero_mem _
        · rw [div_self h0]; exact one_mem _
      show F.1.1 x i ∈ embValRing
      rw [e3]
      exact mul_mem hbb hNE
    exact fun g => own_weylGauge_le_one_of_integralAbove F.1 hbd g
  · intro σ x
    obtain ⟨w, u, v⟩ := o ((σ ∘ (D.ι .one ((t.1 * c 1 * (hookNumber (D.endWeightData false).fst
      (rankAt fun x => D.Y D.m) : ℤ) * N / card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) • r φ)).1 x))
    rw [← u]
    have hW0 : 0 ≤ weylNormSq w := weylNormSq_nonneg w
    have hdel : ∀ g, weylNormSq (σ ∘ (ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)).1.1 g) ≤
        weylNormSq w := by
      intro g
      have hbot := own_classAut_eq_bot_of_le_chosenLevel D
        (levelY_le_chosenLevel (1 : D.MFoldTwist).toTameChar D.m) (a false zero_le)
      have hd := own_weylNormSq_deltaForm_le (K := D.levelY (1 : D.MFoldTwist).toTameChar D.m) (χ := 1) (e := D.endDetExp false 0)
        (by simp) σ x (σ.symm ∘ w) g
      refine hd.trans ?_
      simp [hbot x, comp_def]
    have s := D.endPeriod_le (hΦ 1) (E 1 x (σ.symm ∘ w) φ) σ
      (B := fun z => if z = true then (D.x ^ 99 * D.b ^ 2).exp else weylNormSq w) (by
      intro z g
      cases z
      · show weylNormSq (σ ∘ (D.endToAlgForm false (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w))).1 g) ≤ weylNormSq w
        rw [h' _ x (σ.symm ∘ w)]
        exact hdel g
      · exact k.2 σ g)
    have hδ1 := hδ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m)) 1 x (σ.symm ∘ w) φ
    have hc1 : ((c 1 : ℂˣ) : ℂ) / (c 1 : ℂˣ) = 1 := div_self (Units.ne_zero _)
    rw [hc1, one_smul] at hδ1
    have hWc : ((weylNormSq w : ℝ) : ℂ) = σ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) *
        (β / β * (N * endPeriod (Φ 1) (·.rec (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)) φ.1)))) := by
      rw [PolyRep.coe_weylNormSq w]
      refine ((v w).symm).trans (Eq.trans ?_ (congrArg σ hδ1))
      simp only [dotProduct, mulVec, map_sum, map_mul, Function.comp_apply,
        RingEquiv.apply_symm_apply, Matrix.map_apply, map_intCast]
      rfl
    have hH0 : (0 : ℝ) < (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) := by
      exact_mod_cast own_hookNumber_pos
    have hβ1 : ‖σ (β / β)‖ ≤ 1 := by
      by_cases h0 : β = 0
      · rw [h0, div_zero, map_zero, norm_zero]; exact zero_le_one
      · rw [div_self h0, map_one, norm_one]
    have hnorm : weylNormSq w ≤ (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) *
        (N * ‖σ (endPeriod (Φ 1) (·.rec (Ξ (1 : D.MFoldTwist).toTameChar x (σ.symm ∘ w)) φ.1))‖) := by
      have h1 : ‖((weylNormSq w : ℝ) : ℂ)‖ = weylNormSq w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hW0]
      rw [← h1, hWc, map_mul, map_mul, map_mul, norm_mul, norm_mul, norm_mul, map_intCast,
        map_natCast, Complex.norm_intCast, Complex.norm_natCast, abs_of_pos hH0]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hβ1) hH0.le
    have hhook : (hookNumber (D.endWeightData false).fst (rankAt fun x => D.Y D.m) : ℝ) ≤
        ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ)) ^ (D.b₁ * D.r ^ 4)) ^ 3 := by
      have := own_hookNumber_le (κ := (D.endWeightData false).fst)
        (N := rankAt fun x => D.Y D.m) (b false zero_le)
      exact_mod_cast this
    simp only [Bool.false_eq_true, ↓reduceIte] at s
    have hW1 : weylNormSq w ≤ ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3 *
        exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) * √(exp (D.x ^ 99 * D.b ^ 2))) *
        √(weylNormSq w) := by
      calc weylNormSq w ≤ _ := hnorm
        _ ≤ ((((D.b₁ * D.r ^ 4 : ℕ) : ℝ) ^ (D.b₁ * D.r ^ 4)) ^ 3) * (exp (D.x ^ 99 * D.b ^ 2) *
            (exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq w) * √(exp (D.x ^ 99 * D.b ^ 2)))) :=
          mul_le_mul hhook (mul_le_mul C s (norm_nonneg _) (exp_pos _).le) (by positivity)
            (by positivity)
        _ = _ := by ring
    exact (bq5_le_sq_of_le_mul_sqrt hW0 hW1).trans (bq5_scale D)


end CrudeRows
end CrudeRowsBR5

end RHClosure

/-! ## Contrôles -/

section StatementChecks
example : (type_of% @RHClosure.own_hookNumber_pos) = (type_of% @hookNumber_pos) := rfl
example : (type_of% @RHClosure.own_hookNumber_ne_zero) = (type_of% @hookNumber_ne_zero) := rfl
example : (type_of% @RHClosure.own_hookNumber_le) = (type_of% @hookNumber_le) := rfl
universe u v w in
example : (type_of% @RHClosure.own_map_eq_one_of_principalLevel.{u, v, w}) =
    (type_of% @map_eq_one_of_principalLevel.{u, v, w}) := rfl
example : (type_of% @RHClosure.own_principalLevel_le_chosenLevel) = (type_of% @Data.principalLevel_le_chosenLevel) := rfl
example : (type_of% @RHClosure.own_endLevel_le_principalLevel) = (type_of% @Data.endLevel_le_principalLevel) := rfl
example : (type_of% @RHClosure.own_innerAt_eq_stdClassSum) =
    (type_of% @LevelPlaces.LevelForm.innerAt_eq_stdClassSum) := rfl
universe u v w in
example : (type_of% @RHClosure.own_classSum_deltaForm.{u, v, w}) = (type_of% @classSum_deltaForm.{u, v, w}) := rfl
example : (type_of% @RHClosure.own_weylNormSq_deltaForm_le) = (type_of% @weylNormSq_deltaForm_le) := rfl
example : (type_of% @RHClosure.own_weylGauge_deltaForm_le) = (type_of% @weylGauge_deltaForm_le) := rfl
example : (type_of% @RHClosure.own_weylGauge_le_one_iff) = (type_of% @weylGauge_le_one_iff) := rfl
example : (type_of% @RHClosure.own_weylGauge_le_one_of_integralAbove) = (type_of% @weylGauge_le_one_of_integralAbove) := rfl
example : (type_of% @RHClosure.own_gramForm_mem_embValRing) = (type_of% @gramForm_mem_embValRing) := rfl
example : (type_of% @RHClosure.br5_norm_inner_le_one) = (type_of% @LevelPlaces.LevelForm.norm_inner_le_one) := rfl
example : (type_of% @RHClosure.br5_crude_rows) = (type_of% @Data.crude_rows) := rfl
end StatementChecks

#print axioms RHClosure.own_hookNumber_pos
#print axioms RHClosure.own_hookNumber_ne_zero
#print axioms RHClosure.own_hookNumber_le
#print axioms RHClosure.own_map_eq_one_of_principalLevel
#print axioms RHClosure.own_principalLevel_le_chosenLevel
#print axioms RHClosure.own_endLevel_le_principalLevel
#print axioms RHClosure.own_innerAt_eq_stdClassSum
#print axioms RHClosure.own_classSum_deltaForm
#print axioms RHClosure.own_weylNormSq_deltaForm_le
#print axioms RHClosure.own_weylGauge_deltaForm_le
#print axioms RHClosure.own_weylGauge_le_one_iff
#print axioms RHClosure.own_weylGauge_le_one_of_integralAbove
#print axioms RHClosure.own_gramForm_mem_embValRing
#print axioms RHClosure.br5_norm_inner_le_one
#print axioms RHClosure.br5_crude_rows

assert_avoids RHClosure.own_hookNumber_pos : hookNumber_pos fockPairing_star_self_pos
assert_avoids RHClosure.own_hookNumber_ne_zero : hookNumber_ne_zero hookNumber_pos
assert_avoids RHClosure.own_hookNumber_le : hookNumber_le
assert_avoids RHClosure.own_map_eq_one_of_principalLevel : map_eq_one_of_principalLevel
assert_avoids RHClosure.own_principalLevel_le_chosenLevel : Data.principalLevel_le_chosenLevel principalLevel_le_levelOf map_eq_one_of_principalLevel
assert_avoids RHClosure.own_endLevel_le_principalLevel : Data.endLevel_le_principalLevel Modulus.mem_principalLevel_iff Modulus.factor_reductionK₀
assert_avoids RHClosure.own_innerAt_eq_stdClassSum : LevelPlaces.LevelForm.innerAt_eq_stdClassSum
assert_avoids RHClosure.own_classSum_deltaForm : classSum_deltaForm
assert_avoids RHClosure.own_weylNormSq_deltaForm_le : weylNormSq_deltaForm_le sqrt_weylNormSq_sum_le
assert_avoids RHClosure.own_weylGauge_deltaForm_le : weylGauge_deltaForm_le weylGauge_sum_le weylGauge_smul
assert_avoids RHClosure.own_weylGauge_le_one_iff : weylGauge_le_one_iff
assert_avoids RHClosure.own_weylGauge_le_one_of_integralAbove : weylGauge_le_one_of_integralAbove weylGauge_le_one_iff
assert_avoids RHClosure.own_gramForm_mem_embValRing : gramForm_mem_embValRing weylGauge_le_one_iff

audit_external RHClosure.own_hookNumber_pos
audit_external RHClosure.own_hookNumber_ne_zero
audit_external RHClosure.own_hookNumber_le
audit_external RHClosure.own_map_eq_one_of_principalLevel
audit_external RHClosure.own_principalLevel_le_chosenLevel
audit_external RHClosure.own_endLevel_le_principalLevel
audit_external RHClosure.own_innerAt_eq_stdClassSum
audit_external RHClosure.own_classSum_deltaForm
audit_external RHClosure.own_weylNormSq_deltaForm_le
audit_external RHClosure.own_weylGauge_deltaForm_le
audit_external RHClosure.own_weylGauge_le_one_iff
audit_external RHClosure.own_weylGauge_le_one_of_integralAbove
audit_external RHClosure.own_gramForm_mem_embValRing
audit_external RHClosure.br5_norm_inner_le_one
audit_external RHClosure.br5_crude_rows

