import Bridge.StepBJ1
import New.Data.DataExist

/-!
# E517 (BR8) : mesure des théorèmes externes portés par `Data` et `Parameters`, et re-preuves

Pré-enregistrement : voir la note commune E517 (couche 5, rebranchement). Mesures par `audit_external` (commande de
`Bridge/StepAK.lean`) sur les sondes ci-dessous, sorties conservées dans `logs/E517BR8_probes_a.txt` (sondes) et dans
le journal `logs/E517_journal_BR8.log` ; tracé par `trace_external` (Bridge/AuditE506Core.lean) ; énumération des
entrées par un balayage local (scratch, supprimé) des définitions et instances d'un module dont la VALEUR cite
directement un théorème. Les nombres comptent TOUS les théorèmes externes de la fermeture, auxiliaires compris
(`eq_1`, `_proof_n`, `_simp_n`, `congr_simp`).

TABLE (i) : théorèmes externes portés par chaque sonde (audit_external)
  `Data`, `Parameters`, `P.N₀`, `P.d`, `towerDeg`, `P.N₁`, `P.K`, `P.Mω`, `P.E`(type), `D.x`, `D.E`(type), `D.a`, `D.b₁`,
  `D.k`, `D.logB`, `D.m` : 0 chacune (br8_probe, pp_*, pd_* correspondants).
  `P.E` comme corps (instFieldE) 36 ; `P.Φ` groupe commutatif 173 ; `P.bigOmega` 53 ; `chowlaSelbergConst P.d` 9
  (fermeture de la constante seule : 4) ; `P.galOfPlace` 173 ; `P.placeMulEquiv` 207 ; `P.placeOfInt` 207 ; `P.placeClass` 207 ;
  `toCycloField` 147 ; `irreducible_cyclotomic` 128 ; `P.ζ` 45 ; `P.placePerm` 179.
  `P.c` 3673 ; `(exists_isJetConjugate_generator P).choose` 3661.
  `D.f` 44 ; `D.w` 36 ; `D.nominalWeight` 36 ; `D.primeSum` 208 ; `D.jetSize` 54 ; `D.dirCost` 215 ; `D.budget` 44 ; `D.tops` 210 ;
  `D.remainder` 215 ; `D.mainAsk` 54 ; `D.mainHeight` 215 ; `D.rootDisc` 44 ; `D.logLevelTarget` 47 ; `D.N` 3806 ;
  `D.heightPerRow` 3807 ; `Data.exists_pi_mul_star` 3823 ; `Data.hasLogBound_f` 3718 ; `Data.c_ge` 3680 ;
  `Data.le_of_hasLogBound` 3 ; `Data.hasLogBound_mul` 2.
  (Les sondes d'instance `NumberField (P.E s)`, `Algebra`, `CMType` ont échoué à l'élaboration : non retenues.)
  Conclusion : `Data` et `Parameters` eux-mêmes portent 0 théorème ; tout vient des DÉFINITIONS dont la valeur ou le
  type cite un théorème ; 3 groupes : (a) la constante `Parameters.c` (≈ 3 660 théorèmes) ; (b) le corps/groupe des places
  (36 à 207) ; (c) les définitions qui citent `Parameters.c` dans leur type ou leurs preuves intégrées (`Data.N`,
  instances `hasLogBound_f`, `c_ge`, …) et héritent donc des 3 660.

TABLE (ii) : points d'entrée (fichier:ligne, nom, théorèmes cités dans la valeur, mesuré)
  New/Data/AdmissibleData.lean:12  def Parameters.c : 14 théorèmes directs (`c._proof_1..12`, `instNumberFieldE`,
     `Parameters.exists_isJetConjugate_generator` par `.choose`) ; porte 3673. TRACE : Data.N -> Data.N._proof_5 ->
     Data.N._proof_1 -> Parameters.c -> exists_isJetConjugate_generator (trace_external), et
     Data.hasLogBound_f -> Parameters.c (par le TYPE) -> exists_isJetConjugate_generator.
  New/Seesaw/IndexTypes.lean:143  def Data.N : 1 théorème direct (`Data.N._proof_5`, qui contient la preuve de la fenêtre
     de premiers choisie par `.choose` sur le champ `exists_prime_window`) ; porte 3806 (3673 via `Parameters.c`).
  New/Data/Different.lean:79  instance Parameters.instFieldE : 36 directs ; porte 36 (corps cyclotomique `CyclotomicField`).
  New/Data/Different.lean:119  instance Parameters.instCommGroupΦ : 10 directs ; porte 173 (bijectivité Gal(E/K) -> places).
  New/Data/Different.lean:129  def Parameters.placeMulEquiv : 6 directs dont `irreducible_cyclotomic` ; porte 207.
  New/Data/Different.lean:102  def Parameters.toCycloField : 14 directs ; porte 147.
  New/Data/Different.lean:85   def Parameters.bigOmega : 3 directs ; porte 53 (utilise `chowlaSelbergConst`, 4).
  New/Data/Different.lean:344  def Parameters.ϖ : 3 directs dont `exists_unit_mul_relDifferentGen_real`.
  New/Seesaw/IndexTypes.lean:74   def Data.ω : `Data.exists_residue_char_of_order` ; :177 def Data.π : `Data.exists_pi_mul_star`
     (3823) ; :131 def Data.logLevelTarget : 47.
  New/Data/Magnitudes.lean : instances `hasLogBound_*` : celles qui ne citent pas `P.c` (mul : 2, `le_of_hasLogBound` : 3)
     sont légères ; `hasLogBound_f` (3718) et `c_ge` (3680) portent `Parameters.c` dans leur type ou leur preuve.

TABLE (iii) : théorèmes d'existence dont les définitions choisissent
  New/Curve/ConjugateGenerator.lean:26  `Parameters.exists_isJetConjugate_generator` (61 lignes) : pour chaque s, des
     générateurs conjugués par jets (courbe elliptique à multiplication complexe par Q(√−d), thêta d'Appell-Humbert,
     borne e^{C N₁²} sur les conjugués) ; invoque `complex_multiplication_theta` (Lib/CM/FormalGroup/FormalHeight.lean:38, 19 lignes).
  Lib/General/NumberTheory/QuadField.lean:35  `chowlaSelbergConst` (définition, 2 lignes : γ − Re L'/L(1,χ_K)) ; la valeur Chowla-Selberg
     est utilisée par `P.c` et `bigOmega`.
  New/Data/Different.lean:92  `Parameters.irreducible_cyclotomic` (10 lignes) : Φ_{N₁} irréductible sur K = Q(√−d).
  New/Data/Different.lean:334 `exists_unit_mul_relDifferentGen_real` (10 lignes) : générateur réel de la différente relative.
  New/Seesaw/IndexTypes.lean:173 `Data.exists_pi_mul_star` (4 lignes) : π ∈ O_E de norme N (somme de deux carrés pour p ≡ 1 mod 4).
  New/Seesaw/IndexTypes.lean:70  `exists_residue_char_of_order` (4 lignes) : caractère résiduel d'ordre donné.
  champ `Data.exists_prime_window` (hypothèse de la structure, pas un théorème) : premier ≡ 1 mod M_ω² avec log p dans une
     fenêtre, fourni par `exists_prime_modEq_one_log_mem`.

PARTIE 2.
  `exists_prime_modEq_one_log_mem` (Lib/Analytic/Primes/AuxiliaryPrimes.lean:69, 52 lignes) : « il existe un premier
     p ≡ 1 mod M^k avec log p dans [U, U+W] » ; NON obtenu : demande un disque sans zéro uniforme des fonctions L(s,χ)
     modulo M^k (`eventually_mul_norm_deriv_entireL_lt`, borne ‖L‖ ≤ C q^{2r} par transformée de Mellin du thêta
     gaussien, lemme de Landau polaire) = forme faible de Siegel-Walfisz ; hors de portée de cette session.
  Obtenus ici (voir le code) : `br8_hasLogBound_*` (natCast, one, exp, mul, add, inv, div, pow, sqrt), abs, sub,
     `of_le`, `hasLogUpper_of_le_of_nonneg`, `hasLogLower_of_le`, `lt_of_hasLogBound`, `of_mem_Icc`, instances de
     `logB`, `logX₁`, `s`, `m`, `r`, `c` ; `br8_exists_mul_principal` (pigeonnier du groupe de classes) ;
     `br8_exists_three_term_free` (Behrend, avec une dérivation propre par somme des carrés) ; `own_exists_data`
     (assemblage complet) qui appelle encore : exists_prime_modEq_one_log_mem, Parameters.chiK_eq_one_of_modEq_one,
     Parameters.N₁_mul_d_dvd_M_omega, Parameters.placeClass_placeOfInt, two_pow_le_of_pow_eq_one,
     FinPlace.exists_natCast_mem, QuadField.prime_inert_or_eq_mul, QuadField.q_eq_iff_legendreSym_ne_neg_one,
     QuadField.absNorm_span_eq_mul_star, Parameters.two_pow_dvd_N₁.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace RHClosure

/-! ### Partie 1 : sondes -/
section Sondes
open Real Data Parameters
variable (P : Parameters) (s : ℕ)
theorem pp_d : P.d = P.d := rfl
theorem pp_towerDeg : towerDeg s = towerDeg s := rfl
theorem pp_N1 : P.N₁ s = P.N₁ s := rfl
theorem pp_K (x : P.K) : x = x := rfl
theorem pp_Momega : P.Mω s = P.Mω s := rfl
theorem pp_E (x : P.E s) : x = x := rfl
theorem pp_E_field (x : P.E s) : x * x = x * x := rfl
theorem pp_Phi_group (g : P.Φ s) : g * g = g * g := rfl
theorem pp_Phi_comm (g h : P.Φ s) : g * h = h * g := mul_comm g h
theorem pp_bigOmega : P.bigOmega s = P.bigOmega s := rfl
theorem pp_chowla : chowlaSelbergConst P.d = chowlaSelbergConst P.d := rfl
theorem pp_galOfPlace : P.galOfPlace s = P.galOfPlace s := rfl
theorem pp_placeMulEquiv : P.placeMulEquiv s = P.placeMulEquiv s := rfl
theorem pp_placeOfInt (n : ℤ) : P.placeOfInt s n = P.placeOfInt s n := rfl
theorem pp_placeClass {m} (d : m ∣ P.N₁ s) : P.placeClass d = P.placeClass d := rfl
theorem pp_toCyclo : (toCycloField : P.E s →ₐ[ℚ] _) = toCycloField := rfl
theorem pp_jetgen : (exists_isJetConjugate_generator P).choose = (exists_isJetConjugate_generator P).choose := rfl
theorem pp_c : P.c = P.c := rfl
theorem pp_placePerm (σ : Gal(ℂ/P.K)) : P.placePerm s σ = P.placePerm s σ := rfl
theorem pp_zeta : P.ζ s = P.ζ s := rfl
theorem pp_cyc_roots : (∑ w ∈ Polynomial.rootSet (Polynomial.cyclotomic P.N₀ ℂ) ℂ, (1:ℝ)) = ∑ w ∈ Polynomial.rootSet (Polynomial.cyclotomic P.N₀ ℂ) ℂ, 1 := rfl
variable (D : Data P) (y : ℝ) (j : ℕ)
theorem pd_x : D.x = D.x := rfl
theorem pd_E (x : D.E) : x = x := rfl
theorem pd_f : D.f = D.f := rfl
theorem pd_k : D.k = D.k := rfl
theorem pd_a : D.a = D.a := rfl
theorem pd_b1 : D.b₁ = D.b₁ := rfl
theorem pd_w (σ : D.Φ) : D.w j σ = D.w j σ := rfl
theorem pd_nominalWeight (σ : D.Φ) : D.nominalWeight σ = D.nominalWeight σ := rfl
theorem pd_primeSum (σ : D.Φ) : D.primeSum y σ = D.primeSum y σ := rfl
theorem pd_jetSize : D.jetSize j = D.jetSize j := rfl
theorem pd_dirCost : D.dirCost = D.dirCost := rfl
theorem pd_budget : D.budget = D.budget := rfl
theorem pd_tops : D.tops = D.tops := rfl
theorem pd_logB : D.logB = D.logB := rfl
theorem pd_m : D.m = D.m := rfl
theorem pd_remainder : D.remainder = D.remainder := rfl
theorem pd_mainAsk : D.mainAsk = D.mainAsk := rfl
theorem pd_mainHeight : D.mainHeight = D.mainHeight := rfl
theorem pd_rootDisc : D.rootDisc = D.rootDisc := rfl
theorem pd_N : D.N = D.N := rfl
theorem pd_logLevelTarget : D.logLevelTarget = D.logLevelTarget := rfl
theorem pd_heightPerRow : D.heightPerRow = D.heightPerRow := rfl
theorem pd_placeOfInt (n : ℤ): D.placeOfInt n = D.placeOfInt n := rfl

end Sondes

/-! ### Partie 2a : instances `HasLogBound` -/
section HasLog
open Real Data Parameters Set Finset

variable {P : Parameters} {D : Data P} {u : Bool} {F G l l' c : ℝ} {A B : ℕ}

theorem br8_mk_lower (h : Real.exp l ≤ F) : D.HasLogLower F l := ⟨by simpa using h⟩
theorem br8_two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

/-- Fabrique une borne de type `u` à partir de ses deux versions. -/
theorem br8_cases (hU : |F| ≤ Real.exp l) (hL : Real.exp l ≤ F) : D.HasLogBound u F l := by
  cases u
  · exact br8_mk_lower hL
  · exact own_mk_upper hU

theorem br8_cases' {l₁ l₂ : ℝ} (hU : |F| ≤ Real.exp l₁) (hL : Real.exp l₂ ≤ F) :
    D.HasLogBound u F (if u = true then l₁ else l₂) := by
  cases u
  · exact br8_mk_lower (by simpa using hL)
  · exact own_mk_upper (by simpa using hU)

theorem br8_hasLogBound_natCast [NeZero A] :
    D.HasLogBound u (A : ℝ) (if u = true then (A : ℝ) else 0) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne A)
  refine br8_cases' ?_ (by simpa using hA)
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  have := Real.add_one_le_exp (A : ℝ)
  linarith

theorem br8_hasLogBound_one : D.HasLogBound u (1 : ℝ) 0 :=
  br8_cases (by simp) (by simp)

theorem br8_hasLogBound_exp : D.HasLogBound u (Real.exp c) c :=
  br8_cases (by simp [abs_of_pos (Real.exp_pos c)]) le_rfl

theorem br8_hasLogBound_mul [hF : D.HasLogBound u F l] [hG : D.HasLogBound u G l'] :
    D.HasLogBound u (F * G) (l + l') := by
  have hP : ∀ F l, D.HasLogBound u F l → 0 ≤ F ∨ True := fun _ _ _ => Or.inr trivial
  cases u
  · have h1 : Real.exp l ≤ F := own_out_lower (D := D)
    have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
    exact br8_mk_lower (by
      rw [Real.exp_add]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le ((Real.exp_pos _).trans_le h1).le)
  · have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
    have h2 : |G| ≤ Real.exp l' := own_out_upper (D := D)
    exact own_mk_upper (by
      rw [abs_mul, Real.exp_add]
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le)

theorem br8_hasLogBound_add [hF : D.HasLogBound u F l] [hG : D.HasLogBound u G l'] :
    D.HasLogBound u (F + G) (max l l' + if u = true then 1 else 0) := by
  cases u
  · have h1 : Real.exp l ≤ F := own_out_lower (D := D)
    have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
    refine br8_mk_lower ?_
    simp only [Bool.false_eq_true, ite_false, add_zero]
    have p1 := Real.exp_pos l
    have p2 := Real.exp_pos l'
    rcases le_total l l' with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
    have h2 : |G| ≤ Real.exp l' := own_out_upper (D := D)
    refine own_mk_upper ?_
    simp only [ite_true]
    have e1 : Real.exp l ≤ Real.exp (max l l') := Real.exp_le_exp.2 (le_max_left _ _)
    have e2 : Real.exp l' ≤ Real.exp (max l l') := Real.exp_le_exp.2 (le_max_right _ _)
    have e3 : Real.exp (max l l' + 1) = Real.exp (max l l') * Real.exp 1 := Real.exp_add _ _
    have := br8_two_le_exp_one
    have := Real.exp_pos (max l l')
    calc |F + G| ≤ |F| + |G| := abs_add_le _ _
      _ ≤ 2 * Real.exp (max l l') := by linarith
      _ ≤ Real.exp (max l l') * Real.exp 1 := by nlinarith
      _ = _ := e3.symm

theorem br8_hasLogUpper_inv [hF : D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by
  have h : Real.exp l ≤ F := own_out_lower (D := D)
  have hp : 0 < F := (Real.exp_pos l).trans_le h
  refine own_mk_upper ?_
  rw [abs_of_pos (inv_pos.2 hp), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos l) h

theorem br8_hasLogLower_inv [hF : D.HasLogUpper F l] [hF' : D.HasLogLower F l'] :
    D.HasLogLower F⁻¹ (-l) := by
  have h : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h' : Real.exp l' ≤ F := own_out_lower (D := D)
  have hp : 0 < F := (Real.exp_pos l').trans_le h'
  refine br8_mk_lower ?_
  rw [Real.exp_neg]
  exact inv_anti₀ hp (le_trans (le_abs_self F) h)

theorem br8_hasLogBound_div [hF : D.HasLogBound u F l] [hG : D.HasLogBound u G⁻¹ l'] :
    D.HasLogBound u (F / G) (l + l') := by
  rw [div_eq_mul_inv]; exact br8_hasLogBound_mul

theorem br8_hasLogBound_pow [hF : D.HasLogBound u F l] : D.HasLogBound u (F ^ A) (A * l) := by
  have e : Real.exp (A * l) = Real.exp l ^ A := by
    rw [← Real.exp_nat_mul]
  cases u
  · have h1 : Real.exp l ≤ F := own_out_lower (D := D)
    refine br8_mk_lower ?_
    rw [e]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1 A
  · have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
    refine own_mk_upper ?_
    rw [e, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 A

theorem br8_hasLogBound_sqrt [hF : D.HasLogBound u F l] : D.HasLogBound u √F (l / 2) := by
  have e : Real.exp (l / 2) = √(Real.exp l) := Real.exp_half l
  cases u
  · have h1 : Real.exp l ≤ F := own_out_lower (D := D)
    refine br8_mk_lower ?_
    rw [e]; exact Real.sqrt_le_sqrt h1
  · have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
    refine own_mk_upper ?_
    rw [e, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self F).trans h1)

theorem br8_hasLogUpper_abs [hF : D.HasLogUpper F l] : D.HasLogUpper |F| l :=
  own_mk_upper (by rw [abs_abs]; exact own_out_upper (D := D))

theorem br8_hasLogUpper_of_le_of_nonneg [hF : D.HasLogUpper F l] (e : G ≤ F) (h : 0 ≤ G) :
    D.HasLogUpper G l :=
  own_mk_upper (by
    rw [abs_of_nonneg h]
    exact e.trans ((le_abs_self F).trans (own_out_upper (D := D))))

theorem br8_hasLogUpper_of_le {A B : ℕ} [hA : D.HasLogUpper (A : ℝ) l] (e : B ≤ A) :
    D.HasLogUpper (B : ℝ) l :=
  br8_hasLogUpper_of_le_of_nonneg (F := (A : ℝ)) (Nat.cast_le.2 e) (Nat.cast_nonneg B)

theorem br8_hasLogUpper_sub [hF : D.HasLogUpper F l] [hG : D.HasLogUpper G l'] :
    D.HasLogUpper (F - G) (max l l' + 1) := by
  have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h2 : |G| ≤ Real.exp l' := own_out_upper (D := D)
  refine own_mk_upper ?_
  have e1 : Real.exp l ≤ Real.exp (max l l') := Real.exp_le_exp.2 (le_max_left _ _)
  have e2 : Real.exp l' ≤ Real.exp (max l l') := Real.exp_le_exp.2 (le_max_right _ _)
  have e3 : Real.exp (max l l' + 1) = Real.exp (max l l') * Real.exp 1 := Real.exp_add _ _
  have := br8_two_le_exp_one
  have := Real.exp_pos (max l l')
  calc |F - G| ≤ |F| + |G| := abs_sub _ _
    _ ≤ 2 * Real.exp (max l l') := by linarith
    _ ≤ Real.exp (max l l') * Real.exp 1 := by nlinarith
    _ = _ := e3.symm

theorem br8_hasLogLower_of_le [hF : D.HasLogLower G l'] (e : G ≤ F) : D.HasLogLower F l' :=
  br8_mk_lower ((own_out_lower (D := D)).trans e)

theorem br8_lt_of_hasLogBound {F G l l' : ℝ} (D : Data P) [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale]) :
    F < G := by
  have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
  have h3 : Real.exp l < Real.exp l' := Real.exp_lt_exp.2 e
  exact lt_of_le_of_lt (le_abs_self F) (lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2))

theorem br8_of_mem_Icc {F l' c l : ℝ} (G H : ℝ) [hG : D.HasLogLower G l] [hH : D.HasLogUpper H l']
    (e : F ∈ Icc G H)
    (a : if u = true then l' ≤ c else c ≤ l) : D.HasLogBound u F c := by
  have hg : Real.exp l ≤ G := own_out_lower (D := D)
  have hh : |H| ≤ Real.exp l' := own_out_upper (D := D)
  have gpos : 0 < G := (Real.exp_pos l).trans_le hg
  cases u
  · simp only [Bool.false_eq_true, ite_false] at a
    exact br8_mk_lower ((Real.exp_le_exp.2 a).trans (hg.trans e.1))
  · simp only [ite_true] at a
    refine own_mk_upper ?_
    rw [abs_of_pos (gpos.trans_le e.1)]
    exact e.2.trans ((le_abs_self H).trans (hh.trans (Real.exp_le_exp.2 a)))

/-! ### Les instances propres à `Data` -/

theorem br8_c_pos (P : Parameters) : 0 < P.c := by
  unfold Parameters.c
  have h1 : (0 : ℝ) ≤ ((Parameters.exists_isJetConjugate_generator P).choose : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 * (P.d : ℝ) + 6 := by positivity
  have h3 : (0 : ℝ) ≤ (P.N₀ : ℝ) := Nat.cast_nonneg _
  have h5 : 0 ≤ |chowlaSelbergConst P.d| := abs_nonneg _
  have h4 : 0 ≤ ∑ w ∈ primitiveRoots P.N₀ ℂ,
      |Real.log ‖(Polynomial.cyclotomic P.N₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem br8_logX_pos (D : Data P) : 0 < D.logX := by
  have hc := br8_c_pos P
  obtain ⟨h1, h2, -⟩ := D.scale
  linarith

theorem br8_logX₁_pos (D : Data P) : 0 < D.logX₁ := by
  have := br8_logX_pos D
  obtain ⟨-, -, h3, -⟩ := D.scale
  linarith

theorem br8_logB_pos (D : Data P) : 0 < D.logB := by
  have := br8_logX₁_pos D
  obtain ⟨-, -, -, h4, -⟩ := D.scale
  linarith

theorem br8_hasLogBound_logB (D : Data P) {u : Bool} : D.HasLogBound u D.logB (Real.log D.logB) := by
  have hp := br8_logB_pos D
  refine br8_cases ?_ ?_ <;> simp [Real.exp_log hp, abs_of_pos hp]

theorem br8_hasLogBound_logX₁ (D : Data P) {u : Bool} :
    D.HasLogBound u D.logX₁ (Real.log D.logX₁) := by
  have hp := br8_logX₁_pos D
  refine br8_cases ?_ ?_ <;> simp [Real.exp_log hp, abs_of_pos hp]

theorem br8_hasLogUpper_s (D : Data P) : D.HasLogUpper (D.s : ℝ) (Real.log D.logX₁) := by
  have hp := br8_logX₁_pos D
  have hx := br8_logX_pos D
  obtain ⟨-, -, h3, -⟩ := D.scale
  refine own_mk_upper ?_
  rw [Real.exp_log hp, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith [D.s_le]

theorem br8_hasLogBound_m (D : Data P) {u : Bool} :
    D.HasLogBound u (D.m : ℝ) (D.logX / 2 + if u = true then 2 else 0) := by
  have h := D.m_mem
  have e2 : (2 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  cases u
  · refine br8_mk_lower ?_
    simpa using h.1
  · refine own_mk_upper ?_
    simp only [ite_true]
    have hq := Real.exp_pos (D.logX / 2)
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.exp_add]
    nlinarith [h.2]

theorem br8_hasLogBound_r (D : Data P) {u : Bool} :
    D.HasLogBound u (D.r : ℝ) (5 * D.logX + if u = true then 3 else 0) := by
  have h := D.r_mem
  have e3 : (3 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  cases u
  · refine br8_mk_lower ?_
    simpa using h.1
  · refine own_mk_upper ?_
    simp only [ite_true]
    have hq := Real.exp_pos (5 * D.logX)
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.exp_add]
    nlinarith [h.2]

theorem br8_hasLogUpper_c (D : Data P) : D.HasLogUpper P.c (Real.log D.logB) := by
  have hc := br8_c_pos P
  have hp := br8_logB_pos D
  obtain ⟨h1, -⟩ := D.scale
  refine own_mk_upper ?_
  rw [abs_of_pos hc]
  have h2 : Real.log D.logB ≤ Real.log D.logB := le_rfl
  have : P.c ≤ Real.log D.logB := by linarith
  have h3 : Real.log D.logB ≤ Real.exp (Real.log D.logB) := by
    have := Real.add_one_le_exp (Real.log D.logB); linarith
  rw [Real.exp_log hp]
  have h4 : Real.log D.logB ≤ D.logB := Real.log_le_self hp.le
  linarith


end HasLog

/-! ### Partie 2b : `exists_data` -/
section ExistsData
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField Topology



theorem br8_exists_mul_principal {K} [Field K] [NumberField K] {I J : Fin (classNumber K + 1) → FinPlace
  K} (H : ∀ i, ((I i).1 * (J i).1).IsPrincipal) : ∃ i j, i ≠ j ∧ ((I i).1 * (J j).1).IsPrincipal := by
  -- la classe de l'idéal d'une place finie
  let c : FinPlace K → ClassGroup (𝓞 K) := fun v => mk0 ⟨(v.1 : Ideal (𝓞 K)), mem_nonZeroDivisors_of_ne_zero v.3⟩
  have key : ∀ v w : FinPlace K, (v.1 * w.1).IsPrincipal ↔ c v * c w = 1 := by
    intro v w
    rw [← map_mul, mk0_eq_one_iff]
    rfl
  have hc : Fintype.card (ClassGroup (𝓞 K)) < Fintype.card (Fin (classNumber K + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (I i)) (by simpa using hc)
  refine ⟨i, j, hij, (key _ _).2 ?_⟩
  have hj : c (I j) * c (J j) = 1 := (key _ _).1 (H j)
  simpa only [hcij] using hj

theorem br8_map_lt_pow {d : ℕ} : ∀ {n : ℕ} (x : Fin n → ℕ), (∀ i, x i < d) → map d x < d ^ n
  | 0, x, _ => by simp [Behrend.map]
  | n + 1, x, hx => by
    have ih := br8_map_lt_pow (n := n) (x ∘ Fin.succ) (fun i => hx _)
    rw [Behrend.map_succ']
    have h0 := hx 0
    calc x 0 + map d (x ∘ Fin.succ) * d < d + map d (x ∘ Fin.succ) * d := by omega
      _ = (map d (x ∘ Fin.succ) + 1) * d := by ring
      _ ≤ d ^ n * d := Nat.mul_le_mul_right d ih
      _ = d ^ (n + 1) := (pow_succ _ _).symm

theorem br8_exists_three_term_free {G H} [CommGroup G] [CommGroup H] (φ : G →* H) c g (n M L : ℕ)
    (hL : 0 < L) (h : (L * M) ^ n ≤ orderOf (φ g)) : ∃ T, (∀ σ ∈ T, ∃ e, σ = c * g ^ e) ∧
    (M ^ n / (n * M ^ 2) : ℝ) ≤ #T ∧ ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T, φ
    (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1 := by
  obtain ⟨k, hk⟩ := exists_large_sphere n M
  have hMB : M ≤ L * M := Nat.le_mul_of_pos_left M hL
  -- exposant d'un point : strictement sous l'ordre de `φ g`
  have hlt : ∀ x : Fin n → ℕ, (∀ i, x i < L * M) → map (L * M) x < orderOf (φ g) :=
    fun x hx => lt_of_lt_of_le (br8_map_lt_pow x hx) h
  have hbox : ∀ x ∈ sphere n M k, ∀ i, x i < L * M := fun x hx i =>
    lt_of_lt_of_le (mem_box.1 (sphere_subset_box hx) i) hMB
  -- deux exposants égaux sous l'ordre : égalité des vecteurs
  have hinj : ∀ x y : Fin n → ℕ, (∀ i, x i < L * M) → (∀ i, y i < L * M) →
      (φ g) ^ map (L * M) x = (φ g) ^ map (L * M) y → x = y := by
    intro x y hx hy e
    exact map_injOn hx hy (pow_injOn_Iio_orderOf (hlt x hx) (hlt y hy) e)
  let f : (Fin n → ℕ) → G := fun x => c * g ^ map (L * M) x
  have hf : Set.InjOn f (sphere n M k : Set (Fin n → ℕ)) := by
    intro x hx y hy e
    have e1 : g ^ map (L * M) x = g ^ map (L * M) y := mul_left_cancel e
    refine hinj x y (hbox x hx) (hbox y hy) ?_
    rw [← map_pow, ← map_pow, e1]
  refine ⟨(sphere n M k).image f, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨x, _, rfl⟩ := mem_image.1 hσ
    exact ⟨_, rfl⟩
  · rw [card_image_of_injOn hf]
    simpa using hk
  · intro i j hi hij hjL σ hσ τ hτ ρ hρ E
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hσ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hτ
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hρ
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    have ht : 0 < t := by omega
    -- le quotient de deux éléments de la forme c g^e
    have hq : ∀ a b : ℕ, φ (c * g ^ a / (c * g ^ b)) = φ g ^ a / φ g ^ b := by
      intro a b
      rw [mul_div_mul_left_eq_div, map_div, map_pow, map_pow]
    rw [hq, hq] at E
    set x := φ g with hx
    set a := map (L * M) v
    set b := map (L * M) u
    set c' := map (L * M) w
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      div_eq_div_iff_mul_eq_mul, ← pow_add, ← pow_add] at E
    have E2 : x ^ (a * (i + t)) = x ^ (c' * i + b * t) := by
      refine mul_right_cancel (b := x ^ (b * i)) ?_
      rw [← pow_add, ← pow_add]
      rw [E]
      congr 1
      ring
    -- les deux membres sont des exposants de points de la boîte de côté `L * M`
    have hvbox : ∀ l, ((i + t) • v) l < L * M := by
      intro l
      have h1 := mem_box.1 (sphere_subset_box hv) l
      simp only [Pi.smul_apply, smul_eq_mul]
      have : (i + t) * v l < (i + t) * M := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h2 : (i + t) * M ≤ L * M := Nat.mul_le_mul_right M hjL
      omega
    have hwbox : ∀ l, (i • w + t • u) l < L * M := by
      intro l
      have h1 := mem_box.1 (sphere_subset_box hw) l
      have h2 := mem_box.1 (sphere_subset_box hu) l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e1 : i * w l < i * M := Nat.mul_lt_mul_of_pos_left h1 hi
      have e2 : t * u l < t * M := Nat.mul_lt_mul_of_pos_left h2 ht
      have e3 : (i + t) * M ≤ L * M := Nat.mul_le_mul_right M hjL
      nlinarith
    have hvec : (i + t) • v = i • w + t • u := by
      refine hinj _ _ hvbox hwbox ?_
      rw [map_nsmul, map_add, map_nsmul, map_nsmul]
      rw [show a * (i + t) = (i + t) * a from mul_comm _ _,
        show c' * i + b * t = i * c' + t * b by ring] at E2
      simpa only [smul_eq_mul] using E2
    -- somme des carrés : `∑ (w − u)² = 0`
    have hv2 : ∑ l, v l ^ 2 = k := (mem_filter.1 hv).2
    have hw2 : ∑ l, w l ^ 2 = k := (mem_filter.1 hw).2
    have hu2 : ∑ l, u l ^ 2 = k := (mem_filter.1 hu).2
    have hcomp : ∀ l, ((i : ℤ) + t) * v l = i * w l + t * u l := by
      intro l
      have := congrFun hvec l
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
      exact_mod_cast this
    have hsq : ∀ l, (((i : ℤ) + t) * v l) ^ 2 =
        (i + t) * (i * (w l) ^ 2 + t * (u l) ^ 2) - i * t * ((w l : ℤ) - u l) ^ 2 := by
      intro l
      rw [hcomp l]; ring
    have hS : (i : ℤ) * t * ∑ l, ((w l : ℤ) - u l) ^ 2 = 0 := by
      have e1 : ∑ l, (((i : ℤ) + t) * v l) ^ 2 = ((i : ℤ) + t) ^ 2 * k := by
        have : ∑ l, (((i : ℤ) + t) * v l) ^ 2 = ((i : ℤ) + t) ^ 2 * ∑ l, ((v l : ℕ) : ℤ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [this]; congr 1; exact_mod_cast hv2
      have e2 : ∑ l, (((i : ℤ) + t) * v l) ^ 2 = ((i : ℤ) + t) * (i * k + t * k)
          - i * t * ∑ l, ((w l : ℤ) - u l) ^ 2 := by
        rw [Finset.sum_congr rfl fun l _ => hsq l, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have a1 : ∑ l, ((w l : ℕ) : ℤ) ^ 2 = k := by exact_mod_cast hw2
        have a2 : ∑ l, ((u l : ℕ) : ℤ) ^ 2 = k := by exact_mod_cast hu2
        rw [a1, a2]
      nlinarith [e1, e2]
    have hS0 : ∑ l, ((w l : ℤ) - u l) ^ 2 = 0 := by
      have hp : (0 : ℤ) < i * t := by positivity
      rcases mul_eq_zero.1 hS with h0 | h0
      · exact absurd h0 hp.ne'
      · exact h0
    have hwu : ∀ l, w l = u l := by
      intro l
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg ((w l : ℤ) - u l))).1 hS0 l
        (Finset.mem_univ l)
      have : (w l : ℤ) - u l = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
      omega
    have hvu : v = u := by
      funext l
      have h1 := hcomp l
      rw [hwu l] at h1
      have h2 : ((i : ℤ) + t) * v l = (i + t) * u l := by rw [h1]; ring
      have hpos : ((i : ℤ) + t) ≠ 0 := by positivity
      have := mul_left_cancel₀ hpos h2
      exact_mod_cast this
    subst hvu
    simp only [f, div_self', map_one]



theorem br8_places (P : Parameters) {s p : ℕ} (hp : p.Prime) (hm : p ≡ 1 [MOD P.N₁ s * P.d]) :
    ∃ I J : FinPlace P.K, I.q = p ∧ J.q = p ∧
      Ideal.span {(p : 𝓞 P.K)} = I.asIdeal * J.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem P.K p
  have hchi := Parameters.chiK_eq_one_of_modEq_one (P := P) (s := s) hm
  have hq : w.q = p := by
    refine (q_eq_iff_legendreSym_ne_neg_one w hw).2 ?_
    rw [hchi]; decide
  obtain ⟨J, -, h | ⟨h1, h2, h3⟩⟩ := prime_inert_or_eq_mul w hw
  · exfalso
    have h2 : w.q = p ^ 2 := h.2
    rw [hq] at h2
    have := hp.one_lt
    nlinarith
  · exact ⟨w, J, h1, h2, h3⟩



theorem br8_s_le {y : ℝ} {o : ℕ} (a2 : 2 ≤ y) (m1 : (2:ℝ) ^ o ≤ Real.exp (y / 2)) :
    (((o + 1) * 22 : ℕ) : ℝ) ≤ 32 * y := by
  have h1 : (o : ℝ) * Real.log 2 ≤ y / 2 := by
    have := Real.log_le_log (by positivity) m1
    rwa [Real.log_pow, Real.log_exp] at this
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have ho : (0 : ℝ) ≤ o := Nat.cast_nonneg o
  push_cast
  nlinarith

/-- `W^i ≤ W^j` pour `1 ≤ W`. -/
theorem br8_pow_mono {W : ℝ} (hW : 1 ≤ W) {i j : ℕ} (h : i ≤ j) : W ^ i ≤ W ^ j :=
  pow_le_pow_right₀ hW h

theorem br8_numeric (P : Parameters) {ε y : ℝ} {n : ℕ} (W : ℝ) (hW : W = Real.exp (ε / 6 * y))
    (e0 : 0 < ε) (e1 : ε < 1 / 100)
    (h : 99 * (P.N₀ : ℝ) * P.d < n * (ε / 6)) (n0 : 6 < n)
    (h3 : 1e12 * y ^ 2 ≤ W) (lx : 1 ≤ y) (a2 : 2 ≤ y) (s : ℕ) (s8 : (s : ℝ) ≤ 32 * y) :
    ((P.N₀ : ℝ) * P.d) ^ ((s + 6) * 2) ≤ W ^ n := by
  have hy : 0 < y := by linarith
  have hd : (1 : ℝ) ≤ (P.N₀ : ℝ) * P.d := by
    have h1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne P.N₀)
    have h2 : (1 : ℝ) ≤ P.d := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 P.d_prime.ne_zero)
    nlinarith
  set q : ℝ := (P.N₀ : ℝ) * P.d with hq
  have hq0 : 0 < q := by linarith
  have hlogq : Real.log q ≤ q := by
    have := Real.log_le_sub_one_of_pos hq0; linarith
  have hlog : (((s + 6) * 2 : ℕ) : ℝ) * Real.log q ≤ n * (ε / 6 * y) := by
    have hl0 : 0 ≤ Real.log q := Real.log_nonneg hd
    have hq' : 99 * q ≤ n * (ε / 6) := by
      have : 99 * (P.N₀ : ℝ) * P.d = 99 * q := by rw [hq]; ring
      linarith
    push_cast
    have e1' : ((s : ℝ) + 6) * 2 ≤ 76 * y := by nlinarith
    have e2' : (((s : ℝ) + 6) * 2) * Real.log q ≤ (76 * y) * q := by
      calc (((s : ℝ) + 6) * 2) * Real.log q ≤ (76 * y) * Real.log q :=
            mul_le_mul_of_nonneg_right e1' hl0
        _ ≤ (76 * y) * q := mul_le_mul_of_nonneg_left hlogq (by linarith)
    nlinarith
  have hWpos : 0 < W := by rw [hW]; exact Real.exp_pos _
  have := Real.exp_le_exp.2 hlog
  calc q ^ ((s + 6) * 2) = Real.exp (((s + 6) * 2 : ℕ) * Real.log q) := by
        rw [Real.exp_nat_mul, Real.exp_log hq0]
    _ ≤ Real.exp (n * (ε / 6 * y)) := this
    _ = W ^ n := by rw [hW, ← Real.exp_nat_mul]


theorem br8_pow3_log_le (s : ℕ) : 3 ^ (Nat.log 3 s + 5) ≤ 243 * s ∨ s = 0 := by
  rcases Nat.eq_zero_or_pos s with h | h
  · exact Or.inr h
  · left
    have := Nat.pow_log_le_self 3 h.ne'
    calc 3 ^ (Nat.log 3 s + 5) = 3 ^ (Nat.log 3 s) * 243 := by rw [pow_add]; norm_num
      _ ≤ s * 243 := Nat.mul_le_mul_right 243 this
      _ = 243 * s := mul_comm _ _

theorem br8_core (P : Parameters) {ε y : ℝ} {n : ℕ} (e0 : 0 < ε) (e1 : ε < 1 / 100)
    (h : 99 * (P.N₀ : ℝ) * P.d < n * (ε / 6)) (n0 : 6 < n)
    (hg : ∀ k > 1, ((P.N₀ : ℝ) * P.d) ^ k ≤ (Real.exp (ε / 6 * y)) ^ n →
      ∀ U ∈ Set.Icc (Real.exp (ε / 6 * y)) ((Real.exp (ε / 6 * y)) ^ n),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD (P.N₀ * P.d) ^ k] ∧
          Real.log p ∈ Set.Icc U (U + Real.exp (ε / 6 * y)))
    (h3 : 1e12 * y ^ 2 ≤ Real.exp (ε / 6 * y))
    (hL : ((P.N₀ : ℝ) * 8019 + 2) * 10368 ^ n * y ^ (n + 1) ≤ Real.exp (ε / 6 * y))
    (lx : 1 ≤ y) (h5 : 2 * (classNumber P.K : ℝ) + 1e6 ≤ Real.exp (ε / 6 * y)) (a2 : 2 ≤ y)
    (hf : 1e12 * P.c ≤ ε / 6 * y) (hC : 8019 * 2 ^ n * n * y ≤ Real.exp (ε / 6 * y)) :
    ∃ D : Data P, D.logX = y ∧ D.logX₁ = Real.exp (ε / 6 * y) ∧ (1e6 * y) ^ 2 ≤ D.logX₁ ∧
      Real.log D.logB = ε * y ∧ (towerDeg D.s : ℝ) / D.logB ≤ #D.thick := by
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (ε / 6 * y) := ⟨_, rfl⟩
  rw [← hW] at hg h3 hL h5 hC ⊢
  have hy : 0 < y := by linarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hW12 : 1e12 ≤ W := by nlinarith
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  -- les deux puissances qui encadrent `exp (y/2)` et `exp (5y)`
  obtain ⟨o, m1, m2⟩ := exists_nat_pow_near (Real.one_le_exp (by linarith : 0 ≤ y / 2))
    (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨e, r1, r2⟩ := exists_nat_pow_near (Real.one_le_exp (by linarith : 0 ≤ 5 * y))
    (by norm_num : (1 : ℝ) < 3)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = (o + 1) * 22 := ⟨_, rfl⟩
  have s8 : (s : ℝ) ≤ 32 * y := by rw [hs]; exact br8_s_le a2 m1
  have s22 : 22 ≤ s := by rw [hs]; omega
  have hs6 : ((P.N₀ : ℝ) * P.d) ^ ((s + 6) * 2) ≤ W ^ n := br8_numeric P W hW e0 e1 h n0 h3 lx a2 s s8
  -- `W ≤ 2^s`
  have h2s : W ≤ (2 : ℝ) ^ s := by
    have h1 : Real.exp (y / 2) ^ 22 ≤ ((2 : ℝ) ^ (o + 1)) ^ 22 :=
      pow_le_pow_left₀ (Real.exp_pos _).le m2.le 22
    have h2 : Real.exp (y / 2) ^ 22 = Real.exp (11 * y) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3' : W ≤ Real.exp (11 * y) := by
      rw [hW]; exact Real.exp_le_exp.2 (by nlinarith)
    calc W ≤ Real.exp (11 * y) := h3'
      _ = Real.exp (y / 2) ^ 22 := h2.symm
      _ ≤ ((2 : ℝ) ^ (o + 1)) ^ 22 := h1
      _ = (2 : ℝ) ^ s := by rw [hs, ← pow_mul]
  -- `2 ≤ N₀ d`
  have hNd : (2 : ℝ) ≤ (P.N₀ : ℝ) * P.d := by
    have h1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne P.N₀)
    have h2 : (2 : ℝ) ≤ P.d := by exact_mod_cast P.d_prime.two_le
    nlinarith
  have hs5 : (2 : ℝ) ^ s ≤ W ^ n := by
    calc (2 : ℝ) ^ s ≤ 2 ^ ((s + 6) * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((P.N₀ : ℝ) * P.d) ^ ((s + 6) * 2) := pow_le_pow_left₀ (by norm_num) hNd _
      _ ≤ W ^ n := hs6
  -- l'entier `k`
  obtain ⟨k, k1, k2⟩ := exists_nat_pow_near (x := (2 : ℝ) ^ s / W) (y := (2 : ℝ) ^ n)
    ((one_le_div hW0).2 h2s) (one_lt_pow₀ (by norm_num) (by omega))
  -- les premiers de la fenêtre
  have hg' : ∀ U ∈ Set.Icc W (W ^ n), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD ((P.N₀ * P.d) ^ (s + 6)) ^ 2] ∧ Real.log p ∈ Set.Icc U (U + W) := by
    intro U hU
    have := hg ((s + 6) * 2) (by omega) hs6 U hU
    rwa [pow_mul] at this
  have hi : ∀ i : Fin (classNumber P.K + 1), ∃ p : ℕ, p.Prime ∧
      p ≡ 1 [MOD ((P.N₀ * P.d) ^ (s + 6)) ^ 2] ∧
      10 * W ^ 6 + 2 * (i : ℕ) * W ≤ Real.log p ∧ Real.log p ≤ 10 * W ^ 6 + 2 * (i : ℕ) * W + W := by
    intro i
    have hiR : ((i : ℕ) : ℝ) ≤ classNumber P.K := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hiW : 2 * ((i : ℕ) : ℝ) * W ≤ W ^ 2 := by nlinarith
    have hw6 : W ^ 2 ≤ W ^ 6 := br8_pow_mono hW1 (by norm_num)
    have hw7 : 11 * W ^ 6 ≤ W ^ 7 := by
      have : W ^ 7 = W ^ 6 * W := pow_succ _ _
      nlinarith [pow_pos hW0 6]
    have hwn : W ^ 7 ≤ W ^ n := br8_pow_mono hW1 (by omega)
    have hw1 : W ≤ W ^ 6 := by simpa using br8_pow_mono hW1 (by norm_num : 1 ≤ 6)
    obtain ⟨p, hp, hm, hl, hu⟩ := hg' (10 * W ^ 6 + 2 * ((i : ℕ) : ℝ) * W) ⟨by nlinarith, by nlinarith⟩
    exact ⟨p, hp, hm, hl, hu⟩
  choose p hp hm l u using hi
  have hN : ∀ i, p i ≡ 1 [MOD P.N₁ s * P.d] := fun i =>
    (hm i).of_dvd ((Parameters.N₁_mul_d_dvd_M_omega (P := P) (s := s)).trans
      (dvd_pow_self _ two_ne_zero))
  -- deux places au-dessus de chaque premier
  choose I J nI nJ eJ using fun i => br8_places P (hp i) (hN i)
  obtain ⟨i, j, ne, α, hα⟩ := br8_exists_mul_principal (I := I) (J := J) (⟨_, eJ · |>.symm⟩)
  -- la famille épaisse (Behrend dans le groupe des places)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = P.N₀ * 3 ^ (Nat.log 3 s + 5) := ⟨_, rfl⟩
  have hcop : IsCoprime ((M : ℤ) + 1) (P.N₀ : ℤ) :=
    ⟨1, -(3 ^ (Nat.log 3 s + 5) : ℤ), by rw [hM]; push_cast; ring⟩
  have hpl : ∀ {m : ℕ} {d : m ∣ P.N₁ s},
      ((P.placeClass d (P.placeOfInt s ((M : ℤ) + 1)) : (ZMod m)ˣ) : ZMod m) = (((M : ℤ) + 1 : ℤ) : ZMod m) :=
    fun {m d} => by simpa using Parameters.placeClass_placeOfInt (P := P) (s := s) hcop (m := m) (d := d)
  have hord0 : 0 < orderOf (P.placeClass (P.two_pow_dvd_N₁ (s := s)) (P.placeOfInt s ((M : ℤ) + 1))) :=
    orderOf_pos _
  have hM1 : 1 < ((M : ℤ) + 1).natAbs := by
    have h1 : 0 < P.N₀ := Nat.pos_of_ne_zero (NeZero.ne P.N₀)
    have h2 : 0 < 3 ^ (Nat.log 3 s + 5) := by positivity
    have h3' : 0 < M := by rw [hM]; exact Nat.mul_pos h1 h2
    omega
  have hpow := two_pow_le_of_pow_eq_one (q := (M : ℤ) + 1) hM1 hord0 (by
    have := Units.ext_iff.1 (pow_orderOf_eq_one
      (P.placeClass (P.two_pow_dvd_N₁ (s := s)) (P.placeOfInt s ((M : ℤ) + 1))))
    rw [Units.val_pow_eq_pow_val, hpl] at this
    simpa using this)
  -- la borne `(324 s 2^k)^n ≤ ordre`
  have hMle : (M : ℝ) ≤ 7776 * P.N₀ * y := by
    have h243 : 3 ^ (Nat.log 3 s + 5) ≤ 243 * s := (br8_pow3_log_le s).resolve_right (by omega)
    have h1 : (M : ℝ) ≤ P.N₀ * (243 * s) := by
      rw [hM]; push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h243) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ P.N₀ := Nat.cast_nonneg _
    nlinarith
  have hkey : ((M : ℝ) + 2) * (((324 * s * 2 ^ k : ℕ) : ℝ)) ^ n ≤ 2 ^ s := by
    have hA : ((2 : ℝ) ^ n) ^ k = ((2 : ℝ) ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hk1 : ((2 : ℝ) ^ k) ^ n * W ≤ 2 ^ s := by
      rw [← hA]; exact (le_div_iff₀ hW0).1 k1
    have hs324 : (324 * (s : ℝ)) ^ n ≤ (10368 * y) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have hN0 : (0 : ℝ) ≤ P.N₀ := Nat.cast_nonneg _
    have hM2 : (M : ℝ) + 2 ≤ ((P.N₀ : ℝ) * 8019 + 2) * y := by nlinarith
    have hmain : ((M : ℝ) + 2) * (324 * (s : ℝ)) ^ n ≤ W := by
      calc ((M : ℝ) + 2) * (324 * (s : ℝ)) ^ n
          ≤ (((P.N₀ : ℝ) * 8019 + 2) * y) * (10368 * y) ^ n :=
            mul_le_mul hM2 hs324 (by positivity) (by positivity)
        _ = ((P.N₀ : ℝ) * 8019 + 2) * 10368 ^ n * y ^ (n + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ W := hL
    push_cast
    calc ((M : ℝ) + 2) * (324 * (s : ℝ) * 2 ^ k) ^ n
        = (((M : ℝ) + 2) * (324 * (s : ℝ)) ^ n) * ((2 : ℝ) ^ k) ^ n := by rw [mul_pow]; ring
      _ ≤ W * ((2 : ℝ) ^ k) ^ n := mul_le_mul_of_nonneg_right hmain (by positivity)
      _ ≤ 2 ^ s := by linarith
  have hord : (324 * s * 2 ^ k) ^ n ≤
      orderOf (P.placeClass (P.two_pow_dvd_N₁ (s := s)) (P.placeOfInt s ((M : ℤ) + 1))) := by
    have h1 : (M + 1 + 1) * (324 * s * 2 ^ k) ^ n ≤ 2 ^ s := by exact_mod_cast hkey
    have h2 : 2 ^ s ≤ (M + 1 + 1) *
        orderOf (P.placeClass (P.two_pow_dvd_N₁ (s := s)) (P.placeOfInt s ((M : ℤ) + 1))) := by
      have e : ((M : ℤ) + 1).natAbs = M + 1 := by omega
      rw [e] at hpow; exact hpow
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by omega)
  obtain ⟨T, t1, t2, t⟩ := br8_exists_three_term_free
    (P.placeClass (P.two_pow_dvd_N₁ (s := s))) (P.placeOfInt s (-1)) (P.placeOfInt s ((M : ℤ) + 1))
    n (2 ^ k) (324 * s) (by omega) hord
  -- la suite des premiers est strictement croissante
  have hmono : StrictMono p := by
    refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
    have h1 := u a.castSucc
    have h2 := l a.succ
    have hlt : Real.log (p a.castSucc) < Real.log (p a.succ) := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      push_cast at h2
      nlinarith
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (hp _).pos)
      (by exact_mod_cast (hp _).pos)).1 hlt
  have hlogW : Real.log W = ε / 6 * y := by rw [hW, Real.log_exp]
  have hlog6 : Real.log (W ^ 6) = ε * y := by
    rw [Real.log_pow, hlogW]; push_cast; ring
  have hs8' : (s : ℝ) ≤ 32 * y := s8
  have hEy : ε * y ≤ y / 100 := by nlinarith
  have hij : ![i, j] 0 = i ∧ ![i, j] 1 = j := ⟨rfl, rfl⟩
  have hinjij : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; exact ne (by simpa using hab)) | (exfalso; exact ne (by simpa using hab.symm))
  refine ⟨⟨y, W ^ 6, W, s, 2 ^ (o + 1), 3 ^ (e + 1), hs8', T, p ∘ ![i, j], α, ?scale, ?mmem, ?rmem,
    ⟨o, rfl, hs⟩, ⟨e, rfl⟩, ?thick, t, ?gprime, ?gmod, ?gdvd, ?ginj, ?gmem, ?norm, ?window⟩,
    rfl, rfl, ?c4, ?c5, ?c6⟩
  case scale =>
    rw [hlog6]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · have : W ≤ W ^ 6 := by simpa using br8_pow_mono hW1 (by norm_num : 1 ≤ 6)
      have h5' : W ^ 6 = W * W ^ 5 := by ring
      have h6 : W ≤ W ^ 5 := by simpa using br8_pow_mono hW1 (by norm_num : 1 ≤ 5)
      nlinarith
    · rw [hlogW]; nlinarith
  case mmem =>
    refine ⟨?_, ?_⟩
    · exact_mod_cast m2.le
    · push_cast; rw [pow_succ]; nlinarith [m1]
  case rmem =>
    refine ⟨?_, ?_⟩
    · exact_mod_cast r2.le
    · push_cast; rw [pow_succ]; nlinarith [r1]
  case thick =>
    intro m d hm0 σ hσ
    obtain ⟨c, hc⟩ := t1 σ hσ
    have hneg : (((P.placeClass d (P.placeOfInt s (-1))) : (ZMod m)ˣ) : ZMod m) = ((-1 : ℤ) : ZMod m) := by
      simpa using Parameters.placeClass_placeOfInt (P := P) (s := s) (ν := (-1 : ℤ))
        (isCoprime_one_left.neg_left) (m := m) (d := d)
    have hMn : ((M : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff M m).2 (by rw [hM]; exact hm0)
    rw [hc]
    refine Units.ext ?_
    have hone : (((M : ℤ) + 1 : ℤ) : ZMod m) = 1 := by push_cast; rw [hMn]; simp
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hneg, hpl, hone]; simp
  case gprime =>
    intro a; exact hp _
  case gmod =>
    intro a; exact hN _
  case gdvd =>
    intro a
    exact (hm _).symm.dvd'
  case ginj =>
    exact hmono.injective.comp hinjij
  case gmem =>
    intro a
    have hpos : (0 : ℝ) < p (![i, j] a) := by exact_mod_cast (hp _).pos
    have hl := l (![i, j] a)
    have hu := u (![i, j] a)
    have hi : (2 * (((![i, j] a : Fin _) : ℕ) : ℝ) * W + W) ≤ W ^ 6 := by
      have hiR : (((![i, j] a : Fin _) : ℕ) : ℝ) ≤ classNumber P.K := by
        exact_mod_cast Nat.lt_succ_iff.1 (![i, j] a).2
      have hw2 : W ^ 2 ≤ W ^ 6 := br8_pow_mono hW1 (by norm_num)
      nlinarith
    have e10 : Real.exp (W ^ 6) ^ 10 = Real.exp (10 * W ^ 6) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have e11 : Real.exp (W ^ 6) ^ 11 = Real.exp (11 * W ^ 6) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hi0 : (0 : ℝ) ≤ (((![i, j] a : Fin _) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩
    · rw [e10]; exact (Real.le_log_iff_exp_le hpos).1 (by nlinarith)
    · rw [e11]; exact (Real.log_le_iff_le_exp hpos).1 (by nlinarith)
  case norm =>
    have e := absNorm_span_eq_mul_star (d := P.d) α
    have hα' : (Ideal.span {α} : Ideal (𝓞 P.K)) = (I i).asIdeal * (J j).asIdeal := hα.symm
    have hab : Ideal.absNorm (Ideal.span {α} : Ideal (𝓞 P.K)) = p i * p j := by
      rw [hα', map_mul]
      exact congrArg₂ (· * ·) (nI i) (nJ j)
    show α * star α = ((p i : ℕ) : 𝓞 P.K) * ((p j : ℕ) : 𝓞 P.K)
    rw [← e, hab]
    push_cast
    rfl
  case window =>
    intro U hU
    have hW6 : W ≤ W ^ 6 := by simpa using br8_pow_mono hW1 (by norm_num : 1 ≤ 6)
    have hWU : W ≤ U := by nlinarith [hU.1, pow_pos hW0 6]
    obtain ⟨q, hq, hqm, hql⟩ := hg' U ⟨hWU, hU.2.trans hs5⟩
    have hsq : √(W ^ 6) = W ^ 3 := by
      rw [show W ^ 6 = (W ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
    have hW3 : W ≤ W ^ 3 := by simpa using br8_pow_mono hW1 (by norm_num : 1 ≤ 3)
    refine ⟨q, hq, hqm, hql.1, ?_⟩
    rw [hsq]; linarith [hql.2]
  case c4 => nlinarith [h3]
  case c5 => exact hlog6
  case c6 =>
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ k := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hAdef]; positivity
    have hh : ((2 : ℝ) ^ n) ^ k = A ^ n := by rw [hAdef, ← pow_mul, ← pow_mul, mul_comm]
    have hA1 : A ^ n * W ≤ 2 ^ s := by rw [← hh]; exact (le_div_iff₀ hW0).1 k1
    have hA2 : (2 : ℝ) ^ s ≤ A ^ n * 2 ^ n * W := by
      have h1 := (div_lt_iff₀ hW0).1 k2
      rw [pow_succ, hh] at h1
      exact h1.le
    have hWgt : 1 < W := by linarith
    have hAW : A < W := by
      have h1 : A ^ n < W ^ n := by
        calc A ^ n = ((2 : ℝ) ^ n) ^ k := hh.symm
          _ ≤ 2 ^ s / W := k1
          _ ≤ W ^ n / W := div_le_div_of_nonneg_right hs5 hW0.le
          _ < W ^ n := div_lt_self (pow_pos hW0 n) hWgt
      exact lt_of_pow_lt_pow_left₀ n hW0.le h1
    have hAW' := hAW.le
    have htw : (towerDeg s : ℝ) ≤ 243 * s * 2 ^ s := by
      have h243 : 3 ^ (Nat.log 3 s + 5) ≤ 243 * s := (br8_pow3_log_le s).resolve_right (by omega)
      have : towerDeg s ≤ 243 * s * 2 ^ s := by
        unfold towerDeg; exact Nat.mul_le_mul_right _ h243
      exact_mod_cast this
    have hq : 243 * (s : ℝ) * 2 ^ n * n ≤ W := by
      have hp0 : (0 : ℝ) ≤ 2 ^ n * n := by positivity
      have h1 : 243 * (s : ℝ) * (2 ^ n * n) ≤ 243 * (32 * y) * (2 ^ n * n) := by
        have := mul_le_mul_of_nonneg_right s8 hp0
        nlinarith
      nlinarith
    have t2' : A ^ n / (n * A ^ 2) ≤ #T := by
      rw [hAdef]; push_cast at t2; exact t2
    refine le_trans ?_ t2'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ (pow_pos hW0 6) (by positivity)]
    calc (towerDeg s : ℝ) * (n * A ^ 2) ≤ (243 * s * 2 ^ s) * (n * A ^ 2) :=
          mul_le_mul_of_nonneg_right htw (by positivity)
      _ ≤ (243 * s * (A ^ n * 2 ^ n * W)) * (n * A ^ 2) := by gcongr
      _ = A ^ n * W * (243 * s * 2 ^ n * n) * A ^ 2 := by ring
      _ ≤ A ^ n * W * W * W ^ 2 := by gcongr
      _ = A ^ n * W ^ 4 := by ring
      _ ≤ A ^ n * W ^ 6 := mul_le_mul_of_nonneg_left (br8_pow_mono hW1 (by norm_num)) (by positivity)


/-- Énoncé de `exists_data` (New/Data/DataExist.lean). -/
theorem own_exists_data (P : Parameters) {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧ Real.log D.x₁ = x ^ (ε / 6) ∧
      (1e6 * Real.log x) ^ 2 ≤ Real.log D.x₁ ∧ Real.log (Real.log D.b) = ε * Real.log x ∧
      towerDeg D.s / Real.log D.b ≤ #D.thick := by
  have e0' : 0 < ε := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (99 * P.N₀ * P.d / (ε / 6) ⊔ 6)
  have hn1 : 99 * (P.N₀ : ℝ) * P.d / (ε / 6) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : (6 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn2' : 6 < n := by exact_mod_cast hn2
  have hh : 99 * (P.N₀ : ℝ) * P.d < n * (ε / 6) := (div_lt_iff₀ e0).1 hn1
  -- les croissances comparées
  have hE : ∀ m : ℕ, Tendsto (fun y : ℝ => Real.exp (ε / 6 * y) / y ^ m) atTop atTop := fun m => by
    simpa using tendsto_exp_mul_div_rpow_atTop (m : ℝ) (ε / 6) e0
  have ev : ∀ (m : ℕ) (c : ℝ), ∀ᶠ y : ℝ in atTop, 0 < y → c * y ^ m ≤ Real.exp (ε / 6 * y) := by
    intro m c
    filter_upwards [(hE m).eventually_ge_atTop c] with y hy hy0
    exact (le_div_iff₀ (pow_pos hy0 m)).1 hy
  haveI : NeZero (P.N₀ * P.d) := ⟨mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero⟩
  have h4 : 4 ∣ P.N₀ * P.d := Dvd.dvd.mul_right ((by norm_num : 4 ∣ 18480).trans P.dvd_N₀) _
  have hexp : Tendsto (fun y : ℝ => Real.exp (ε / 6 * y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop e0)
  have hprime := hexp.eventually (exists_prime_modEq_one_log_mem (P.N₀ * P.d) n h4)
  have hlin : Tendsto (fun y : ℝ => ε / 6 * y) atTop atTop := tendsto_id.const_mul_atTop e0
  rw [← Real.map_exp_atTop, eventually_map]
  filter_upwards [hprime, ev 2 1e12, ev (n + 1) (((P.N₀ : ℝ) * 8019 + 2) * 10368 ^ n),
    eventually_ge_atTop (1 : ℝ), ev 0 (2 * (classNumber P.K : ℝ) + 1e6), Ioi_mem_atTop (0 : ℝ),
    eventually_ge_atTop (2 : ℝ), hlin.eventually_ge_atTop (1e12 * P.c),
    ev 1 (8019 * 2 ^ n * n)] with y hg h3 hL lx h5 y0 a2 hf hC
  have y0' : 0 < y := y0
  have h3' : 1e12 * y ^ 2 ≤ Real.exp (ε / 6 * y) := h3 y0'
  have hL' : ((P.N₀ : ℝ) * 8019 + 2) * 10368 ^ n * y ^ (n + 1) ≤ Real.exp (ε / 6 * y) := hL y0'
  have h5' : 2 * (classNumber P.K : ℝ) + 1e6 ≤ Real.exp (ε / 6 * y) := by simpa using h5 y0'
  have hC' : 8019 * 2 ^ n * n * y ≤ Real.exp (ε / 6 * y) := by simpa using hC y0'
  have hg' : ∀ k > 1, ((P.N₀ : ℝ) * P.d) ^ k ≤ (Real.exp (ε / 6 * y)) ^ n →
      ∀ U ∈ Set.Icc (Real.exp (ε / 6 * y)) ((Real.exp (ε / 6 * y)) ^ n),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD (P.N₀ * P.d) ^ k] ∧
          Real.log p ∈ Set.Icc U (U + Real.exp (ε / 6 * y)) := by
    intro k hk hle U hU
    exact hg k hk (by push_cast; exact hle) U hU
  obtain ⟨D, hD1, hD2, hD3, hD4, hD5⟩ := br8_core P e0' e1 hh hn2' hg' h3' hL' lx h5' a2 hf hC'
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Data.x, hD1]
  · rw [show D.x₁ = Real.exp D.logX₁ from rfl, Real.log_exp, hD2, Real.rpow_def_of_pos (Real.exp_pos y),
      Real.log_exp]
    congr 1; ring
  · rw [show D.x₁ = Real.exp D.logX₁ from rfl, Real.log_exp, Real.log_exp]; exact hD3
  · rw [show D.b = Real.exp D.logB from rfl, Real.log_exp, Real.log_exp]; exact hD4
  · rw [show D.b = Real.exp D.logB from rfl, Real.log_exp]; exact hD5


end ExistsData

end RHClosure

section Controles
example : (type_of% @RHClosure.own_exists_data) = (type_of% @exists_data) := rfl
end Controles

assert_avoids RHClosure.br8_exists_mul_principal : exists_mul_principal
assert_avoids RHClosure.br8_exists_three_term_free : exists_three_term_free
assert_avoids RHClosure.own_exists_data : exists_data exists_three_term_free exists_mul_principal
assert_avoids RHClosure.br8_hasLogBound_mul : Data.hasLogBound_mul
assert_avoids RHClosure.br8_hasLogBound_add : Data.hasLogBound_add
assert_avoids RHClosure.br8_hasLogBound_natCast : Data.hasLogBound_natCast
assert_avoids RHClosure.br8_lt_of_hasLogBound : Data.lt_of_hasLogBound
assert_avoids RHClosure.br8_hasLogLower_of_le : Data.hasLogLower_of_le
assert_avoids RHClosure.br8_of_mem_Icc : Data.HasLogBound.of_mem_Icc

#print axioms RHClosure.br8_exists_mul_principal
#print axioms RHClosure.br8_exists_three_term_free
#print axioms RHClosure.own_exists_data
#print axioms RHClosure.br8_hasLogBound_mul
#print axioms RHClosure.br8_lt_of_hasLogBound
#print axioms RHClosure.br8_hasLogUpper_c

audit_external RHClosure.br8_hasLogBound_mul
audit_external RHClosure.br8_hasLogBound_add
audit_external RHClosure.br8_lt_of_hasLogBound
audit_external RHClosure.br8_hasLogLower_of_le
audit_external RHClosure.br8_of_mem_Icc
audit_external RHClosure.br8_exists_mul_principal
audit_external RHClosure.br8_exists_three_term_free
audit_external RHClosure.own_exists_data
audit_external RHClosure.br8_hasLogUpper_c
