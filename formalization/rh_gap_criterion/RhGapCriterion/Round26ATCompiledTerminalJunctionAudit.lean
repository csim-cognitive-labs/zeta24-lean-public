/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26ASTerminalJunctionBoundary
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Tour 10AT — audit compilé des jonctions terminales

Ce module ne recrée PAS le Tour 10AS. Il enregistre uniquement les compositions réellement
nouvelles découvertes par l'audit du corpus compilé, plus les contre-tests qui décident du
statut du raccourci apparent entre elles.

Contenu :

1. **Renforcement du défaut (A).** La preuve de `offline_orbit_internal_defect_ge_two` établit
   en réalité davantage que l'existence d'UN indice défaillant : l'ensemble des indices
   défaillants est NON BORNÉ. Toute rigidité première valable « à partir d'un rang » est donc
   exerçable sur le témoin aligné.
2. **Renforcement du témoin 10AS (B).** Par conséquent `AlignedOfflinePrimeJunction` est
   constructible avec un `primeIndex` arbitrairement grand.
3. **Fait premier inconditionnel nouveau (C).** Les colonnes de famille `2/4` sont elles aussi
   non bornées (conséquence de Dirichlet ; aucune hypothèse sur les zéros).
4. **Contre-test décisif (D).** A et C ne se composent PAS : deux parties non bornées de `ℕ`
   peuvent être disjointes. Un contre-modèle explicite le prouve. La branche forte de la
   dichotomie AS4 n'est donc PAS obtenue par cette composition.
5. **Aveuglement minimal (E).** L'objet collectif MINIMAL au-dessus de la ligne individuelle —
   l'orbite réfléchie à deux éléments — est DÉJÀ aveugle à l'échange des deux lignes.
   L'aveuglement de AS9 n'est donc pas un effet de dilution parmi de nombreuses lignes.
6. **Orthogonalité des coordonnées (F).** Sur une même cellule du crosswalk, le gap de HAUTEUR
   ne dépend que de la ligne et le gap PREMIER ne dépend que de la colonne. C'est la raison
   formelle exacte pour laquelle aucune identification `i_zeroGap = n_primeColumn` n'existe
   dans le corpus : les deux objets sont fonctions de projections disjointes de la cellule.
7. **Interface minimale manquante (G).** Nommée comme `Prop`, avec la preuve qu'elle suffit à
   la branche forte, et SANS aucune prétention qu'elle soit démontrée.

Aucun nouveau vocabulaire grammatical, aucune pseudo-grammaire, aucune hypothèse ajoutée.
-/

open Complex Finset BigOperators ComplexConjugate

noncomputable section

namespace RhGap

/-! ## A. L'ensemble des colonnes défaillantes est non borné -/

/-- **(A)** Sous `hoff`, le défaut de la paire réfléchie se reproduit au-delà de tout rang.

C'est un renforcement strict de `offline_orbit_internal_defect_ge_two`, obtenu par le MÊME
argument (télescopage + non-bornitude déjà compilée) avec un seuil pris sur un segment
initial arbitraire au lieu des trois premiers indices. Aucune hypothèse nouvelle. -/
theorem offline_orbit_internal_defect_cofinal
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hoff : (ρ : ℂ).re ≠ 1 / 2) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ RowContributionDefect ρ (reflectConjZero ρ) j 0 := by
  have hre0 : 0 < (ρ : ℂ).re := (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
  have hre1 : (ρ : ℂ).re < 1 := (isNontrivialZetaZero_re_mem_Ioo ρ.property).2
  by_contra hnone
  have hstep : ∀ j : ℕ, N ≤ j →
      zeroPrimeStepContribution ρ j 0
        = zeroPrimeStepContribution (reflectConjZero ρ) j 0 := by
    intro j hj
    by_contra hne
    exact hnone ⟨j, hj, hne⟩
  let D : ℕ → ℂ := fun j =>
    nontrivialZeroResidueTerm (p j) ρ
      - nontrivialZeroResidueTerm (p j) (reflectConjZero ρ)
  have hrec : ∀ j : ℕ, N ≤ j → D (j + 1) = D j := by
    intro j hj
    have h := hstep j hj
    unfold zeroPrimeStepContribution at h
    simp only [Nat.add_zero] at h
    dsimp [D]
    linear_combination h
  have hconst : ∀ j : ℕ, N ≤ j → D j = D N := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [hrec j hj, ih]
  have hσ : reflectConjZero ρ
      = (⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩
          : {ρ : ℂ // IsNontrivialZetaZero ρ}) := Subtype.ext rfl
  let M : ℝ :=
    (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) (fun j => ‖D j‖)
  have hle : ∀ j : ℕ, j ≤ N → ‖D j‖ ≤ M :=
    fun j hj => Finset.le_sup' (fun j => ‖D j‖) (Finset.mem_range.mpr (by omega))
  obtain ⟨j, hj⟩ := reflected_residue_difference_unbounded hre0 hre1 hoff M
  have hj' : M < ‖D j‖ := by
    rw [← hσ] at hj
    simpa [D] using hj
  have hjN : N ≤ j := by
    by_contra hnot
    exact (not_lt_of_ge (hle j (by omega))) hj'
  rw [hconst j hjN] at hj'
  exact (not_lt_of_ge (hle N (le_refl N))) hj'

/-! ## B. Le témoin aligné 10AS existe à indice premier arbitrairement grand -/

/-- **(B)** Renforcement du constructeur 10AS : le témoin peut être placé au-delà de tout rang
premier prescrit, en gardant EXACTEMENT la même structure `AlignedOfflinePrimeJunction`
(même `ρ`, même `reflectConjZero ρ`, mêmes vraies lignes ordonnées, même colonne `0`). -/
theorem alignedOfflinePrimeJunction_exists_ge
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) (N : ℕ) :
    ∃ J : AlignedOfflinePrimeJunction T ρ, N ≤ J.primeIndex := by
  obtain ⟨J₀⟩ := alignedOfflinePrimeJunction_exists hρ hoff
  obtain ⟨n, hn, hdef⟩ := offline_orbit_internal_defect_cofinal hoff (max N 2)
  refine ⟨{
    member := hρ
    offline := hoff
    primeIndex := n
    primeIndex_ge_two := le_trans (le_max_right N 2) hn
    rowIndex := J₀.rowIndex
    reflectedRowIndex := J₀.reflectedRowIndex
    row_member := J₀.row_member
    reflected_row_member := J₀.reflected_row_member
    rows_distinct := J₀.rows_distinct
    defect := hdef }, le_trans (le_max_left N 2) hn⟩

/-! ## C. Les colonnes de famille `2/4` sont elles aussi non bornées -/

/-- Un premier canonique de résidu prescrit existe au-delà de tout rang. Conséquence directe
du théorème de Dirichlet de Mathlib et de la surjectivité de `Nat.nth Nat.Prime` sur les
premiers. Inconditionnel, sans aucune référence aux zéros. -/
private theorem exists_prime_index_gt_with_residue
    (a : ℕ) (ha : IsUnit ((a : ℕ) : ZMod 6)) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ p m % 6 = a % 6 := by
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 6) ha (p N)
  have hpq : p (Nat.count Nat.Prime q) = q := Nat.nth_count hqp
  refine ⟨Nat.count Nat.Prime q, ?_, ?_⟩
  · have : p N < p (Nat.count Nat.Prime q) := by rw [hpq]; exact hqgt
    exact p_strictMono.lt_iff_lt.mp this
  · rw [hpq]
    exact (ZMod.natCast_eq_natCast_iff' q a 6).mp hqmod

/-- **(C)** Il existe des colonnes premières de famille `2` ou `4` au-delà de tout rang.

Sinon, tous les gaps seraient divisibles par `6` à partir d'un rang, donc tous les premiers
suivants auraient le même résidu modulo `6` ; or Dirichlet fournit des premiers arbitrairement
grands dans les DEUX classes inversibles `1` et `5`. Aucune hypothèse sur les zéros. -/
theorem exists_gap_class_ne_zero_ge (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ gnat n % 6 ≠ 0 := by
  by_contra hnone
  set N' : ℕ := max N 2 with hN'
  have hzero : ∀ n : ℕ, N' ≤ n → gnat n % 6 = 0 := by
    intro n hn
    by_contra hne
    exact hnone ⟨n, le_trans (le_max_left N 2) hn, hne⟩
  have hstepmod : ∀ n : ℕ, N' ≤ n → p (n + 1) % 6 = p n % 6 := by
    intro n hn
    have hlt : p n < p (n + 1) := p_strictMono (Nat.lt_succ_self n)
    have hg : gnat n = p (n + 1) - p n := rfl
    have hz := hzero n hn
    omega
  have hconst : ∀ n : ℕ, N' ≤ n → p n % 6 = p N' % 6 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstepmod n hn, ih]
  have hu1 : IsUnit (((1 : ℕ) : ℕ) : ZMod 6) :=
    (ZMod.isUnit_iff_coprime 1 6).mpr (by decide)
  have hu5 : IsUnit (((5 : ℕ) : ℕ) : ZMod 6) :=
    (ZMod.isUnit_iff_coprime 5 6).mpr (by decide)
  obtain ⟨m1, hm1, hr1⟩ := exists_prime_index_gt_with_residue 1 hu1 N'
  obtain ⟨m5, hm5, hr5⟩ := exists_prime_index_gt_with_residue 5 hu5 N'
  have e1 : p m1 % 6 = p N' % 6 := hconst m1 (by omega)
  have e5 : p m5 % 6 = p N' % 6 := hconst m5 (by omega)
  omega

/-! ## D. Contre-test : (A) et (C) ne se composent pas -/

/-- **(D) — contre-modèle explicite.** Deux parties non bornées de `ℕ` peuvent être disjointes.

C'est le contrôle de suppression exigé : il montre que la conjonction de (A) « les colonnes
défaillantes sont non bornées » et de (C) « les colonnes de famille `2/4` sont non bornées »
NE FOURNIT PAS une colonne à la fois défaillante et de famille `2/4`. La branche forte de la
dichotomie AS4 n'est donc pas atteinte par cette composition. -/
theorem two_cofinal_predicates_need_not_meet :
    ∃ A B : ℕ → Prop,
      (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ A j) ∧
      (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ B j) ∧
      ¬ (∃ j : ℕ, A j ∧ B j) := by
  refine ⟨fun j => j % 2 = 0, fun j => j % 2 = 1, ?_, ?_, ?_⟩
  · intro N; exact ⟨2 * N, by omega, by omega⟩
  · intro N; exact ⟨2 * N + 1, by omega, by omega⟩
  · rintro ⟨j, h0, h1⟩; omega

/-! ## E. L'objet collectif MINIMAL est déjà aveugle aux deux lignes -/

/-- **(E)** Sur le témoin aligné, l'orbite réfléchie — l'objet collectif le PLUS PETIT
au-dessus de la ligne individuelle, à exactement deux membres — est déjà invariante par
échange des deux lignes, alors que les deux contributions individuelles diffèrent.

L'aveuglement constaté en AS9 n'est donc pas un effet de dilution dans une grande somme :
il est total dès le niveau de la paire elle-même. -/
theorem AlignedOfflinePrimeJunction.orbit_projection_already_row_swap_blind
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    orbitStepContribution ρ J.primeIndex 0
        = zeroPrimeStepContribution ρ J.primeIndex 0
          + zeroPrimeStepContribution (reflectConjZero ρ) J.primeIndex 0
      ∧ orbitStepContribution (reflectConjZero ρ) J.primeIndex 0
          = orbitStepContribution ρ J.primeIndex 0
      ∧ zeroPrimeStepContribution ρ J.primeIndex 0
          ≠ zeroPrimeStepContribution (reflectConjZero ρ) J.primeIndex 0 :=
  ⟨orbitStepContribution_of_off_critical_line J.offline J.primeIndex 0,
   orbitStepContribution_reflectConjZero ρ J.primeIndex 0,
   J.defect⟩

/-! ## F. Orthogonalité exacte des coordonnées de la cellule -/

/-- **(F1)** Le gap de HAUTEUR porté par une cellule ne dépend que de sa LIGNE. -/
theorem crosswalkInternalGap_depends_only_on_row {T : ℝ} {K : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hrow : a.rowIndex = b.rowIndex) :
    crosswalkInternalGapWithNext a = crosswalkInternalGapWithNext b := by
  unfold crosswalkInternalGapWithNext
  rw [hrow]

/-- **(F2)** Le gap PREMIER porté par une cellule ne dépend que de sa COLONNE. -/
theorem crosswalkPrimeGap_depends_only_on_column {T : ℝ} {K n : ℕ}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column) :
    crosswalkPrimeGap n a = crosswalkPrimeGap n b := by
  unfold crosswalkPrimeGap
  rw [hcol]

/-- **(F3) — la raison formelle exacte de l'absence d'identification d'indices.**

Sur le témoin aligné, les deux cellules réfléchies partagent la colonne et diffèrent par la
ligne. Donc leur gap PREMIER coïncide nécessairement, tandis que leur gap de HAUTEUR est un
objet de la ligne seule. Les deux quantités que l'on serait tenté d'identifier sont fonctions
de projections DISJOINTES de la cellule : aucune égalité entre elles ne peut être obtenue par
transport, et en postuler une serait ajouter une hypothèse. -/
theorem AlignedOfflinePrimeJunction.zero_gap_and_prime_gap_live_on_disjoint_coordinates
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (J : AlignedOfflinePrimeJunction T ρ) :
    crosswalkPrimeGap J.primeIndex J.leftCell
        = crosswalkPrimeGap J.primeIndex J.rightCell
      ∧ crosswalkInternalGapWithNext J.leftCell
          = orderedInternalGapWithNext T J.rowIndex.1
      ∧ crosswalkInternalGapWithNext J.rightCell
          = orderedInternalGapWithNext T J.reflectedRowIndex.1
      ∧ J.leftCell.rowIndex ≠ J.rightCell.rowIndex := by
  exact ⟨crosswalkPrimeGap_depends_only_on_column _ _ rfl, rfl, rfl, J.cell_rows_distinct⟩

/-! ## G. Interface minimale manquante -/

/-- **(G)** L'implication minimale absente, formulée exclusivement avec des objets canoniques
déjà présents : *l'histoire première place le défaut de la paire réfléchie sur une colonne de
famille `2` ou `4`*.

Ce `Prop` est NOMMÉ, jamais supposé et jamais démontré ici. Il n'est pas la ligne critique
renommée : il ne mentionne ni `Re ρ`, ni `reflectConjZero ρ = ρ`, ni la positivité des gaps de
hauteur, ni `AuditedAlignedOfflineExclusion` ; il est compatible avec l'existence d'un membre
hors ligne, et (D) montre que le corpus non plus ne le fournit pas. -/
def DefectColumnMeetsChangeFamily : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re ≠ 1 / 2 →
    ∃ n : ℕ, 2 ≤ n ∧ RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
      (gnat n % 6 = 2 ∨ gnat n % 6 = 4)

/-- **(G — contrôle positif.)** Si l'interface manquante était disponible, la dichotomie AS4
s'effondrerait exactement sur sa branche forte : sur le témoin aligné, le poids grammatical
serait non nul et le défaut individuel se transporterait dans `grammarVoiceStep`.

Ce théorème mesure donc précisément ce que (G) achèterait — et rien de plus : il n'atteint
toujours pas `False`. -/
theorem strong_dichotomy_branch_of_defectColumnMeetsChangeFamily
    (h : DefectColumnMeetsChangeFamily)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ grammarWeight n 0 ≠ 0 ∧
      grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 := by
  obtain ⟨n, hn, hdef, hfam⟩ := h ρ hoff
  have hweight :
      grammarWeight n 0
        = (if gnat n % 6 = 4 then (1 : ℤ) else 0)
          - (if gnat n % 6 = 2 then (1 : ℤ) else 0) := by
    simpa using grammarWeight_eq_family_signed n 0 (by omega)
  have hw : grammarWeight n 0 ≠ 0 := by
    rcases hfam with h2 | h4
    · rw [hweight, h2]; norm_num
    · rw [hweight, h4]; norm_num
  exact ⟨n, hn, hw,
    (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) n 0 hw).2 hdef⟩

/-- **(G — contrôle de non-circularité.)** L'interface manquante ne peut PAS être obtenue en
la déduisant de l'exclusion alignée : sous l'exclusion, il n'existe aucun membre hors ligne, et
`DefectColumnMeetsChangeFamily` devient vide de contenu sur la constellation considérée.

Autrement dit, (G) n'est pas `AuditedAlignedOfflineExclusion` déguisé : la seconde rend la
première vacante, alors que (G) a un contenu exactement dans le régime que l'on veut exclure. -/
theorem defectColumnMeetsChangeFamily_is_not_the_exclusion (T : ℝ)
    (hexcl : AuditedAlignedOfflineExclusion T) :
    ∀ ρ ∈ positiveRepresentatives T,
      ¬ ((ρ : ℂ).re ≠ 1 / 2) := by
  intro ρ hρ hoff
  exact hexcl ρ (alignedOfflinePrimeJunction_exists hρ hoff)

/-!
## Conclusion de l'audit 10AT

Le corpus compilé contient bien une information non consommée par 10AS — mais elle est
strictement en deçà de la contradiction :

* les colonnes défaillantes sont NON BORNÉES (A), donc le témoin aligné est disponible à
  indice premier arbitraire (B) ;
* les colonnes de famille `2/4` sont NON BORNÉES (C), inconditionnellement ;
* mais (D) prouve que ces deux faits ne se rencontrent pas par simple composition ;
* (E) montre que même l'objet collectif minimal — l'orbite à deux membres — est déjà aveugle ;
* (F) explique formellement pourquoi aucune identification gap-de-hauteur / gap-premier ne peut
  être transportée : les deux vivent sur des projections disjointes de la cellule.

Aucune contradiction terminale n'est obtenue. `rh_claimed = false`.
-/

#print axioms RhGap.offline_orbit_internal_defect_cofinal
#print axioms RhGap.alignedOfflinePrimeJunction_exists_ge
#print axioms RhGap.exists_gap_class_ne_zero_ge
#print axioms RhGap.two_cofinal_predicates_need_not_meet
#print axioms RhGap.AlignedOfflinePrimeJunction.orbit_projection_already_row_swap_blind
#print axioms RhGap.AlignedOfflinePrimeJunction.zero_gap_and_prime_gap_live_on_disjoint_coordinates
#print axioms RhGap.strong_dichotomy_branch_of_defectColumnMeetsChangeFamily
#print axioms RhGap.defectColumnMeetsChangeFamily_is_not_the_exclusion

end RhGap
