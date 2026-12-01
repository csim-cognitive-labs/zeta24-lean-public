/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport
import RhGapCriterion.Round26B4RealBlockVoiceExhibition
import RhGapCriterion.Round26B4GrammarVoiceRow
import RhGapCriterion.Round26B4OrderedConstellationView

/-!
# Tour 10AJ — colonne vertébrale de rigidité sans perte

Ce module ne crée AUCUNE structure, AUCUN alphabet, AUCUNE grammaire, AUCUNE énergie. Il
compose des théorèmes déjà compilés. Les seules `def` introduites sont des `Prop` nommant
exactement l'arête terminale restante, sur les porteurs complets.

## §1 — La colonne vertébrale

`lossless_offline_rigidity_spine` rassemble en un seul énoncé, sous la SEULE hypothèse
`Re ρ ≠ 1/2`, toutes les rigidités F2–F11 simultanément, sans jamais appliquer `Complex.re`,
une norme, un carré, une énergie, un `floor` ou une somme collective non étiquetée.

## §2 — Rejet de la signature historique `PrimeSideLabelledEntryUniqueness`

Les quatre étiquettes premières du crosswalk — écart, transition, bloc de pattern, poids —
sont prouvées ROW-INDÉPENDANTES (`crosswalk_labels_row_independent`) : elles ne dépendent de
la case que par sa COLONNE. Par conséquent l'hypothèse de `PrimeSideLabelledEntryUniqueness`
est satisfaite par toute paire de cases d'une même colonne, quelles que soient leurs lignes.

`PrimeSideLabelledEntryUniqueness` n'est donc PAS une loi de détermination côté premier :
c'est exactement l'assertion que la table étiquetée est AVEUGLE À LA LIGNE. Elle contredit
frontalement RIG-6..RIG-9. Elle est ici REJETÉE comme candidat d'arête terminale, et le
rejet est compilé (`§2`), pas simplement argumenté.

## §3 — L'arête terminale exacte, sans perte

Le rapport de la paire réfléchie

```text
reflectedPairRatio ρ x = terme(x, 1-conj ρ) / terme(x, ρ)
```

est bien défini et ne s'annule jamais (`nontrivialZeroResidueTerm_ne_zero`), et il transporte
exactement sous changement d'échelle avec l'exposant complet `(1-conj ρ) - ρ`. Sa trivialité
en tant que caractère du groupe d'échelle est EXACTEMENT la ligne critique :

```text
ReflectedPairRatioScaleInvariant ρ ↔ Re ρ = 1/2
```

C'est une équivalence compilée, énoncée sur les contributions individuelles complexes aux
points réels, sans `Complex.re`, sans norme, sans énergie, sans lissage.
-/

open Complex Finset ComplexConjugate

noncomputable section

namespace RhGap

/-! ## §1 — La colonne vertébrale de rigidité sans perte -/

/-- **Caractères d'échelle distincts.** Contraposée exacte de `voiceScaleCharacter_injective` :
hors de la ligne critique, les deux membres de la paire réfléchie n'agissent pas avec la même
valeur propre d'échelle. Aucune norme n'intervient. -/
theorem offline_reflected_pair_scale_characters_differ
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ a : ℝ,
      voiceScaleCharacter ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) a
        ≠ voiceScaleCharacter (ρ : ℂ) a := by
  by_contra hcon
  exact (reflectConjZero_ne_self_iff.mpr hoff)
    (Subtype.ext (voiceScaleCharacter_injective
      (fun a => not_not.mp (not_exists.mp hcon a))))

/-- **Identités ordonnées distinctes.** La clé d'ordre `(Im, Re)` sépare les deux membres. -/
theorem offline_reflected_pair_orderKeys_differ
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    zeroOrderKey (reflectConjZero ρ) ≠ zeroOrderKey ρ := fun h =>
  (reflectConjZero_ne_self_iff.mpr hoff) (zeroOrderKey_injective h)

/-- **§1 — COLONNE VERTÉBRALE DE RIGIDITÉ SANS PERTE.**

Sous la seule hypothèse `Re ρ ≠ 1/2`, toutes les rigidités déjà compilées tiennent
SIMULTANÉMENT sur le même objet, sans qu'aucune information ne soit projetée :

1. `reflectConjZero ρ ≠ ρ` — la paire est non triviale (F3) ;
2. même hauteur (F4) ;
3. même multiplicité analytique (F4) ;
4. appartenance à la même constellation bornée, pour tout `T` (F4) ;
5. identités ordonnées distinctes (F2) ;
6. caractères d'échelle distincts (F5) ;
7. une colonne première exacte où les entrées individuelles diffèrent (F6/F7) ;
8. sur cette colonne, les MÊMES étiquettes grammaticales premières canoniques (F8/F9) ;
9. `LEFT` et `RIGHT` encore distincts au dernier niveau complexe `psi` (F10/F11).

Aucune hypothèse supplémentaire de non-compensation. Aucune énergie. Aucun `Complex.re`.
Pure composition de théorèmes existants. -/
theorem lossless_offline_rigidity_spine
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    -- (1) F3 : point fixe manqué
    reflectConjZero ρ ≠ ρ ∧
    -- (2) F4 : même hauteur
    zeroHeight (reflectConjZero ρ) = zeroHeight ρ ∧
    -- (3) F4 : même multiplicité
    zetaZeroMultiplicity
        ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
      = zetaZeroMultiplicity (ρ : ℂ) ∧
    -- (4) F4 : même constellation bornée
    (∀ T : ℝ, ρ ∈ heightConstellation T → reflectConjZero ρ ∈ heightConstellation T) ∧
    -- (5) F2 : identités ordonnées distinctes
    zeroOrderKey (reflectConjZero ρ) ≠ zeroOrderKey ρ ∧
    -- (6) F5 : caractères d'échelle distincts
    (∃ a : ℝ,
      voiceScaleCharacter ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) a
        ≠ voiceScaleCharacter (ρ : ℂ) a) ∧
    -- (7)+(8) F6/F7/F8/F9 : entrées différentes sous les mêmes étiquettes premières
    (∃ n : ℕ,
      RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
      constellationRefinementEntry n (ρ, 0)
        ≠ constellationRefinementEntry n (reflectConjZero ρ, 0) ∧
      ∀ (T : ℝ) (K : ℕ) (a b : ConstellationPrimePatternCrosswalkCell T K),
        a.column = b.column →
        crosswalkPrimeGap n a = crosswalkPrimeGap n b ∧
        crosswalkTransition n a = crosswalkTransition n b ∧
        crosswalkPatternBlock n a = crosswalkPatternBlock n b ∧
        crosswalkGrammarWeight n a = crosswalkGrammarWeight n b) ∧
    -- (9) F10/F11 : séparation encore vivante au dernier niveau complexe
    (∃ n : ℕ, 2 ≤ n ∧
      primitivePsiPart (reflectedPairLeftPrimitive ρ) (n : ℝ)
        ≠ primitivePsiPart (reflectedPairRightPrimitive ρ) (n : ℝ)) := by
  have hre0 : 0 < (ρ : ℂ).re := (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
  have hre1 : (ρ : ℂ).re < 1 := (isNontrivialZetaZero_re_mem_Ioo ρ.property).2
  obtain ⟨hne, n, hdef, hentry⟩ :=
    offline_member_gives_labelled_table_entry_defect hre0 hre1 hoff
  refine ⟨hne, reflectConjZero_zeroHeight ρ, reflectConjZero_multiplicity ρ,
    fun T hmem => reflectConjZero_mem_heightConstellation.mpr hmem,
    offline_reflected_pair_orderKeys_differ hoff,
    offline_reflected_pair_scale_characters_differ hoff,
    ⟨n, hdef, hentry, fun T K a b hcol => crosswalk_labels_row_independent (n := n) a b hcol⟩,
    reflectedPair_psi_separated hre0 hre1 hoff⟩

/-! ## §2 — Rejet compilé de `PrimeSideLabelledEntryUniqueness`

La question posée par la mission est :

```text
NAIVE_LABEL_UNIQUENESS_WELL_TYPED =
NAIVE_LABEL_UNIQUENESS_COMPATIBLE_WITH_MULTIPLE_ZERO_ROWS =
```

La première réponse est `true` : la proposition type. La seconde est `false`, et c'est
prouvé ci-dessous.
-/

/-- **§2.a — La prémisse de l'unicité naïve est GRATUITE dans une colonne.** Deux cases
quelconques d'une même colonne — donc portées par des zéros ARBITRAIREMENT différents —
vérifient déjà les quatre égalités d'étiquettes exigées par
`PrimeSideLabelledEntryUniqueness`. Les étiquettes ne voient jamais la ligne. -/
theorem naive_label_premise_is_free_in_a_column
    {T : ℝ} {K n : ℕ} (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column) :
    crosswalkPrimeGap n a = crosswalkPrimeGap n b ∧
      crosswalkTransition n a = crosswalkTransition n b ∧
      crosswalkPatternBlock n a = crosswalkPatternBlock n b ∧
      crosswalkGrammarWeight n a = crosswalkGrammarWeight n b :=
  crosswalk_labels_row_independent a b hcol

/-- **§2.b — L'unicité naïve EST l'aveuglement à la ligne.** Elle n'exprime aucune
détermination côté premier : elle force toute paire de zéros de la constellation, placés dans
une même colonne, à porter la MÊME contribution individuelle. C'est la négation exacte de la
rigidité de ligne individuelle RIG-6..RIG-9. -/
theorem primeSideLabelledEntryUniqueness_is_row_blindness
    (huniq : PrimeSideLabelledEntryUniqueness)
    {T : ℝ} {K n : ℕ} (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column) :
    zeroPrimeStepContribution (crosswalkMember a) n a.column
      = zeroPrimeStepContribution (crosswalkMember b) n b.column := by
  obtain ⟨hgap, htrans, hblock, hweight⟩ :=
    crosswalk_labels_row_independent (n := n) a b hcol
  have h := huniq T K n a b hgap htrans hblock hweight
  rwa [crosswalk_refinementEntry_eq, crosswalk_refinementEntry_eq] at h

/-- **§2.c — Rejet.** L'unicité naïve est incompatible avec l'existence de DEUX lignes
distinctes portant des contributions distinctes dans une colonne commune, c'est-à-dire avec
la rigidité de ligne individuelle elle-même. Elle est donc REJETÉE comme candidat d'arête
terminale : la prouver reviendrait à réfuter RIG-6..RIG-9, pas à prouver RH. -/
theorem primeSideLabelledEntryUniqueness_refutes_row_rigidity
    (huniq : PrimeSideLabelledEntryUniqueness)
    {T : ℝ} {K n : ℕ} (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hcol : a.column = b.column)
    (hdef : RowContributionDefect (crosswalkMember a) (crosswalkMember b) n a.column) :
    False := by
  refine hdef ?_
  have h := primeSideLabelledEntryUniqueness_is_row_blindness (n := n) huniq a b hcol
  rwa [← hcol] at h

/-! ## §3 — L'arête terminale exacte : le caractère de rapport de la paire réfléchie

Aucune des deux contributions individuelles ne s'annule en un point réel strictement positif
(`nontrivialZeroResidueTerm_ne_zero`). Leur RAPPORT est donc un objet complexe bien défini et
non nul, qui conserve intégralement l'identité des deux membres.
-/

/-- Rapport exact des deux contributions individuelles de la paire réfléchie au point réel
`x`. Aucune projection : c'est un quotient de deux nombres complexes non nuls. -/
noncomputable def reflectedPairRatio
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  nontrivialZeroResidueTerm x (reflectConjZero ρ) / nontrivialZeroResidueTerm x ρ

/-- Le rapport ne s'annule jamais en un point réel strictement positif. -/
theorem reflectedPairRatio_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {x : ℝ} (hx : 0 < x) :
    reflectedPairRatio ρ x ≠ 0 :=
  div_ne_zero (nontrivialZeroResidueTerm_ne_zero x hx _)
    (nontrivialZeroResidueTerm_ne_zero x hx ρ)

/-- **§3.a — Loi d'échelle exacte du rapport.** Le rapport transporte sous changement
d'échelle avec l'exposant COMPLET `(1 - conj ρ) - ρ`, sans coefficient libre. L'exposant est
écrit sur les porteurs complets : aucune partie réelle n'est extraite. -/
theorem reflectedPairRatio_scale
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    reflectedPairRatio ρ (lam * x)
      = (lam : ℂ) ^ (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        * reflectedPairRatio ρ x := by
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hnum := nontrivialZeroResidueTerm_scale lam x hlam.le hx.le (reflectConjZero ρ)
  have hden := nontrivialZeroResidueTerm_scale lam x hlam.le hx.le ρ
  have hdx : nontrivialZeroResidueTerm x ρ ≠ 0 :=
    nontrivialZeroResidueTerm_ne_zero x hx ρ
  have hpow : (lam : ℂ) ^ (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
      = (lam : ℂ) ^ (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        * (lam : ℂ) ^ (ρ : ℂ) := by
    rw [← Complex.cpow_add _ _ hlamc]
    ring_nf
  have hpowne : (lam : ℂ) ^ (ρ : ℂ) ≠ 0 := const_cpow_ne_zero_of_pos hlam (ρ : ℂ)
  unfold reflectedPairRatio
  rw [hnum, hden, hpow]
  field_simp

/-- **`EXACT_MISSING_ARITHMETIC_RELATION`.**

Le caractère de rapport de la paire réfléchie est TRIVIAL : les deux membres de la paire
contribuent aux points réels dans un rapport invariant par changement d'échelle.

Cette proposition est arithmétique (elle porte sur les contributions individuelles exactes
aux points réels), énoncée sur les porteurs complets, et n'est PAS définie par la ligne
critique : elle ne mentionne ni `Re`, ni `1/2`, ni aucune norme, énergie ou projection. -/
def ReflectedPairRatioScaleInvariant
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∀ lam x : ℝ, 0 < lam → 0 < x →
    reflectedPairRatio ρ (lam * x) = reflectedPairRatio ρ x

/-- **§3.b — ARÊTE TERMINALE, sens direct.** L'invariance d'échelle du rapport FORCE le point
fixe de l'involution de réflexion. Composition de la loi d'échelle exacte avec
`scale_transport_separates_zeros`, donc en dernière analyse avec
`voiceScaleCharacter_injective`. -/
theorem reflectedPairRatioScaleInvariant_forces_reflect_fixed
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (h : ReflectedPairRatioScaleInvariant ρ) :
    reflectConjZero ρ = ρ := by
  have hone : (0 : ℝ) < 1 := one_pos
  -- Le facteur d'échelle est trivial à toute échelle.
  have hfac : ∀ lam : ℝ, 0 < lam →
      (lam : ℂ) ^ (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        = 1 := by
    intro lam hlam
    have hinv : reflectedPairRatio ρ lam = reflectedPairRatio ρ 1 := by
      have h1 := h lam 1 hlam hone
      rwa [mul_one] at h1
    have hscale := reflectedPairRatio_scale ρ hlam hone
    rw [mul_one, hinv] at hscale
    refine (mul_right_cancel₀ (reflectedPairRatio_ne_zero ρ hone) ?_).symm
    rw [one_mul]
    exact hscale
  -- Donc les deux transports d'échelle normalisés coïncident.
  apply Subtype.ext
  apply scale_transport_separates_zeros
  intro lam hlam
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have := hfac lam hlam
  rw [show ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
        - ((1 / 2 : ℝ) : ℂ)
      = (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) - (ρ : ℂ))
        + ((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ)) by ring,
    Complex.cpow_add _ _ hlamc, this, one_mul]

/-- **§3.c — ARÊTE TERMINALE, réciproque.** Sur la ligne critique le rapport est
identiquement `1`, donc trivialement invariant d'échelle. -/
theorem critical_line_gives_reflectedPairRatioScaleInvariant
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hon : (ρ : ℂ).re = 1 / 2) :
    ReflectedPairRatioScaleInvariant ρ := by
  intro lam x hlam hx
  have h1 : nontrivialZeroResidueTerm (lam * x) ρ ≠ 0 :=
    nontrivialZeroResidueTerm_ne_zero _ (mul_pos hlam hx) ρ
  have h2 : nontrivialZeroResidueTerm x ρ ≠ 0 :=
    nontrivialZeroResidueTerm_ne_zero _ hx ρ
  simp only [reflectedPairRatio, reflectConjZero_eq_self_iff.mpr hon, div_self h1, div_self h2]

/-- **§3.d — ÉQUIVALENCE TERMINALE COMPILÉE, SANS PERTE.**

```text
ReflectedPairRatioScaleInvariant ρ  ↔  Re ρ = 1/2
```

Le membre de gauche ne contient ni `Complex.re`, ni norme, ni carré, ni énergie, ni `floor`,
ni somme collective non étiquetée, ni `zeroMemberState`. C'est exactement l'unique relation
arithmétique non lissante restante, une fois toutes les rigidités F0–F11 consommées : la
ligne critique EST la trivialité du caractère de rapport de la paire réfléchie. -/
theorem reflectedPairRatioScaleInvariant_iff_critical_line
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ReflectedPairRatioScaleInvariant ρ ↔ (ρ : ℂ).re = 1 / 2 :=
  ⟨fun h => reflectConjZero_eq_self_iff.mp
      (reflectedPairRatioScaleInvariant_forces_reflect_fixed h),
   critical_line_gives_reflectedPairRatioScaleInvariant⟩

/-- **§3.e — Forme utilisable par la globalisation.** Si la relation arithmétique manquante
vaut pour TOUT zéro non trivial, alors tout zéro non trivial est sur la ligne critique. Le
reste de la chaîne (`RiemannHypothesis`) est déjà disponible dans le dépôt. -/
theorem all_reflectedPairRatioScaleInvariant_gives_critical_line
    (h : ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, ReflectedPairRatioScaleInvariant ρ)
    (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) : ρ.re = 1 / 2 :=
  (reflectedPairRatioScaleInvariant_iff_critical_line ⟨ρ, hρ⟩).mp (h ⟨ρ, hρ⟩)

end RhGap

/-!
## Audit des axiomes
-/

#print axioms RhGap.lossless_offline_rigidity_spine
#print axioms RhGap.primeSideLabelledEntryUniqueness_is_row_blindness
#print axioms RhGap.primeSideLabelledEntryUniqueness_refutes_row_rigidity
#print axioms RhGap.reflectedPairRatio_scale
#print axioms RhGap.reflectedPairRatioScaleInvariant_forces_reflect_fixed
#print axioms RhGap.reflectedPairRatioScaleInvariant_iff_critical_line
#print axioms RhGap.all_reflectedPairRatioScaleInvariant_gives_critical_line
