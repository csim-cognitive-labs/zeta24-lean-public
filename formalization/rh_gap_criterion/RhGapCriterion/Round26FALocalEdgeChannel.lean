/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EZCanonicalCarrierCore

/-!
# Tour 10EB / Round 26-FA — le canal d'arête LOCAL, et pourquoi il n'est PAS un translaté

Le Tour 10EA a prouvé un théorème de translation
(`canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted`) portant sur le canal ACCUMULÉ

```text
∏_{k ∈ [M,n)} edgeCocycle k
```

et NON sur le canal LOCAL `toSectorPartial`, dont le coefficient ne contient que
`edgeCocycle n`. Confondre les deux est le principal risque de surinterprétation du Tour 10EA.
Ce module traite le canal LOCAL intégralement.

## Résultats

1. **Forme fermée du cocycle d'arête** : `κ_ρ(n) = q(p_{n+1},ρ) / q(p_n,ρ)`.

2. **Forme exacte du terme local** (`localEdgeTerm_eq_defect_mul_shifted`) :

```text
κ_ρ(n) · w_s(n) = D_ρ(n) · w_{s + (ρ − 1/2)}(n),   D_ρ(n) = (p_n² / p_{n+1})^{ρ − 1/2}.
```

   Le canal local EST donc le vieux canal translaté de `ρ − 1/2`, mais pondéré arête par arête
   par un **défaut local** `D_ρ(n)` qui dépend du RAPPORT de deux premiers consécutifs. C'est
   la première quantité du dépôt qui porte simultanément le défaut radial, la hauteur et une
   donnée première LOCALE.

3. **Le canal local n'est PAS un translaté simple** (`localEdgeDefect_eq_forces_critical`) : si
   le défaut prend la même valeur aux deux indices `2` et `3`, alors `Re ρ = 1/2`. La constance
   du défaut est donc une condition de FORCE RH ; par contraposée, hors de la droite critique
   le canal local n'est un multiple constant d'AUCUN translaté. `LOCAL_EDGE_CHANNEL_IS_TRANSLATE
   = REFUTED_OFF_LINE`, et — test de suffisance du §4 du cahier des charges — la constance du
   défaut ne peut JAMAIS servir de lemme intermédiaire.

4. **Identité de sommation par parties du cobord tordu LOCAL**
   (`localTwistedCoboundary_abel`) : identité FINIE EXACTE, sans aucune estimation, avec le
   terme de bord explicite et l'incrément `ΔB_n` développé sur trois premiers consécutifs.

5. **Comparaison par théorème des quatre réalisations analytiques du même carrier**
   (§4 ci-dessous) : trois d'entre elles sont des translatés simples ; la quatrième — le canal
   local — est la seule à retenir le rapport premier local.

Aucun drapeau RH ne bouge.
-/

open Real Complex Finset
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — forme fermée du cocycle d'arête et défaut local -/

/-- **Forme fermée exacte du cocycle d'arête transformé.** Sur l'arête `n`, le cocycle est le
rapport des deux caractères de tour aux deux échelles premières consécutives. -/
theorem transformedZeroEdgeCocycle_eq_towerCharacter_ratio (rho : ℂ) (n : ℕ) :
    transformedZeroEdgeCocycle rho n
      = towerCharacter (p (n + 1) : ℝ) rho / towerCharacter (p n : ℝ) rho := by
  rw [transformedZeroEdgeCocycle,
    transformedZeroScaleCocycle_eq_towerCharacter_ratio rho (p_pos_real n) (p_pos_real (n + 1))]

/-- **Le défaut d'arête local.** C'est le caractère de tour évalué à l'échelle RATIONNELLE
`p_{n+1} / p_n²` : autrement dit `(p_n² / p_{n+1})^{ρ − 1/2}`. Il ne dépend que de deux
premiers consécutifs et du défaut radial/hauteur du zéro. -/
noncomputable def localEdgeDefect (rho : ℂ) (n : ℕ) : ℂ :=
  towerCharacter ((p (n + 1) : ℝ) / ((p n : ℝ)) ^ 2) rho

theorem localEdgeDefect_pos_arg (n : ℕ) : (0 : ℝ) < (p (n + 1) : ℝ) / ((p n : ℝ)) ^ 2 :=
  div_pos (p_pos_real (n + 1)) (pow_pos (p_pos_real n) 2)

theorem localEdgeDefect_ne_zero (rho : ℂ) (n : ℕ) : localEdgeDefect rho n ≠ 0 :=
  towerCharacter_ne_zero (localEdgeDefect_pos_arg n) rho

/-- Le défaut local est le cocycle d'arête divisé une fois de plus par le caractère de la
base : c'est exactement le prix à payer pour absorber le poids de Dirichlet. -/
theorem localEdgeDefect_eq_ratio (rho : ℂ) (n : ℕ) :
    localEdgeDefect rho n
      = towerCharacter (p (n + 1) : ℝ) rho / (towerCharacter (p n : ℝ) rho) ^ 2 := by
  rw [localEdgeDefect,
    towerCharacter_div (p_pos_real (n + 1)) (pow_pos (p_pos_real n) 2) rho,
    towerCharacter_sq_base (p_pos_real n) rho]

/-! ## §2 — LA FORME EXACTE DU TERME LOCAL -/

/-- **`LOCAL_EDGE_TERM_EXACT_FORM`.** Le terme du canal d'arête LOCAL est le terme du vieux
canal TRANSLATÉ de `ρ − 1/2`, multiplié par le défaut local `D_ρ(n)`.

C'est la forme exacte demandée : elle exprime le terme comme fonction de `p n`, `p (n+1)`,
`ρ` et `s`, sans aucune approximation. -/
theorem localEdgeTerm_eq_defect_mul_shifted (rho s : ℂ) (n : ℕ) :
    transformedZeroEdgeCocycle rho n * primeDirichletWeight s n
      = localEdgeDefect rho n * primeDirichletWeight (s + (rho - 1 / 2)) n := by
  have hne : towerCharacter (p n : ℝ) rho ≠ 0 := towerCharacter_ne_zero (p_pos_real n) rho
  have hshift := towerCharacter_mul_primeDirichletWeight rho s n
  rw [transformedZeroEdgeCocycle_eq_towerCharacter_ratio, localEdgeDefect_eq_ratio, ← hshift]
  field_simp

/-- Version « canal du carrier » : chaque terme du canal sectoriel LOCAL du carrier est la
source vrai-zéro, l'indicateur grammatical, le défaut local et le poids TRANSLATÉ. -/
theorem canonicalCarrier_toSectorPartial_term_exact
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (τ : Transform6) (n : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).source * (grammarTransformIndicator τ n : ℂ)
        * (canonicalCarrier ρ).edgeCocycle n * primeDirichletWeight s n
      = (canonicalCarrier ρ).source * (grammarTransformIndicator τ n : ℂ)
        * localEdgeDefect (ρ : ℂ) n * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  simp only [canonicalCarrier_edgeCocycle, canonicalCarrier_source]
  have h := localEdgeTerm_eq_defect_mul_shifted (ρ : ℂ) s n
  calc reflectedRowCoeff ρ * (grammarTransformIndicator τ n : ℂ)
        * transformedZeroEdgeCocycle (ρ : ℂ) n * primeDirichletWeight s n
      = reflectedRowCoeff ρ * (grammarTransformIndicator τ n : ℂ)
        * (transformedZeroEdgeCocycle (ρ : ℂ) n * primeDirichletWeight s n) := by ring
    _ = reflectedRowCoeff ρ * (grammarTransformIndicator τ n : ℂ)
        * (localEdgeDefect (ρ : ℂ) n * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n) := by
          rw [h]
    _ = reflectedRowCoeff ρ * (grammarTransformIndicator τ n : ℂ)
        * localEdgeDefect (ρ : ℂ) n * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by ring

/-- Forme sommée : le canal sectoriel LOCAL du carrier est la somme translatée PONDÉRÉE par le
défaut local. Comparer avec `canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted`, où le
facteur sort de la somme : ici il ne peut pas en sortir. -/
theorem canonicalCarrier_toSectorPartial_eq_defect_weighted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (τ : Transform6) (N : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).toSectorPartial τ N s
      = ∑ n ∈ Finset.Ico 2 N,
          (canonicalCarrier ρ).source * (grammarTransformIndicator τ n : ℂ)
            * localEdgeDefect (ρ : ℂ) n * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial]
  exact Finset.sum_congr rfl
    (fun n _ => canonicalCarrier_toSectorPartial_term_exact ρ τ n s)

/-! ## §3 — LE CANAL LOCAL N'EST PAS UN TRANSLATÉ : test de suffisance

Le canal local se réduirait à un multiple CONSTANT du vieux canal translaté si et seulement si
le défaut `D_ρ` était constant en `n`. On mesure ici exactement la force de cette condition,
comme l'exige le §4 du cahier des charges : toute proposition invoquée comme « verrou » doit
d'abord être testée en suffisance.

Le résultat est négatif pour la route : la constance du défaut sur les DEUX SEULS indices `2`
et `3` implique déjà `Re ρ = 1/2`. -/

/-- Rapport explicite des défauts locaux aux indices `2` et `3` : le caractère de tour évalué
au rationnel `343/275`, qui vaut `(p₃/p₂²)/(p₄/p₃²) = (7/25)/(11/49)`. -/
theorem localEdgeDefect_two_div_three (rho : ℂ) :
    localEdgeDefect rho 2 / localEdgeDefect rho 3
      = towerCharacter ((343 : ℝ) / 275) rho := by
  have h2 : ((p 3 : ℝ)) / ((p 2 : ℝ)) ^ 2 = (7 : ℝ) / 25 := by
    rw [p_two, p_three]; norm_num
  have h3 : ((p 4 : ℝ)) / ((p 3 : ℝ)) ^ 2 = (11 : ℝ) / 49 := by
    rw [p_three, p_four]; norm_num
  have hpos2 : (0 : ℝ) < (7 : ℝ) / 25 := by norm_num
  have hpos3 : (0 : ℝ) < (11 : ℝ) / 49 := by norm_num
  have hdiv : ((7 : ℝ) / 25) / ((11 : ℝ) / 49) = (343 : ℝ) / 275 := by norm_num
  rw [localEdgeDefect, localEdgeDefect, h2, h3, ← towerCharacter_div hpos2 hpos3, hdiv]

/-- **Le défaut local n'est pas constant hors de la droite critique.**

Si le défaut local prend la MÊME valeur aux indices `2` et `3`, alors `Re ρ = 1/2`.

Conséquences, à lire dans les deux sens :

* par contraposée, dès que `Re ρ ≠ 1/2` le canal d'arête LOCAL n'est un multiple constant
  d'AUCUN translaté du vieux canal : `LOCAL_EDGE_CHANNEL_IS_TRANSLATE = REFUTED_OFF_LINE` ;
* mais, test de suffisance oblige, cette même implication interdit d'utiliser « le défaut est
  constant » comme lemme intermédiaire : c'est déjà la conclusion. -/
theorem localEdgeDefect_eq_forces_critical {rho : ℂ}
    (h : localEdgeDefect rho 2 = localEdgeDefect rho 3) :
    rho.re = 1 / 2 := by
  have hne : localEdgeDefect rho 3 ≠ 0 := localEdgeDefect_ne_zero rho 3
  have hone : towerCharacter ((343 : ℝ) / 275) rho = 1 := by
    rw [← localEdgeDefect_two_div_three, h, div_self hne]
  have hlt : (1 : ℝ) < (343 : ℝ) / 275 := by norm_num
  exact (norm_towerCharacter_eq_one_iff hlt rho).mp (by rw [hone, norm_one])

/-- Contrôle négatif inverse : sur la droite critique le défaut local a bien module `1` à
chaque arête. La constance du défaut n'est donc pas absurde — elle est simplement de force RH. -/
theorem norm_localEdgeDefect_eq_one_of_critical {rho : ℂ} (h : rho.re = 1 / 2) (n : ℕ) :
    ‖localEdgeDefect rho n‖ = 1 := by
  rw [localEdgeDefect, norm_towerCharacter (localEdgeDefect_pos_arg n), h]
  norm_num

/-! ## §4 — LES QUATRE RÉALISATIONS ANALYTIQUES DU MÊME CARRIER

On compare par THÉORÈME, pas par intuition, les quatre façons canoniques de pondérer le poids
de Dirichlet premier avec des données du carrier. -/

/-- V1 — canal de sommet pondéré par le CARACTÈRE. -/
noncomputable def vertexCharacterTerm
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (s : ℂ) (n : ℕ) : ℂ :=
  C.character n * primeDirichletWeight s n

/-- V2 — canal de sommet pondéré par la SIGNATURE BRUTE (source / caractère). -/
noncomputable def rawSignatureTerm
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (s : ℂ) (n : ℕ) : ℂ :=
  (C.source * (C.character n)⁻¹) * primeDirichletWeight s n

/-- V3 — canal d'arête LOCAL. -/
noncomputable def localEdgeChannelTerm
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (s : ℂ) (n : ℕ) : ℂ :=
  C.source * C.edgeCocycle n * primeDirichletWeight s n

/-- V4 — canal de chemin ACCUMULÉ depuis la base `M`. -/
noncomputable def accumulatedChannelTerm
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (M : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  C.source * (∏ k ∈ Finset.Ico M n, C.edgeCocycle k) * primeDirichletWeight s n

/-- **V1 est un translaté PUR**, sans aucune constante et sans aucune trace de la source :
`VERTEX_CHARACTER_CHANNEL_STATUS = SIMPLE_TRANSLATE / PROVENANCE_LOST`. -/
theorem vertexCharacterTerm_eq_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    vertexCharacterTerm (canonicalCarrier ρ) s n
      = primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n :=
  towerCharacter_mul_primeDirichletWeight (ρ : ℂ) s n

/-- **V2 est un translaté dans l'AUTRE sens**, avec la source en constante multiplicative :
`RAW_SIGNATURE_CHANNEL_STATUS = SIMPLE_TRANSLATE / PROVENANCE_KEPT / ORIENTATION_BLIND`. -/
theorem rawSignatureTerm_eq_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    rawSignatureTerm (canonicalCarrier ρ) s n
      = (canonicalCarrier ρ).source * primeDirichletWeight (s - ((ρ : ℂ) - 1 / 2)) n := by
  have hne : towerCharacter (p n : ℝ) (ρ : ℂ) ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real n) (ρ : ℂ)
  have hshift := towerCharacter_mul_primeDirichletWeight (ρ : ℂ) (s - ((ρ : ℂ) - 1 / 2)) n
  rw [show s - ((ρ : ℂ) - 1 / 2) + ((ρ : ℂ) - 1 / 2) = s by ring] at hshift
  rw [rawSignatureTerm, canonicalCarrier_source, canonicalCarrier_character, ← hshift]
  field_simp

/-- **V3 conserve la source ET le rapport premier local** ; c'est la seule des quatre qui n'est
pas un translaté simple (cf. `localEdgeDefect_eq_forces_critical`) :
`LOCAL_EDGE_CHANNEL_STATUS = TRANSLATE_TIMES_LOCAL_PRIME_DEFECT`. -/
theorem localEdgeChannelTerm_eq_defect_mul_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    localEdgeChannelTerm (canonicalCarrier ρ) s n
      = (canonicalCarrier ρ).source * localEdgeDefect (ρ : ℂ) n
        * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  simp only [localEdgeChannelTerm, canonicalCarrier_edgeCocycle, canonicalCarrier_source]
  have h := localEdgeTerm_eq_defect_mul_shifted (ρ : ℂ) s n
  calc reflectedRowCoeff ρ * transformedZeroEdgeCocycle (ρ : ℂ) n * primeDirichletWeight s n
      = reflectedRowCoeff ρ
        * (transformedZeroEdgeCocycle (ρ : ℂ) n * primeDirichletWeight s n) := by ring
    _ = reflectedRowCoeff ρ
        * (localEdgeDefect (ρ : ℂ) n * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n) := by
          rw [h]
    _ = reflectedRowCoeff ρ * localEdgeDefect (ρ : ℂ) n
        * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by ring

/-- **V4 est un translaté à constante**, la constante ne dépendant ni de `n`, ni du secteur :
`ACCUMULATED_CHANNEL_STATUS = SIMPLE_TRANSLATE / ORIENTATION_BLIND_CONSTANT`. -/
theorem accumulatedChannelTerm_eq_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) (s : ℂ) {n : ℕ} (hMn : M ≤ n) :
    accumulatedChannelTerm (canonicalCarrier ρ) M s n
      = (canonicalCarrier ρ).accumulationConstant M
        * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  have hprod : (∏ k ∈ Finset.Ico M n, (canonicalCarrier ρ).edgeCocycle k)
      = towerCharacter (p n : ℝ) (ρ : ℂ) / towerCharacter (p M : ℝ) (ρ : ℂ) := by
    simpa [CanonicalTrueZeroTransformedGrammarCarrier.toBlockHolonomy] using
      canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ hMn
  have hshift := towerCharacter_mul_primeDirichletWeight (ρ : ℂ) s n
  rw [accumulatedChannelTerm, hprod,
    CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant, ← hshift]
  simp only [canonicalCarrier_basePoint]
  ring

/-- **Sélection PAR THÉORÈME.** Des quatre réalisations, seule V3 fait apparaître un facteur
qui varie avec l'arête : V1, V2 et V4 sont des translatés à facteur constant, et par
`localEdgeDefect_eq_forces_critical` le facteur de V3 ne peut être constant que sur la droite
critique. Le tableau `EXACT_TERM_FORM` du cahier des charges est donc entièrement rempli par
des théorèmes. -/
theorem four_channel_comparison
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    (vertexCharacterTerm (canonicalCarrier ρ) s n
        = primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n)
      ∧ (rawSignatureTerm (canonicalCarrier ρ) s n
        = (canonicalCarrier ρ).source * primeDirichletWeight (s - ((ρ : ℂ) - 1 / 2)) n)
      ∧ (localEdgeChannelTerm (canonicalCarrier ρ) s n
        = (canonicalCarrier ρ).source * localEdgeDefect (ρ : ℂ) n
          * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n)
      ∧ (∀ M : ℕ, M ≤ n →
          accumulatedChannelTerm (canonicalCarrier ρ) M s n
            = (canonicalCarrier ρ).accumulationConstant M
              * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n) :=
  ⟨vertexCharacterTerm_eq_shifted ρ s n,
   rawSignatureTerm_eq_shifted ρ s n,
   localEdgeChannelTerm_eq_defect_mul_shifted ρ s n,
   fun M hM => accumulatedChannelTerm_eq_shifted ρ M s hM⟩

/-! ## §5 — SOMMATION PAR PARTIES DU COBORD TORDU LOCAL

Le cobord grammatical NON tordu télescope. Le cobord TORDU local ne télescope pas, parce que
le poids `B_n` varie avec `n`. On formalise ici l'identité d'Abel FINIE EXACTE — aucune
estimation n'est utilisée ni requise. -/

/-- Le poids d'arête tordu : cocycle transformé fois poids de Dirichlet premier. C'est le
`B_n` du cahier des charges. -/
noncomputable def twistedEdgeWeight (rho s : ℂ) (n : ℕ) : ℂ :=
  transformedZeroEdgeCocycle rho n * primeDirichletWeight s n

/-- **IDENTITÉ D'ABEL FINIE EXACTE**, sur une suite arbitraire `φ : ℕ → ℂ` et un poids
arbitraire `B : ℕ → ℂ`. Aucun contenu arithmétique : c'est l'identité algébrique pure qui sera
instanciée au cobord tordu local. -/
theorem abel_summation_finite (φ B : ℕ → ℂ) {M N : ℕ} (h : M ≤ N) :
    (∑ n ∈ Finset.Ico M N, (φ (n + 1) - φ n) * B n)
      = (φ N * B N - φ M * B M)
        - ∑ n ∈ Finset.Ico M N, φ (n + 1) * (B (n + 1) - B n) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
      rw [Finset.sum_Ico_succ_top hMN, Finset.sum_Ico_succ_top hMN, ih]
      ring

/-- **`LOCAL_TWISTED_COBOUNDARY_ABEL_IDENTITY`.** Le cobord tordu LOCAL du carrier, sur tout
bloc `[M,N)`, s'écrit exactement comme un terme de BORD moins une somme d'incréments du poids
tordu. Identité finie exacte : aucune hypothèse, aucune estimation.

`φ` y est le potentiel grammatical `phi` du dépôt (`Round26DF`), de sorte que
`φ(n+1) − φ(n)` est le cobord grammatical signé porté par le champ `signedTransition` du
carrier. -/
theorem localTwistedCoboundary_abel
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) {M N : ℕ} (h : M ≤ N) :
    (∑ n ∈ Finset.Ico M N,
        (canonicalCarrier ρ).source
          * (((phi (n + 1) : ℝ) - (phi n : ℝ) : ℝ) : ℂ)
          * (canonicalCarrier ρ).edgeCocycle n * primeDirichletWeight s n)
      = (canonicalCarrier ρ).source
          * (((phi N : ℝ) : ℂ) * twistedEdgeWeight (ρ : ℂ) s N
              - ((phi M : ℝ) : ℂ) * twistedEdgeWeight (ρ : ℂ) s M)
        - (canonicalCarrier ρ).source
          * ∑ n ∈ Finset.Ico M N,
              ((phi (n + 1) : ℝ) : ℂ)
                * (twistedEdgeWeight (ρ : ℂ) s (n + 1) - twistedEdgeWeight (ρ : ℂ) s n) := by
  have habel := abel_summation_finite (fun n => ((phi n : ℝ) : ℂ))
    (fun n => twistedEdgeWeight (ρ : ℂ) s n) h
  have hlhs : (∑ n ∈ Finset.Ico M N,
        (canonicalCarrier ρ).source
          * (((phi (n + 1) : ℝ) - (phi n : ℝ) : ℝ) : ℂ)
          * (canonicalCarrier ρ).edgeCocycle n * primeDirichletWeight s n)
      = (canonicalCarrier ρ).source
        * ∑ n ∈ Finset.Ico M N,
            (((phi (n + 1) : ℝ) : ℂ) - ((phi n : ℝ) : ℂ))
              * twistedEdgeWeight (ρ : ℂ) s n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [canonicalCarrier_source, twistedEdgeWeight, canonicalCarrier_edgeCocycle]
    push_cast
    ring
  rw [hlhs, habel]
  ring

/-- **Développement exact de l'incrément `ΔB_n`**, sur TROIS premiers consécutifs.

C'est le premier objet du dépôt dans lequel restent simultanément présents, sans qu'aucune
soit quotientée : la hauteur et le défaut radial (via `ρ − 1/2`), la variable analytique `s`,
et trois échelles premières consécutives `p_n, p_{n+1}, p_{n+2}`. Il n'est PAS le vieux cobord,
qui a été prouvé aveugle aux zéros au Tour 10DX. -/
theorem twistedEdgeWeight_increment (rho s : ℂ) (n : ℕ) :
    twistedEdgeWeight rho s (n + 1) - twistedEdgeWeight rho s n
      = localEdgeDefect rho (n + 1) * primeDirichletWeight (s + (rho - 1 / 2)) (n + 1)
        - localEdgeDefect rho n * primeDirichletWeight (s + (rho - 1 / 2)) n := by
  rw [twistedEdgeWeight, twistedEdgeWeight,
    localEdgeTerm_eq_defect_mul_shifted rho s (n + 1),
    localEdgeTerm_eq_defect_mul_shifted rho s n]

/-- Lecture explicite des trois premiers : l'incrément est une différence de deux termes dont
les arguments rationnels sont `p_{n+2}/p_{n+1}²` et `p_{n+1}/p_n²`. -/
theorem twistedEdgeWeight_increment_explicit (rho s : ℂ) (n : ℕ) :
    twistedEdgeWeight rho s (n + 1) - twistedEdgeWeight rho s n
      = towerCharacter ((p (n + 2) : ℝ) / ((p (n + 1) : ℝ)) ^ 2) rho
          * primeDirichletWeight (s + (rho - 1 / 2)) (n + 1)
        - towerCharacter ((p (n + 1) : ℝ) / ((p n : ℝ)) ^ 2) rho
          * primeDirichletWeight (s + (rho - 1 / 2)) n := by
  have h := twistedEdgeWeight_increment rho s n
  rw [h, localEdgeDefect, localEdgeDefect]

end RhGap

#check @RhGap.transformedZeroEdgeCocycle_eq_towerCharacter_ratio
#check @RhGap.localEdgeTerm_eq_defect_mul_shifted
#check @RhGap.localEdgeDefect_eq_forces_critical
#check @RhGap.four_channel_comparison
#check @RhGap.abel_summation_finite
#check @RhGap.localTwistedCoboundary_abel
#check @RhGap.twistedEdgeWeight_increment_explicit
