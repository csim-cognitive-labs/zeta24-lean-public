/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26FALocalEdgeChannel
import RhGapCriterion.Round26DOSplitInertTowerStep

/-!
# Tour 10EF / Round 26-FH — le carrier du PIVOT PREMIER CENTRAL, et l'incidence dynamique

Le bloc canonique du dépôt est `[p₂, p₃, p₄] = [5, 7, 11]`. Tous les tours précédents l'ont lu
par ses DEUX BORDS (`5` et `11`, via `towerCharacter (p₄/p₂)`). Ce module lit le bloc par son
CENTRE `7`, et raccorde ce centre au carrier Chebyshev/tour AVANT tout `tsum`.

Aucun théorème de ce module n'a `RiemannHypothesis` pour conclusion, et aucun n'utilise
`orientedFidelitySurface`, `CommonFactorWeldAt`, la normalité/unitarité de
`TrueZeroReflectedCrossOperator`, ni l'égalité des deux `localEdgeDefect`.

## Résultats

* **§0** — `7` est l'UNIQUE premier strictement entre `5` et `11`, et la version générique
  `p n < q < p (n+2) → q = p (n+1)` pour tout premier `q`. Le centre est déterminé par le RANG,
  et non par une moyenne : `(5+11)/2 = 8 ≠ 7` et `7² = 49 ≠ 55 = 5·11`.
* **§1** — les projecteurs `sourceOneProjector n = (1+σn)/2` et
  `targetOneProjector n = (1+σ(n+1))/2` sont les deux lectures du MÊME sommet, et
  `targetOneProjector n = sourceOneProjector (n+1)` par `rfl` : la loi d'incidence est une
  identité, pas une hypothèse.
* **§2** — le mot de support d'étage IMPAIR du bloc canonique est exactement `[0,1,0]` :
  seul le pivot `7` porte les étages impairs. Équivalent au motif `σ = [-1,+1,-1]`, lui-même
  équivalent à la paire de transitions `[τ51, τ15]`.
* **§3** — `centralPivotIncidenceFactorization` : `q_n · κ_n = q_{n+1} = q_{n+2} / κ_{n+1}`,
  et sa version MEMBRE-SENSITIVE (portant la source vrai-zéro) — le point central du tour.
* **§4** — décomposition produit/rapport : `κ_n · κ_{n+1}` ne lit que les deux BORDS
  (`q(p_{n+2}/p_n)`), tandis que `κ_n / κ_{n+1}` lit la COURBURE LOGARITHMIQUE du centre
  (`q(p_{n+1}²/(p_n p_{n+2}))`), de base canonique `49/55 ≠ 1`. La condition
  `edgeCurvature = 1` est de FORCE RH, donc interdite comme lemme intermédiaire.
* **§5** — coordonnées paire/impaire des deux gaps. Sur un retour ALTERNANT,
  `gapSkew ≡ -σn (mod 3)`, donc `gapSkew ≠ 0` : le bloc canonique est grammaticalement
  symétrique mais MÉTRIQUEMENT NON MIROIR. Sur un retour constant, `gapSkew ≡ 0 (mod 3)`.
* **§6** — la marque de Chebyshev CENTRÉE vaut `0` sur un retour constant et `3` sur un retour
  alternant, et le couple `(marque, σ du pivot)` sépare exactement les quatre motifs de retour.
* **§7** — **réponse à la question scientifique du tour.** Les deux incidences `τ51` (arête
  entrante) et `τ15` (arête sortante) du sommet `p_{n+1}` portent EXACTEMENT le même facteur
  membre-sensitive central `source · q(p_{n+1})`, AVANT tout `tsum`
  (`twoIncidences_share_central_member_sensitive_factor`). Ce qui est perdu n'est pas le
  facteur : c'est l'INDICE de Dirichlet — et le seul transport qui le réparerait est prouvé de
  FORCE RH (`centralPivotWeightTransport_forces_edgeCurvature_one`), donc jamais intermédiaire.
* **§8** — briques de battement 10EE : resynchronisation exacte de la phase de battement, et
  contre-modèle explicite `d_j = c ≠ 0` de la propagation dynamique.
-/

open Real Complex Finset
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ## §0 — LE CENTRE, AUDIT SANS INTERPRÉTATION -/

/-- **`CENTRAL_PRIME_UNIQUE_CANONICAL`, version générique.** Tout premier strictement compris
entre `p n` et `p (n+2)` est `p (n+1)`. Le centre du bloc à deux transitions est donc déterminé
par le RANG dans l'énumération, sans aucune donnée métrique. -/
theorem central_prime_unique {n q : ℕ} (hq : Nat.Prime q)
    (h1 : p n < q) (h2 : q < p (n + 2)) : q = p (n + 1) := by
  set m := Nat.count Nat.Prime q with hm
  have hpm : p m = q := Nat.nth_count hq
  have hlt1 : n < m := by
    by_contra h
    exact absurd (p_strictMono.monotone (Nat.not_lt.mp h)) (by rw [hpm]; omega)
  have hlt2 : m < n + 2 := by
    by_contra h
    exact absurd (p_strictMono.monotone (Nat.not_lt.mp h)) (by rw [hpm]; omega)
  have : m = n + 1 := by omega
  rw [← hpm, this]

/-- Le pivot canonique `7` est premier. -/
theorem canonical_pivot_prime : Nat.Prime (p 3) := p_prime 3

/-- Le pivot canonique est strictement encadré par les deux bords du bloc. -/
theorem canonical_pivot_between : p 2 < p 3 ∧ p 3 < p 4 := by
  rw [p_two, p_three, p_four]; omega

/-- **Unicité canonique.** Tout premier `q` avec `5 < q < 11` vaut `7`. -/
theorem canonical_center_unique {q : ℕ} (hq : Nat.Prime q) (h1 : 5 < q) (h2 : q < 11) :
    q = 7 := by
  have h := central_prime_unique (n := 2) hq (by rw [p_two]; exact h1)
    (by rw [show (2 : ℕ) + 2 = 4 from rfl, p_four]; exact h2)
  rwa [p_three] at h

/-- **`CENTER_ARITHMETIC = false`.** Le pivot n'est PAS le milieu arithmétique du bloc. -/
theorem canonical_center_not_arithmetic : ((p 2 : ℝ) + (p 4 : ℝ)) / 2 ≠ (p 3 : ℝ) := by
  rw [p_two, p_three, p_four]; norm_num

/-- **`CENTER_LOG = false`.** Le pivot n'est PAS le milieu logarithmique du bloc. -/
theorem canonical_center_not_logarithmic : ((p 3 : ℝ)) ^ 2 ≠ (p 2 : ℝ) * (p 4 : ℝ) := by
  rw [p_two, p_three, p_four]; norm_num

/-! ## §0bis — les trois signes grammaticaux du bloc canonique -/

theorem sigma_two : sigma 2 = -1 := by
  unfold sigma phi grammarPotentialV2
  rw [p_two]; norm_num

theorem sigma_three : sigma 3 = 1 := by
  unfold sigma phi grammarPotentialV2
  rw [p_three]; norm_num

theorem sigma_four : sigma 4 = -1 := by
  unfold sigma phi grammarPotentialV2
  rw [p_four]; norm_num

/-! ## §1 — PROJECTEURS SOURCE/CIBLE SUR LE MÊME SOMMET -/

/-- Projecteur de l'état `1` lu comme SOURCE de l'arête `n`. -/
def sourceOneProjector (n : ℕ) : ℝ := (1 + sigma n) / 2

/-- Projecteur de l'état `1` lu comme CIBLE de l'arête `n`. -/
def targetOneProjector (n : ℕ) : ℝ := (1 + sigma (n + 1)) / 2

/-- Le projecteur SOURCE est la somme des deux secteurs d'état source `1` (actif `Round26DL`). -/
theorem sourceOneProjector_eq_sectors {n : ℕ} (hn : 2 ≤ n) :
    sourceOneProjector n
      = grammarTransformIndicator Transform6.tau11 n
        + grammarTransformIndicator Transform6.tau15 n :=
  combinedChannel_m_one_weight_eq_source_one_sectors hn

/-- **Dual exact.** Le projecteur CIBLE est la somme des deux secteurs d'état cible `1`. -/
theorem targetOneProjector_eq_sectors {n : ℕ} (hn : 2 ≤ n) :
    targetOneProjector n
      = grammarTransformIndicator Transform6.tau11 n
        + grammarTransformIndicator Transform6.tau51 n := by
  rw [grammarTransformIndicator_tau11_walsh hn, grammarTransformIndicator_tau51_walsh hn,
    targetOneProjector]
  ring

/-- **`TARGET_SOURCE_PROJECTOR_CONTINUITY`.** La loi d'incidence : lire l'état `1` comme cible
de l'arête `n` ou comme source de l'arête `n+1` est la MÊME valeur `σ(n+1)`. C'est une identité
définitionnelle : aucune hypothèse n'intervient. -/
theorem targetOneProjector_eq_sourceOneProjector_succ (n : ℕ) :
    targetOneProjector n = sourceOneProjector (n + 1) := rfl

/-- Le sommet canonique `7` est d'état `1` dans les deux lectures. -/
theorem canonical_pivot_projectors :
    targetOneProjector 2 = 1 ∧ sourceOneProjector 3 = 1 := by
  constructor
  · rw [targetOneProjector, show (2 : ℕ) + 1 = 3 from rfl, sigma_three]; norm_num
  · rw [sourceOneProjector, sigma_three]; norm_num

/-- Les deux arêtes incidentes au pivot canonique sont exactement `τ51` (entrante) et `τ15`
(sortante). -/
theorem canonical_pivot_edges :
    transformOf (p 2 % 6) (p 3 % 6) = Transform6.tau51
      ∧ transformOf (p 3 % 6) (p 4 % 6) = Transform6.tau15 := by
  rw [p_two, p_three, p_four]
  exact ⟨rfl, rfl⟩

/-! ## §2 — LE PIVOT IMPAIR CANONIQUE -/

/-- Le support d'étage IMPAIR est porté exactement par les sommets d'état `1`. -/
theorem odd_floor_support_iff {n : ℕ} {m : ℕ} (hm : Odd m) :
    (1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ sigma n = 1 := by
  rw [combined_floor_weight_ne_zero_iff m]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (Nat.not_even_iff_odd.mpr hm)
  · exact fun h => Or.inl h

/-- **`ODD_FLOOR_CANONICAL_PIVOT`.** Le mot de support d'étage impair du bloc canonique
`[5,7,11]` est exactement `[0,1,0]` : seul le pivot survit aux étages impairs. -/
theorem canonical_odd_floor_support_word {m : ℕ} (hm : Odd m) :
    (1 + (sigma 2 : ℂ) ^ m) = 0
      ∧ (1 + (sigma 3 : ℂ) ^ m) ≠ 0
      ∧ (1 + (sigma 4 : ℂ) ^ m) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact absurd ((odd_floor_support_iff hm).mp h) (by rw [sigma_two]; norm_num)
  · exact (odd_floor_support_iff hm).mpr sigma_three
  · by_contra h
    exact absurd ((odd_floor_support_iff hm).mp h) (by rw [sigma_four]; norm_num)

/-- **Équivalence de retour de longueur 2.** Le mot de support impair `[0,1,0]`, le motif de
signes `[-1,+1,-1]` et la paire de transitions `[τ51, τ15]` sont trois lectures du MÊME objet. -/
theorem oddFloorPivot_iff_sigmaPattern {n m : ℕ} (hm : Odd m) :
    ((1 + (sigma n : ℂ) ^ m) = 0 ∧ (1 + (sigma (n + 1) : ℂ) ^ m) ≠ 0
        ∧ (1 + (sigma (n + 2) : ℂ) ^ m) = 0)
      ↔ (sigma n = -1 ∧ sigma (n + 1) = 1 ∧ sigma (n + 2) = -1) := by
  have key : ∀ k : ℕ, ((1 + (sigma k : ℂ) ^ m) = 0) ↔ sigma k = -1 := by
    intro k
    constructor
    · intro h
      rcases sigma_eq_one_or_neg_one k with h1 | h1
      · exact absurd ((odd_floor_support_iff hm).mpr h1) (by rw [h]; simp)
      · exact h1
    · intro h
      by_contra hc
      exact absurd ((odd_floor_support_iff hm).mp hc) (by rw [h]; norm_num)
  rw [key n, key (n + 2), odd_floor_support_iff hm]

/-- Le motif de signes `[-1,+1,-1]` est exactement la paire de transitions `[τ51, τ15]`. -/
theorem sigmaPattern_iff_transitionPair {n : ℕ} (hn : 2 ≤ n) :
    (sigma n = -1 ∧ sigma (n + 1) = 1 ∧ sigma (n + 2) = -1)
      ↔ (grammarTransformIndicator Transform6.tau51 n = 1
          ∧ grammarTransformIndicator Transform6.tau15 (n + 1) = 1) := by
  have e51 := grammarTransformIndicator_tau51_walsh hn
  have e15 : grammarTransformIndicator Transform6.tau15 (n + 1)
      = (1 + sigma (n + 1)) * (1 - sigma (n + 2)) / 4 :=
    grammarTransformIndicator_tau15_walsh (show 2 ≤ n + 1 by omega)
  rw [e51, e15]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    norm_num
  · rintro ⟨ha, hb⟩
    have g0 : sigma n = -1 := by
      rcases sigma_eq_one_or_neg_one n with h | h
      · rw [h] at ha; norm_num at ha
      · exact h
    have g1 : sigma (n + 1) = 1 := by
      rcases sigma_eq_one_or_neg_one (n + 1) with h | h
      · exact h
      · rw [h] at ha; norm_num at ha
    have g2 : sigma (n + 2) = -1 := by
      rcases sigma_eq_one_or_neg_one (n + 2) with h | h
      · rw [g1, h] at hb; norm_num at hb
      · exact h
    exact ⟨g0, g1, g2⟩

/-! ## §3 — FACTORISATION SPECTRALE DE L'INCIDENCE CENTRALE

On note `q_n(ρ) = towerCharacter (p n) ρ` et `κ_n = transformedZeroEdgeCocycle ρ n`. -/

/-- Le cocycle d'arête ne s'annule jamais. -/
theorem transformedZeroEdgeCocycle_ne_zero (rho : ℂ) (n : ℕ) :
    transformedZeroEdgeCocycle rho n ≠ 0 := by
  rw [transformedZeroEdgeCocycle_eq_towerCharacter_ratio]
  exact div_ne_zero (towerCharacter_ne_zero (p_pos_real (n + 1)) rho)
    (towerCharacter_ne_zero (p_pos_real n) rho)

/-- **Incidence ENTRANTE.** Le caractère du bord gauche, transporté par le cocycle de l'arête
entrante, EST le caractère du pivot : `q_n · κ_n = q_{n+1}`. -/
theorem towerCharacter_mul_edgeCocycle (rho : ℂ) (n : ℕ) :
    towerCharacter (p n : ℝ) rho * transformedZeroEdgeCocycle rho n
      = towerCharacter (p (n + 1) : ℝ) rho := by
  have hne : towerCharacter (p n : ℝ) rho ≠ 0 := towerCharacter_ne_zero (p_pos_real n) rho
  rw [transformedZeroEdgeCocycle_eq_towerCharacter_ratio]
  field_simp

/-- **Incidence SORTANTE.** Le caractère du bord droit, remonté par le cocycle de l'arête
sortante, EST le même caractère du pivot : `q_{n+2} / κ_{n+1} = q_{n+1}`. -/
theorem towerCharacter_div_edgeCocycle (rho : ℂ) (n : ℕ) :
    towerCharacter (p (n + 2) : ℝ) rho / transformedZeroEdgeCocycle rho (n + 1)
      = towerCharacter (p (n + 1) : ℝ) rho := by
  have hcoc : transformedZeroEdgeCocycle rho (n + 1)
      = towerCharacter (p (n + 2) : ℝ) rho / towerCharacter (p (n + 1) : ℝ) rho :=
    transformedZeroEdgeCocycle_eq_towerCharacter_ratio rho (n + 1)
  have h1 : towerCharacter (p (n + 1) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 1)) rho
  have h2 : towerCharacter (p (n + 2) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 2)) rho
  rw [hcoc]
  field_simp

/-- **`CENTRAL_SPECTRAL_INCIDENCE_FACTORIZATION`.** Les deux incidences du pivot `p_{n+1}`
produisent la MÊME quantité spectrale. C'est le point central du tour, à l'échelle du seul
caractère de tour. -/
theorem centralPivotIncidenceFactorization (rho : ℂ) (n : ℕ) :
    towerCharacter (p n : ℝ) rho * transformedZeroEdgeCocycle rho n
      = towerCharacter (p (n + 2) : ℝ) rho / transformedZeroEdgeCocycle rho (n + 1) := by
  rw [towerCharacter_mul_edgeCocycle, towerCharacter_div_edgeCocycle]

/-- Spécialisation canonique sur `[5, 7, 11]`. -/
theorem canonicalCentralPivotIncidence (rho : ℂ) :
    towerCharacter (5 : ℝ) rho * transformedZeroEdgeCocycle rho 2 = towerCharacter (7 : ℝ) rho
      ∧ towerCharacter (11 : ℝ) rho / transformedZeroEdgeCocycle rho 3
          = towerCharacter (7 : ℝ) rho := by
  have h2 : ((p 2 : ℕ) : ℝ) = 5 := by rw [p_two]; norm_num
  have h3 : ((p 3 : ℕ) : ℝ) = 7 := by rw [p_three]; norm_num
  have h4 : ((p 4 : ℕ) : ℝ) = 11 := by rw [p_four]; norm_num
  constructor
  · have := towerCharacter_mul_edgeCocycle rho 2
    rwa [h2, show (2 : ℕ) + 1 = 3 from rfl, h3] at this
  · have := towerCharacter_div_edgeCocycle rho 2
    rwa [show (2 : ℕ) + 2 = 4 from rfl, h4, show (2 : ℕ) + 1 = 3 from rfl, h3] at this

/-- **`MEMBER_SENSITIVE_CENTRAL_FACTORIZATION`.** La même factorisation, mais PORTANT la source
vrai-zéro `reflectedRowCoeff ρ` du carrier canonique. Aucune donnée grammaticale, aucune
orientation, aucun `tsum` n'intervient ; l'énoncé vaut pour TOUT vrai zéro non trivial et NE
conclut RIEN sur `Re ρ`. -/
theorem centralPivotMemberSensitiveFactorization
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).source * towerCharacter (p n : ℝ) (ρ : ℂ)
        * (canonicalCarrier ρ).edgeCocycle n
      = (canonicalCarrier ρ).source * towerCharacter (p (n + 1) : ℝ) (ρ : ℂ)
    ∧ (canonicalCarrier ρ).source * towerCharacter (p (n + 2) : ℝ) (ρ : ℂ)
        / (canonicalCarrier ρ).edgeCocycle (n + 1)
      = (canonicalCarrier ρ).source * towerCharacter (p (n + 1) : ℝ) (ρ : ℂ) := by
  simp only [canonicalCarrier_edgeCocycle]
  constructor
  · rw [mul_assoc, towerCharacter_mul_edgeCocycle]
  · rw [mul_div_assoc, towerCharacter_div_edgeCocycle]

/-! ## §4 — PRODUIT DES ARÊTES CONTRE COURBURE DU CENTRE -/

/-- Produit des deux cocycles d'arête incidents au pivot. -/
def edgeProduct (rho : ℂ) (n : ℕ) : ℂ :=
  transformedZeroEdgeCocycle rho n * transformedZeroEdgeCocycle rho (n + 1)

/-- Rapport des deux cocycles d'arête incidents au pivot. -/
def edgeCurvature (rho : ℂ) (n : ℕ) : ℂ :=
  transformedZeroEdgeCocycle rho n / transformedZeroEdgeCocycle rho (n + 1)

/-- **`EDGE_PRODUCT = boundary transport`.** Le produit des deux arêtes ne lit QUE les deux
bords du bloc : le pivot disparaît identiquement. -/
theorem edgeProduct_eq_boundary_transport (rho : ℂ) (n : ℕ) :
    edgeProduct rho n = towerCharacter ((p (n + 2) : ℝ) / (p n : ℝ)) rho := by
  have h1 : towerCharacter (p (n + 1) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 1)) rho
  have h0 : towerCharacter (p n : ℝ) rho ≠ 0 := towerCharacter_ne_zero (p_pos_real n) rho
  have hcoc : transformedZeroEdgeCocycle rho (n + 1)
      = towerCharacter (p (n + 2) : ℝ) rho / towerCharacter (p (n + 1) : ℝ) rho :=
    transformedZeroEdgeCocycle_eq_towerCharacter_ratio rho (n + 1)
  rw [edgeProduct, transformedZeroEdgeCocycle_eq_towerCharacter_ratio, hcoc,
    towerCharacter_div (p_pos_real (n + 2)) (p_pos_real n)]
  field_simp

/-- **`EDGE_RATIO = central log-curvature`.** Le rapport des deux arêtes lit exactement la
position LOGARITHMIQUE du pivot dans son bloc : `p_{n+1}² / (p_n · p_{n+2})`. -/
theorem edgeCurvature_eq_central_log_curvature (rho : ℂ) (n : ℕ) :
    edgeCurvature rho n
      = towerCharacter (((p (n + 1) : ℝ)) ^ 2 / ((p n : ℝ) * (p (n + 2) : ℝ))) rho := by
  have h1 : towerCharacter (p (n + 1) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 1)) rho
  have h0 : towerCharacter (p n : ℝ) rho ≠ 0 := towerCharacter_ne_zero (p_pos_real n) rho
  have h2 : towerCharacter (p (n + 2) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 2)) rho
  have hcoc : transformedZeroEdgeCocycle rho (n + 1)
      = towerCharacter (p (n + 2) : ℝ) rho / towerCharacter (p (n + 1) : ℝ) rho :=
    transformedZeroEdgeCocycle_eq_towerCharacter_ratio rho (n + 1)
  rw [edgeCurvature, transformedZeroEdgeCocycle_eq_towerCharacter_ratio, hcoc,
    towerCharacter_div (pow_pos (p_pos_real (n + 1)) 2)
      (mul_pos (p_pos_real n) (p_pos_real (n + 2))),
    towerCharacter_sq_base (p_pos_real (n + 1)),
    towerCharacter_mul_base (p_pos_real n) (p_pos_real (n + 2))]
  field_simp

/-- La base de courbure centrale du bloc canonique vaut `49/55`, différente de `1`. -/
theorem canonical_center_curvature_base :
    ((p 3 : ℝ)) ^ 2 / ((p 2 : ℝ) * (p 4 : ℝ)) = 49 / 55 := by
  rw [p_two, p_three, p_four]; norm_num

/-- **`EDGE_RATIO_EQ_ONE = FORBIDDEN AS INTERMEDIATE`.** Si la courbure d'arête du bloc
canonique vaut `1`, alors `Re ρ = 1/2` : cette égalité est de FORCE RH et ne peut donc jamais
servir d'étape intermédiaire. -/
theorem edgeCurvature_eq_one_forces_critical {rho : ℂ} (h : edgeCurvature rho 2 = 1) :
    rho.re = 1 / 2 := by
  have hbase : edgeCurvature rho 2 = towerCharacter ((49 : ℝ) / 55) rho := by
    rw [edgeCurvature_eq_central_log_curvature, show (2 : ℕ) + 1 = 3 from rfl,
      show (2 : ℕ) + 2 = 4 from rfl, canonical_center_curvature_base]
  have hone : towerCharacter ((49 : ℝ) / 55) rho = 1 := by rw [← hbase]; exact h
  have hprod : towerCharacter ((55 : ℝ) / 49) rho * towerCharacter ((49 : ℝ) / 55) rho = 1 := by
    rw [← towerCharacter_mul_base (by norm_num) (by norm_num),
      show (55 : ℝ) / 49 * ((49 : ℝ) / 55) = 1 by norm_num]
    simp [towerCharacter]
  rw [hone, mul_one] at hprod
  have hlt : (1 : ℝ) < (55 : ℝ) / 49 := by norm_num
  exact (norm_towerCharacter_eq_one_iff hlt rho).mp (by rw [hprod, norm_one])

/-! ## §5 — COORDONNÉES PAIRE/IMPAIRE DES DEUX GAPS -/

/-- Partie PAIRE (symétrique) d'une paire de gaps. -/
def gapSym (a b : ℝ) : ℝ := (a + b) / 2

/-- Partie IMPAIRE (antisymétrique) d'une paire de gaps. -/
def gapSkew (a b : ℝ) : ℝ := (b - a) / 2

/-- Algèbre du renversement : la partie paire est invariante. -/
theorem gapSym_reversal (a b : ℝ) : gapSym b a = gapSym a b := by unfold gapSym; ring

/-- Algèbre du renversement : la partie impaire change de signe. -/
theorem gapSkew_reversal (a b : ℝ) : gapSkew b a = -gapSkew a b := by unfold gapSkew; ring

/-- Partie paire des deux gaps du bloc `[p_n, p_{n+1}, p_{n+2}]`. -/
def blockGapSym (n : ℕ) : ℝ := gapSym (g n : ℝ) (g (n + 1) : ℝ)

/-- Partie impaire des deux gaps du bloc `[p_n, p_{n+1}, p_{n+2}]`. -/
def blockGapSkew (n : ℕ) : ℝ := gapSkew (g n : ℝ) (g (n + 1) : ℝ)

/-- Le potentiel se lit sur le signe. -/
theorem phi_eq_of_sigma (n : ℕ) : phi n = (1 - sigma n) / 2 := by unfold sigma; ring

/-- L'indicateur de changement se lit sur les deux signes adjacents. -/
theorem cross_eq_of_sigma {n : ℕ} (hn : 2 ≤ n) :
    cross n = (1 - sigma n * sigma (n + 1)) / 2 := by
  have h := one_sub_two_cross_eq_sigma_mul hn
  linarith

/-- **`GAP_SKEW_GRAMMAR_RESIDUE`, cas ALTERNANT.** Sur un retour alternant
(`σ_{n+1} = -σ_n`, `σ_{n+2} = σ_n`), la partie impaire des deux gaps est congrue à `-σ_n`
modulo `3`. -/
theorem gapSkew_grammar_residue_alternating {n : ℕ} (hn : 2 ≤ n)
    (halt : sigma (n + 1) = -sigma n) (hret : sigma (n + 2) = sigma n) :
    ∃ m : ℤ, blockGapSkew n = 3 * (m : ℝ) - sigma n := by
  obtain ⟨kL, hkL⟩ := gap_eq_six_mul_add_cross_add_coboundary hn
  obtain ⟨kR, hkR0⟩ := gap_eq_six_mul_add_cross_add_coboundary (show 2 ≤ n + 1 by omega)
  have hkR : (g (n + 1) : ℝ)
      = 6 * (kR : ℝ) + 3 * cross (n + 1) + (phi (n + 2) - phi (n + 1)) := hkR0
  have hc0 : cross n = (1 - sigma n * sigma (n + 1)) / 2 := cross_eq_of_sigma hn
  have hc1 : cross (n + 1) = (1 - sigma (n + 1) * sigma (n + 2)) / 2 :=
    cross_eq_of_sigma (show 2 ≤ n + 1 by omega)
  refine ⟨kR - kL, ?_⟩
  unfold blockGapSkew gapSkew
  rw [hkL, hkR, hc0, hc1, phi_eq_of_sigma n, phi_eq_of_sigma (n + 1), phi_eq_of_sigma (n + 2),
    halt, hret]
  push_cast
  ring

/-- **`GAP_SKEW_GRAMMAR_RESIDUE`, cas CONSTANT.** Sur un retour constant, la partie impaire des
deux gaps est congrue à `0` modulo `3`. -/
theorem gapSkew_grammar_residue_constant {n : ℕ} (hn : 2 ≤ n)
    (h1 : sigma (n + 1) = sigma n) (h2 : sigma (n + 2) = sigma n) :
    ∃ m : ℤ, blockGapSkew n = 3 * (m : ℝ) := by
  obtain ⟨kL, hkL⟩ := gap_eq_six_mul_add_cross_add_coboundary hn
  obtain ⟨kR, hkR0⟩ := gap_eq_six_mul_add_cross_add_coboundary (show 2 ≤ n + 1 by omega)
  have hkR : (g (n + 1) : ℝ)
      = 6 * (kR : ℝ) + 3 * cross (n + 1) + (phi (n + 2) - phi (n + 1)) := hkR0
  have hc0 : cross n = (1 - sigma n * sigma (n + 1)) / 2 := cross_eq_of_sigma hn
  have hc1 : cross (n + 1) = (1 - sigma (n + 1) * sigma (n + 2)) / 2 :=
    cross_eq_of_sigma (show 2 ≤ n + 1 by omega)
  refine ⟨kR - kL, ?_⟩
  unfold blockGapSkew gapSkew
  rw [hkL, hkR, hc0, hc1, phi_eq_of_sigma n, phi_eq_of_sigma (n + 1), phi_eq_of_sigma (n + 2),
    h1, h2]
  push_cast
  ring

/-- **NO-GO MÉTRIQUE, à préserver.** Un retour ALTERNANT ne peut JAMAIS avoir ses deux gaps
égaux. Le bloc canonique `[5,7,11]` est donc grammaticalement symétrique (il revient à son état
de départ) mais MÉTRIQUEMENT NON MIROIR (`g = 2` puis `g = 4`). -/
theorem alternating_return_gaps_ne {n : ℕ} (hn : 2 ≤ n)
    (halt : sigma (n + 1) = -sigma n) (hret : sigma (n + 2) = sigma n) :
    g n ≠ g (n + 1) := by
  intro heq
  obtain ⟨m, hm⟩ := gapSkew_grammar_residue_alternating hn halt hret
  have hz : blockGapSkew n = 0 := by
    unfold blockGapSkew gapSkew
    rw [heq]; ring
  rw [hz] at hm
  rcases sigma_eq_one_or_neg_one n with hs | hs <;> rw [hs] at hm
  · have hr : (3 : ℝ) * (m : ℝ) = 1 := by linarith
    have hi : (3 : ℤ) * m = 1 := by exact_mod_cast hr
    omega
  · have hr : (3 : ℝ) * (m : ℝ) = -1 := by linarith
    have hi : (3 : ℤ) * m = -1 := by exact_mod_cast hr
    omega

/-- Le bloc canonique réalise bien le cas alternant, avec des gaps `2` puis `4`. -/
theorem canonical_block_gaps : g 2 = 2 ∧ g 3 = 4 := by
  constructor
  · unfold g; rw [show (2 : ℕ) + 1 = 3 from rfl, p_two, p_three]; norm_num
  · unfold g; rw [show (3 : ℕ) + 1 = 4 from rfl, p_three, p_four]; norm_num

/-! ## §6 — CHEBYSHEV CENTRÉ -/

/-- Cœur grammatical de la marque de Chebyshev centrée : deux indicateurs de changement et un
cobord de potentiel télescopé. -/
def centeredChebyshevMarkCore (n : ℕ) : ℝ :=
  (3 / 2) * (cross n + cross (n + 1)) + (1 / 2) * (phi (n + 2) - phi n)

/-- **La marque de Chebyshev CENTRÉE.** C'est l'incrément de l'erreur au point milieu, recentré
par le logarithme du PIVOT `p_{n+1}` et défalqué de ses deux relevés entiers. -/
def centeredChebyshevGrammarMark (n : ℕ) (kL kR : ℤ) : ℝ :=
  primeGapMidpointError (n + 1) - primeGapMidpointError n + Real.log (p (n + 1))
    - 3 * ((kL : ℝ) + (kR : ℝ))

/-- La marque centrée EST son cœur grammatical, pour les deux relevés fournis par `Round26DF`. -/
theorem centeredChebyshevGrammarMark_eq_core {n : ℕ} (hn : 2 ≤ n) :
    ∃ kL kR : ℤ, centeredChebyshevGrammarMark n kL kR = centeredChebyshevMarkCore n := by
  obtain ⟨k, k', hk⟩ := primeGapMidpointError_succ_sub_grammar hn
  refine ⟨k, k', ?_⟩
  unfold centeredChebyshevGrammarMark centeredChebyshevMarkCore
  rw [hk]
  ring

/-- Sur un RETOUR, la marque centrée ne dépend que du produit `σ_n · σ_{n+1}`. -/
theorem centeredChebyshevMarkCore_on_return {n : ℕ} (hn : 2 ≤ n)
    (hret : sigma (n + 2) = sigma n) :
    centeredChebyshevMarkCore n = 3 * (1 - sigma n * sigma (n + 1)) / 2 := by
  have hc0 : cross n = (1 - sigma n * sigma (n + 1)) / 2 := cross_eq_of_sigma hn
  have hc1 : cross (n + 1) = (1 - sigma (n + 1) * sigma (n + 2)) / 2 :=
    cross_eq_of_sigma (show 2 ≤ n + 1 by omega)
  unfold centeredChebyshevMarkCore
  rw [hc0, hc1, phi_eq_of_sigma n, phi_eq_of_sigma (n + 2), hret]
  ring

/-- **`CENTERED_CHEBYSHEV_MARK`, retour CONSTANT : marque `0`.** -/
theorem centeredChebyshevMarkCore_constant_return {n : ℕ} (hn : 2 ≤ n)
    (h1 : sigma (n + 1) = sigma n) (hret : sigma (n + 2) = sigma n) :
    centeredChebyshevMarkCore n = 0 := by
  rw [centeredChebyshevMarkCore_on_return hn hret, h1]
  have hs := sigma_mul_self n
  linarith

/-- **`CENTERED_CHEBYSHEV_MARK`, retour ALTERNANT : marque `3`.** -/
theorem centeredChebyshevMarkCore_alternating_return {n : ℕ} (hn : 2 ≤ n)
    (halt : sigma (n + 1) = -sigma n) (hret : sigma (n + 2) = sigma n) :
    centeredChebyshevMarkCore n = 3 := by
  rw [centeredChebyshevMarkCore_on_return hn hret, halt]
  have hs := sigma_mul_self n
  linarith

/-- Les quatre motifs de retour sont exactement les deux valeurs de marque, croisées avec les
deux états du pivot. -/
theorem four_return_motifs {n : ℕ} (hn : 2 ≤ n) (hret : sigma (n + 2) = sigma n) :
    (sigma (n + 1) = sigma n ∧ centeredChebyshevMarkCore n = 0)
      ∨ (sigma (n + 1) = -sigma n ∧ centeredChebyshevMarkCore n = 3) := by
  rcases sigma_eq_one_or_neg_one n with h0 | h0 <;>
    rcases sigma_eq_one_or_neg_one (n + 1) with h1 | h1
  · exact Or.inl ⟨by rw [h0, h1], centeredChebyshevMarkCore_constant_return hn (by rw [h0, h1])
      hret⟩
  · exact Or.inr ⟨by simp [h0, h1],
      centeredChebyshevMarkCore_alternating_return hn (by simp [h0, h1]) hret⟩
  · exact Or.inr ⟨by simp [h0, h1],
      centeredChebyshevMarkCore_alternating_return hn (by simp [h0, h1]) hret⟩
  · exact Or.inl ⟨by rw [h0, h1], centeredChebyshevMarkCore_constant_return hn (by rw [h0, h1])
      hret⟩

/-- **Chebyshev centré + état du pivot RÉCUPÈRENT la grammaire locale complète du bloc à deux
transitions.** Deux retours qui ont la même marque centrée et le même état de pivot ont les
TROIS mêmes signes grammaticaux. -/
theorem centeredMark_and_pivot_separate_return_motifs {n n' : ℕ} (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hret : sigma (n + 2) = sigma n) (hret' : sigma (n' + 2) = sigma n')
    (hmark : centeredChebyshevMarkCore n = centeredChebyshevMarkCore n')
    (hpiv : sigma (n + 1) = sigma (n' + 1)) :
    sigma n = sigma n' ∧ sigma (n + 1) = sigma (n' + 1) ∧ sigma (n + 2) = sigma (n' + 2) := by
  rw [centeredChebyshevMarkCore_on_return hn hret,
    centeredChebyshevMarkCore_on_return hn' hret'] at hmark
  have hprod : sigma n * sigma (n + 1) = sigma n' * sigma (n' + 1) := by linarith
  rw [← hpiv] at hprod
  have hs := sigma_mul_self (n + 1)
  have h2 : sigma n * sigma (n + 1) * sigma (n + 1)
      = sigma n' * sigma (n + 1) * sigma (n + 1) := by rw [hprod]
  rw [mul_assoc, mul_assoc, hs, mul_one, mul_one] at h2
  exact ⟨h2, hpiv, by rw [hret, hret', h2]⟩

/-! ## §7 — COMPOSITION AVEC LE CARRIER, AVANT TOUT `tsum`

C'est la question scientifique du tour. On travaille exclusivement sur `localEdgeChannelTerm`
(`Round26FA`), c'est-à-dire sur le TERME du canal d'arête local du carrier canonique, jamais sur
une somme. -/

/-- **Le facteur membre-sensitive CENTRAL** : la source vrai-zéro du carrier, multipliée par le
caractère de tour au PIVOT `p_{n+1}`. Aucune donnée grammaticale, aucune orientation. -/
def centralPivotCarrierFactor (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) : ℂ :=
  (canonicalCarrier ρ).source * towerCharacter (p (n + 1) : ℝ) (ρ : ℂ)

theorem centralPivotCarrierFactor_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    centralPivotCarrierFactor ρ n ≠ 0 :=
  mul_ne_zero (canonicalCarrier_source_ne_zero ρ)
    (towerCharacter_ne_zero (p_pos_real (n + 1)) (ρ : ℂ))

/-- Identité de base : le poids de Dirichlet tordu par le cocycle d'arête est le caractère du
bord DROIT fois le poids translaté à l'indice GAUCHE. -/
theorem edgeCocycle_weight_eq_rightChar_mul_translate (rho s : ℂ) (n : ℕ) :
    transformedZeroEdgeCocycle rho n * primeDirichletWeight s n
      = towerCharacter (p (n + 1) : ℝ) rho * primeDirichletWeight (s - (rho - 1 / 2)) n := by
  have hne : towerCharacter (p n : ℝ) rho ≠ 0 := towerCharacter_ne_zero (p_pos_real n) rho
  have hshift : towerCharacter (p n : ℝ) rho * primeDirichletWeight (s - (rho - 1 / 2)) n
      = primeDirichletWeight s n := by
    have h := towerCharacter_mul_primeDirichletWeight rho (s - (rho - 1 / 2)) n
    rwa [show s - (rho - 1 / 2) + (rho - 1 / 2) = s by ring] at h
  rw [transformedZeroEdgeCocycle_eq_towerCharacter_ratio, ← hshift]
  field_simp

/-- **INCIDENCE ENTRANTE `τ51` du pivot `p_{n+1}`.** Le terme du canal d'arête local sur l'arête
`n` est EXACTEMENT le facteur central membre-sensitive, fois un poids de Dirichlet TRANSLATÉ pur
à l'indice `n`. -/
theorem incomingIncidence_eq_central_mul_translate
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    localEdgeChannelTerm (canonicalCarrier ρ) s n
      = centralPivotCarrierFactor ρ n * primeDirichletWeight (s - ((ρ : ℂ) - 1 / 2)) n := by
  simp only [localEdgeChannelTerm, centralPivotCarrierFactor, canonicalCarrier_edgeCocycle,
    mul_assoc]
  rw [edgeCocycle_weight_eq_rightChar_mul_translate]

/-- Le caractère du pivot absorbe exactement le défaut local de l'arête SORTANTE. -/
theorem pivotChar_mul_localEdgeDefect (rho : ℂ) (n : ℕ) :
    towerCharacter (p (n + 1) : ℝ) rho * localEdgeDefect rho (n + 1)
      = transformedZeroEdgeCocycle rho (n + 1) := by
  have h1 : towerCharacter (p (n + 1) : ℝ) rho ≠ 0 :=
    towerCharacter_ne_zero (p_pos_real (n + 1)) rho
  have hdef : localEdgeDefect rho (n + 1)
      = towerCharacter (p (n + 2) : ℝ) rho / (towerCharacter (p (n + 1) : ℝ) rho) ^ 2 :=
    localEdgeDefect_eq_ratio rho (n + 1)
  have hcoc : transformedZeroEdgeCocycle rho (n + 1)
      = towerCharacter (p (n + 2) : ℝ) rho / towerCharacter (p (n + 1) : ℝ) rho :=
    transformedZeroEdgeCocycle_eq_towerCharacter_ratio rho (n + 1)
  rw [hdef, hcoc]
  field_simp

/-- **INCIDENCE SORTANTE `τ15` du pivot `p_{n+1}`.** Le terme du canal d'arête local sur l'arête
`n+1` est EXACTEMENT le MÊME facteur central membre-sensitive, fois le défaut local de l'arête
sortante, fois le poids de Dirichlet non translaté à l'indice `n+1`. -/
theorem outgoingIncidence_eq_central_mul_defect
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    localEdgeChannelTerm (canonicalCarrier ρ) s (n + 1)
      = centralPivotCarrierFactor ρ n * localEdgeDefect (ρ : ℂ) (n + 1)
        * primeDirichletWeight s (n + 1) := by
  simp only [localEdgeChannelTerm, centralPivotCarrierFactor, canonicalCarrier_edgeCocycle]
  rw [← pivotChar_mul_localEdgeDefect]
  ring

/-- **RÉPONSE À LA QUESTION SCIENTIFIQUE DU TOUR (partie POSITIVE).**

Les deux incidences `τ51` (arête entrante `n`) et `τ15` (arête sortante `n+1`) du sommet
`p_{n+1}` sont bien deux lectures d'un MÊME facteur membre-sensitive central
`source · q(p_{n+1})`, et cette factorisation est établie AU NIVEAU DU TERME du canal
Chebyshev/Perron du carrier, donc AVANT tout `totalColumnBridge` / `tsum`.

Le facteur commun ne dépend ni de l'orientation, ni du secteur, ni de la grammaire : il ne
dépend que du vrai zéro et du PIVOT. -/
theorem twoIncidences_share_central_member_sensitive_factor
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    ∃ rIn rOut : ℂ,
      localEdgeChannelTerm (canonicalCarrier ρ) s n = centralPivotCarrierFactor ρ n * rIn
        ∧ localEdgeChannelTerm (canonicalCarrier ρ) s (n + 1)
            = centralPivotCarrierFactor ρ n * rOut
        ∧ rIn = primeDirichletWeight (s - ((ρ : ℂ) - 1 / 2)) n
        ∧ rOut = localEdgeDefect (ρ : ℂ) (n + 1) * primeDirichletWeight s (n + 1) := by
  refine ⟨primeDirichletWeight (s - ((ρ : ℂ) - 1 / 2)) n,
    localEdgeDefect (ρ : ℂ) (n + 1) * primeDirichletWeight s (n + 1),
    incomingIncidence_eq_central_mul_translate ρ s n, ?_, rfl, rfl⟩
  rw [outgoingIncidence_eq_central_mul_defect, mul_assoc]

/-! ### Ce qui est PERDU : l'indice de Dirichlet, et pourquoi le réparer est de force RH -/

/-- **NO-GO D'INDICE.** L'incidence ENTRANTE ne peut PAS être réécrite comme un multiple
constant du poids de Dirichlet au PIVOT. Le facteur central est partagé, mais l'INDICE de
Dirichlet ne l'est pas — et cette perte est un théorème, pas une lacune. -/
theorem incoming_incidence_not_pivot_indexed
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    ¬ ∃ c : ℂ, ∀ s : ℂ,
        localEdgeChannelTerm (canonicalCarrier ρ) s n = c * primeDirichletWeight s (n + 1) := by
  rintro ⟨c, hc⟩
  have hpn : (1 : ℕ) < p n := (p_prime n).one_lt
  have hpn1 : (1 : ℕ) < p (n + 1) := (p_prime (n + 1)).one_lt
  have hlt : p n < p (n + 1) := p_strictMono (Nat.lt_succ_self n)
  have hcast0 : ((p n : ℕ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (p n : ℝ) := p_pos_real n
    exact_mod_cast ne_of_gt this
  have hcast1 : ((p (n + 1) : ℕ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (p (n + 1) : ℝ) := p_pos_real (n + 1)
    exact_mod_cast ne_of_gt this
  set A : ℂ := (canonicalCarrier ρ).source * transformedZeroEdgeCocycle (ρ : ℂ) n
    * (Real.log (p n : ℝ) : ℂ) with hA
  set B : ℂ := c * (Real.log (p (n + 1) : ℝ) : ℂ) with hB
  have hterm : ∀ s : ℂ, A * ((p n : ℕ) : ℂ) ^ (-s) = B * ((p (n + 1) : ℕ) : ℂ) ^ (-s) := by
    intro s
    have h := hc s
    simp only [localEdgeChannelTerm, canonicalCarrier_edgeCocycle, primeDirichletWeight] at h
    rw [hA, hB]
    push_cast at h ⊢
    linear_combination h
  have h0 := hterm 0
  have h1 := hterm 1
  rw [neg_zero, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one] at h0
  rw [show (-1 : ℂ) = -(1 : ℂ) by ring, Complex.cpow_neg, Complex.cpow_neg,
    Complex.cpow_one, Complex.cpow_one] at h1
  have hAne : A ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (canonicalCarrier_source_ne_zero ρ)
      (transformedZeroEdgeCocycle_ne_zero (ρ : ℂ) n)) ?_
    have hgt : (1 : ℝ) < (p n : ℝ) := by exact_mod_cast hpn
    have : Real.log (p n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hgt)
    exact_mod_cast this
  rw [← h0] at h1
  have hinv : (((p n : ℕ) : ℂ))⁻¹ = (((p (n + 1) : ℕ) : ℂ))⁻¹ :=
    mul_left_cancel₀ hAne h1
  have heq : ((p n : ℕ) : ℂ) = ((p (n + 1) : ℕ) : ℂ) :=
    inv_injective hinv
  have : (p n : ℕ) = p (n + 1) := by exact_mod_cast heq
  omega

/-- Le TRANSPORT DE POIDS qui réparerait l'indice : une substitution analytique `T` envoyant le
poids du pivot sur le poids du bord gauche, et compatible avec les deux incidences du carrier. -/
def CentralPivotWeightTransport (n : ℕ) : Prop :=
  ∃ T : ℂ → ℂ,
    (∀ s : ℂ, primeDirichletWeight (T s) (n + 1) = primeDirichletWeight s n)
      ∧ ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ),
          localEdgeChannelTerm (canonicalCarrier ρ) (T s) (n + 1)
            = localEdgeChannelTerm (canonicalCarrier ρ) s n

/-- **Le transport de poids est de FORCE CIBLE.** Un tel transport force l'égalité des deux
cocycles d'arête incidents, donc `edgeCurvature = 1`. -/
theorem centralPivotWeightTransport_forces_edgeCurvature_one {n : ℕ}
    (h : CentralPivotWeightTransport n) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    edgeCurvature (ρ : ℂ) n = 1 := by
  obtain ⟨T, hw, ht⟩ := h
  have hkey := ht ρ 0
  simp only [localEdgeChannelTerm, canonicalCarrier_edgeCocycle] at hkey
  rw [hw 0] at hkey
  have hwne : primeDirichletWeight 0 n ≠ 0 := by
    have hgt : (1 : ℝ) < (p n : ℝ) := by exact_mod_cast (p_prime n).one_lt
    have hlog : (Real.log (p n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.log_pos hgt)
    have hp : ((p n : ℕ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (p n : ℝ) := p_pos_real n
      exact_mod_cast ne_of_gt this
    rw [primeDirichletWeight]
    exact mul_ne_zero hlog (by simp [Complex.cpow_ne_zero_iff, hp])
  have hsrc := canonicalCarrier_source_ne_zero ρ
  have hcoc : transformedZeroEdgeCocycle (ρ : ℂ) (n + 1) = transformedZeroEdgeCocycle (ρ : ℂ) n :=
    mul_left_cancel₀ hsrc (mul_right_cancel₀ hwne (by
      simpa [mul_assoc] using hkey))
  rw [edgeCurvature, hcoc, div_self (transformedZeroEdgeCocycle_ne_zero (ρ : ℂ) n)]

/-- **`EDGE_RATIO_EQ_ONE = FORBIDDEN`, appliqué au bloc canonique.** Sur `[5,7,11]`, le transport
de poids qui réparerait l'indice de Dirichlet est exactement de force RH. Il ne peut donc JAMAIS
être utilisé comme étape intermédiaire, et le Tour 10EF ne l'utilise nulle part. -/
theorem centralPivotWeightTransport_two_is_target_strength
    (h : CentralPivotWeightTransport 2) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (ρ : ℂ).re = 1 / 2 :=
  edgeCurvature_eq_one_forces_critical
    (centralPivotWeightTransport_forces_edgeCurvature_one h ρ)

/-- **`FIRST_EXACT_MISSING_TYPE` du Tour 10EF.**

Le facteur central membre-sensitive est PARTAGÉ par les deux incidences (théorème
`twoIncidences_share_central_member_sensitive_factor`). Ce qui reste ouvert est que le RÉSIDU
de l'incidence sortante soit AVEUGLE AU ZÉRO, c'est-à-dire qu'il existe une famille de fonctions
`R n s` ne dépendant PAS de `ρ` telle que toute la provenance vrai-zéro du terme sortant soit
portée par le seul facteur central.

`STATUS = NOT_PROVED / NOT_REFUTED / NOT_FOUND_IN_HEAD`. Ce n'est PAS `CommonFactorWeldAt`, qui
n'est ni utilisé ni supposé nulle part dans ce module. Le résidu ACTUEL est
`localEdgeDefect ρ (n+1) * primeDirichletWeight s (n+1)`
(`outgoingIncidence_eq_central_mul_defect`), qui dépend de `ρ`. -/
def CentralPivotResidualZeroBlind : Prop :=
  ∃ R : ℕ → ℂ → ℂ,
    ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) (s : ℂ),
      localEdgeChannelTerm (canonicalCarrier ρ) s (n + 1)
        = centralPivotCarrierFactor ρ n * R n s

/-- Le type manquant, exprimé sur le résidu ACTUEL : il est équivalent à ce que le défaut local
soit indépendant du vrai zéro. Aucune conclusion n'est tirée. -/
theorem centralPivotResidualZeroBlind_iff_defect_zero_blind :
    CentralPivotResidualZeroBlind
      ↔ ∃ R : ℕ → ℂ → ℂ,
          ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) (s : ℂ),
            localEdgeDefect (ρ : ℂ) (n + 1) * primeDirichletWeight s (n + 1) = R n s := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ρ n s => ?_⟩
    have h := hR ρ n s
    rw [outgoingIncidence_eq_central_mul_defect, mul_assoc] at h
    exact mul_left_cancel₀ (centralPivotCarrierFactor_ne_zero ρ n) h
  · rintro ⟨R, hR⟩
    refine ⟨R, fun ρ n s => ?_⟩
    rw [outgoingIncidence_eq_central_mul_defect, mul_assoc, hR]

/-! ## §8 — BRIQUES DYNAMIQUES 10EE (NON TERMINALES)

Aucun changement de la stratégie 10EE. On ne construit ici que les briques algébriques, et on
CONSERVE explicitement le contre-modèle. -/

/-- Le pas logarithmique de battement entre deux hauteurs (candidat 10EE). -/
def beatLogStep (γ γ' : ℝ) : ℝ := 2 * Real.pi / (γ' - γ)

/-- La phase de battement à l'échelle logarithmique `L`. -/
def beatPhase (γ γ' L : ℝ) : ℂ := Complex.exp (-Complex.I * (((γ' - γ) * L : ℝ) : ℂ))

/-- **Resynchronisation exacte du battement.** Translater l'échelle logarithmique d'un pas de
battement laisse la phase de battement INCHANGÉE. Identité exacte, sans estimation. -/
theorem beatPhase_resynchronisation {γ γ' : ℝ} (h : γ ≠ γ') (L : ℝ) :
    beatPhase γ γ' (L + beatLogStep γ γ') = beatPhase γ γ' L := by
  have hne : γ' - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hstep : (γ' - γ) * (L + beatLogStep γ γ') = (γ' - γ) * L + 2 * Real.pi := by
    rw [beatLogStep]
    field_simp
  rw [beatPhase, beatPhase, hstep]
  push_cast
  rw [mul_add, Complex.exp_add]
  have : Complex.exp (-Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [show -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [this, mul_one]

/-- Le module du facteur central est aveugle au battement : il ne dépend que du défaut radial. -/
theorem centralPivotCarrierFactor_norm
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    ‖centralPivotCarrierFactor ρ n‖
      = ‖(canonicalCarrier ρ).source‖ * (p (n + 1) : ℝ) ^ (-((ρ : ℂ).re - 1 / 2)) := by
  rw [centralPivotCarrierFactor, norm_mul, norm_towerCharacter (p_pos_real (n + 1))]

/-- **CONTRE-MODÈLE 10EE CONSERVÉ.** La propagation dynamique `d_{j+1} = d_j` n'impose JAMAIS
`d_j = 0` : toute suite constante non nulle la satisfait. Cette brique reste donc NON TERMINALE,
et le Tour 10EF ne l'utilise pas comme fermeture. -/
theorem dynamic_propagation_does_not_force_zero :
    ∃ d : ℕ → ℝ, (∀ j : ℕ, d (j + 1) = d j) ∧ d 0 ≠ 0 :=
  ⟨fun _ => 1, fun _ => rfl, one_ne_zero⟩

end RhGap

#check @RhGap.central_prime_unique
#check @RhGap.targetOneProjector_eq_sourceOneProjector_succ
#check @RhGap.canonical_odd_floor_support_word
#check @RhGap.centralPivotIncidenceFactorization
#check @RhGap.centralPivotMemberSensitiveFactorization
#check @RhGap.edgeProduct_eq_boundary_transport
#check @RhGap.edgeCurvature_eq_central_log_curvature
#check @RhGap.edgeCurvature_eq_one_forces_critical
#check @RhGap.gapSkew_grammar_residue_alternating
#check @RhGap.alternating_return_gaps_ne
#check @RhGap.centeredChebyshevMarkCore_alternating_return
#check @RhGap.centeredMark_and_pivot_separate_return_motifs
#check @RhGap.twoIncidences_share_central_member_sensitive_factor
#check @RhGap.incoming_incidence_not_pivot_indexed
#check @RhGap.centralPivotWeightTransport_two_is_target_strength
#check @RhGap.beatPhase_resynchronisation
#check @RhGap.dynamic_propagation_does_not_force_zero

#print axioms RhGap.central_prime_unique
#print axioms RhGap.canonical_odd_floor_support_word
#print axioms RhGap.centralPivotMemberSensitiveFactorization
#print axioms RhGap.edgeCurvature_eq_one_forces_critical
#print axioms RhGap.gapSkew_grammar_residue_alternating
#print axioms RhGap.centeredMark_and_pivot_separate_return_motifs
#print axioms RhGap.twoIncidences_share_central_member_sensitive_factor
#print axioms RhGap.incoming_incidence_not_pivot_indexed
#print axioms RhGap.centralPivotWeightTransport_two_is_target_strength
#print axioms RhGap.beatPhase_resynchronisation
