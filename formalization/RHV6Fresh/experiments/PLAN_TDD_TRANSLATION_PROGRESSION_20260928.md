# PLAN TDD — translation de phase contre progression de Tour : matérialisation (D), borne fine, décomposition du pivot — 2026-09-28

Suite de `PLAN_TDD_MIROIR_FREQUENCE_20260928.md` (compilé : `Terminal/MirrorFrequency.lean`, commit
`ebb7dca2`, branche `piste-deux-horloges-20260928`). Auteur de la demande : l'auteur, 2026-09-28
(« explore encore plus cette piste ... change la nature de la prémisse pour focaliser sur un seul point
restant beaucoup plus petit »). Exécutant : Sonnet. Même branche. Expérience E111 déjà commise
(`3a3cbdcf`) : NE PAS toucher `experiments/`.

## 0. Résultat d'audit qui gouverne ce plan (à recopier dans la docstring de tête)

E111 (`experiments/e111_translation_vs_progression_published_output.md`) : sur les 300 zéros ON réels
d'Odlyzko, l'événement membre `Occ(z) → p_min(z)` tombe dans le MÊME anneau de la Tour propre du zéro
(`Prog = 0`) dans **88/300** cas. La prémisse (B) de l'auteur — « un événement grammatical est une
progression de Tour (≥ 1 anneau), jamais une translation » — exclurait donc des zéros SUR la ligne :
elle est RÉFUTÉE comme prémisse. Ce fichier ne la pose pas ; il compile les objets qui permettent de
le dire (translation, progression, décomposition du pivot) et la signature (D) de l'auteur.

## 1. Fichier cible

`RHV6Fresh/Terminal/TranslationVsProgression.lean`, importé dans `RHV6Fresh.lean` juste après
`RHV6Fresh.Terminal.MirrorFrequency`. Imports : `RHV6Fresh.Terminal.MirrorFrequency`,
`RHV6Fresh.Terminal.ReadingArithmetic` (pour `mirror_phase_lt`, `towerPosition_mirror_sub`,
`pivotCoordinate_mirror_mem`, `towerPosition_sub`) ; `Direct/PairTowers` et `Direct/MirrorCount`
viennent déjà par `MirrorFrequency`. Vérifier l'absence de cycle. Namespace `RHV6Fresh`,
`open RHV3Lean`. Docstrings en français. Zéro `sorry`/`admit`/axiome/hypothèse non déchargée.
Construction explicite (`unfold` + `rw` nommés + `ring`/`field_simp`) ; `linarith`/`nlinarith`
seulement sur inégalités explicites.

Lemmes Mathlib disponibles (vérifiés dans `rhv2_fresh/.lake/packages/mathlib`) :
`Real.arctan_add (h : x * y < 1) : arctan x + arctan y = arctan ((x + y) / (1 - x * y))`,
`Real.arctan_neg`, `Real.lt_tan (h1 : 0 < x) (h2 : x < π / 2) : x < tan x`, `Real.tan_arctan`,
`Real.arctan_pos : 0 < arctan x ↔ 0 < x`, `Real.arctan_lt_pi_div_two`, `Real.arctan_strictMono`.
Faits compilés : `towerMotion_phase` (φ = arctan(T/β), utilisé dans `MirrorCount.lean:76`),
`mirrorMember_phase`, `mirrorMember_radial`, `mirrorMember_ordinate`,
`thm_zeroRadialPosition_positive` (0 < β), `towerMotion_phase_pos`, `towerMotion_phase_lt_pi_div_two`.

## 2. Cibles, dans l'ordre

### §1 — la translation miroir, valeur exacte et borne fine

```lean
/-- φ_z − φ_{z*} = arctan( T(1−2β) / (β(1−β) + T²) ). -/
theorem mirror_phase_gap_eq_arctan (z : TrueZero) :
    (towerMotionOf z).phase - (towerMotionOf (mirrorMember z)).phase =
      Real.arctan (rZeroHeight z.1 * (1 - 2 * rZeroRadialPosition z.1) /
        (rZeroRadialPosition z.1 * (1 - rZeroRadialPosition z.1) + rZeroHeight z.1 ^ 2))
```
Chaîne : `towerMotion_phase`, `mirrorMember_phase` ; écrire `a − b = a + (−b)`, `Real.arctan_neg`,
`Real.arctan_add` avec `x = T/β`, `y = −(T/(1−β))` (`x*y < 1` car `x*y < 0` : `0 < β`,
`0 < 1 − β` — ce dernier depuis `thm_zeroRadialPosition_positive (mirrorMember z).1` et
`mirrorMember_radial`), puis `congr 1` et `field_simp`/`ring` sur l'argument.

```lean
theorem mirror_phase_gap_lt {z : TrueZero} (hβ : rZeroRadialPosition z.1 < 1 / 2) :
    0 < (towerMotionOf z).phase - (towerMotionOf (mirrorMember z)).phase ∧
    (towerMotionOf z).phase - (towerMotionOf (mirrorMember z)).phase <
      (1 - 2 * rZeroRadialPosition z.1) / rZeroHeight z.1
```
Positivité : `mirror_phase_lt hβ`. Majoration : poser `X` l'argument de l'arctan (`0 < X`), `y :=
arctan X` ; `y < tan y = X` (`Real.lt_tan`, `Real.arctan_pos`, `Real.arctan_lt_pi_div_two`,
`Real.tan_arctan`) ; puis `X < (1−2β)/T` car `β(1−β) > 0` (`div_lt_div_iff` puis `nlinarith` sur
`T > 0`, `0 < β(1−β)`, `0 < 1−2β`).

```lean
theorem mirror_translation_lt {z : TrueZero} (hβ : rZeroRadialPosition z.1 < 1 / 2) (q : ℝ) :
    0 < towerPosition (mirrorMember z) q - towerPosition z q ∧
    towerPosition (mirrorMember z) q - towerPosition z q <
      (1 - 2 * rZeroRadialPosition z.1) / (Real.pi * rZeroHeight z.1)
```
via `towerPosition_mirror_sub` et `mirror_phase_gap_lt`. Corollaire
`mirror_translation_lt_inv_pi_height : ... < 1 / (Real.pi * rZeroHeight z.1)` (car `1 − 2β < 1`).
Docstring : ceci remplace, en beaucoup plus fin, les bornes historiques
`thm_offMirrorSameStage_abs_shift_lt_halfStep`/`thm_offMirrorShift_ne_fullStep` (RHV4/RHV5, hors
hiérarchie) et `towerPosition_shift_abs_lt_half` (compilé ici) : la translation n'est pas seulement
sous un demi-anneau, elle est sous `1/(πT)` anneau. E085 §A et E111 §A la mesurent.

### §2 — la progression, entier compilé

```lean
/-- Nombre de frontières d'anneau franchies, sur la grille propre de `w`, par l'arête première
`Occ(w) → p_min(w)`. -/
noncomputable def progression (w : TrueZero) : ℤ :=
  pivotCoordinate w (expectedMinimumPrime w : ℝ) - pivotCoordinate w (occurrence w : ℝ)

theorem pivotCoordinate_mono (w : TrueZero) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₁₂ : q₁ ≤ q₂) :
    pivotCoordinate w q₁ ≤ pivotCoordinate w q₂
-- unfold pivotCoordinate towerPosition ; Real.log_le_log ; Int.ceil_mono ; omega
theorem progression_nonneg (w : TrueZero) : 0 ≤ progression w
-- occurrence_lt_expectedMinimumPrime, occurrence_pos, cast
theorem secondTower_reads_iff_progression_pos (z : TrueZero) :
    (secondTowerOf z).properState.reaches (occurrence (mirrorMember z)) ↔
      0 < progression (mirrorMember z)
-- secondTower_reads_occurrence_iff_coordinate_lt + unfold progression + omega
```
Docstring : C_lecture EST `progression (z*) ≥ 1` ; sa négation V EST `progression (z*) = 0`. E111 §B :
`progression = 0` sur 88/300 zéros ON réels — ce n'est pas une signature OFF.

### §3 — décomposition du pivot sur la paire OFF consécutive

```lean
theorem mirror_pivot_decomposition_of_consecutive {z : TrueZero}
    (hβ : rZeroRadialPosition z.1 < 1 / 2)
    (hab : PZeroMembersConsecutive z.1 (mirrorMember z).1) :
    ∃ δk : ℤ, (δk = 0 ∨ δk = 1) ∧
      pivotCoordinate (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) =
        pivotCoordinate z (expectedMinimumPrime z : ℝ) + progression (mirrorMember z) + δk
```
`δk := pivotCoordinate z* (p_min z) − pivotCoordinate z (p_min z)` ; `pivotCoordinate_mirror_mem hβ`
donne `δk ∈ {0,1}` ; `expectedMinimum_eq_mirror_occurrence_of_consecutive hab` réécrit
`occurrence z* = p_min z` dans `progression` ; `omega`/`ring`. Corollaire
`mirror_pivot_mono_of_consecutive : pivotCoordinate z (p_min z) ≤ pivotCoordinate z* (p_min z*)`.
Docstring : E111 §C — `δk = 0` sur 300/300 (β = 0,4) et 299/300 (β = 0,8) ; `k(z*) − k(z) = Prog + δk`
vérifié 300/300. Le pas de coordonnée entre les deux membres de la paire est donc porté ENTIÈREMENT
par la progression première `p_{n+1} → p_{n+2}` sur la grille commune, jamais par β.

### §4 — la signature (D) de l'auteur, sous consécutivité, côté bas

```lean
theorem off_consecutive_translation_signature {z : TrueZero}
    (hβ : rZeroRadialPosition z.1 < 1 / 2)
    (hab : PZeroMembersConsecutive z.1 (mirrorMember z).1) :
    nZeroSourceIndex (mirrorMember z).1 = nZeroSourceIndex z.1 + 1 ∧                  -- EV_L = EV_E + 1
    rZeroHeight (mirrorMember z).1 = rZeroHeight z.1 ∧                                -- T_L = T_E
    nZeroHeightEventIndex (tZeroHeightEvent (mirrorMember z)) =
      nZeroHeightEventIndex (tZeroHeightEvent z) ∧                                     -- h_L = h_E
    (∀ n : ℕ, TowerPrimeGapSpan (mirrorMember z) n = TowerPrimeGapSpan z n) ∧         -- M_L = M_E
    (∀ q₁ q₂ : ℝ, Real.pi * towerPosition (mirrorMember z) q₂ -
        Real.pi * towerPosition (mirrorMember z) q₁ =
      Real.pi * towerPosition z q₂ - Real.pi * towerPosition z q₁) ∧                  -- ΔΘ_L = ΔΘ_E
    (∀ q : ℝ, 0 < towerPosition (mirrorMember z) q - towerPosition z q ∧
      towerPosition (mirrorMember z) q - towerPosition z q <
        (1 - 2 * rZeroRadialPosition z.1) / (Real.pi * rZeroHeight z.1)) ∧             -- 0 < offset < 1/(πT)
    pivotCoordinate z (expectedMinimumPrime z : ℝ) ≤
      pivotCoordinate (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ)      -- k_E ≤ k_L
```
Tout est déjà compilé : `mirror_sourceIndex_of_consecutive`, `mirrorMember_ordinate`,
`mirror_heightEventIndex_eq`, `mirror_span_eq`, `mirror_phase_increment_eq`, `mirror_translation_lt`,
`mirror_pivot_mono_of_consecutive`. Docstring : la forme `hOff` s'obtient par `off_lowerSide` (l'un
des deux membres est côté bas) ; on garde `hβ` pour rester exact.

### §5 — ce que le fichier dit et ne dit pas (docstring finale, obligatoire)

1. (B) « événement ⟹ progression ≥ 1 anneau » est RÉFUTÉE par E111 §B (88/300 ON à `Prog = 0`) :
   le même-anneau est un comportement normal des zéros ON, pas une signature OFF.
2. Une prémisse qui interdirait la « translation sous un anneau » interdit `T_E = T_L` (car
   `T_E = T_L ⟹ translation < 1/(πT)` est ici un théorème) : elle EST `PHeightProgression`
   (`Terminal/ReverseEngineeredClosure.lean`), équivalente à RH — pas plus petite.
3. Tout observable de la géométrie des anneaux à `T` fixé coïncide sur la paire miroir (ce fichier +
   `MirrorFrequency.lean` + `pivotCoordinate_sameHeight_shift_le_one`) : les seuls objets β-visibles
   restants sont `β`, l'étiquette `n`, et l'amplitude `‖zeroTerm‖ = q^β/‖ρ‖` (`zeroTerm_norm`).
Aucun `Prop` de prémisse n'est défini ici ; `RH_FOUND=FALSE`.

## 3. Discipline

Branche `piste-deux-horloges-20260928` (`git checkout`, `git pull --ff-only origin piste-deux-horloges-20260928`
si nécessaire). Ajouter l'import dans `RHV6Fresh.lean`. `lake env lean` sur le fichier puis
`lake build` complet PASS. `#print axioms` sur `off_consecutive_translation_signature`,
`mirror_phase_gap_lt`, `mirror_pivot_decomposition_of_consecutive` : standard seulement. grep
sorry/admit vide. Un commit en français,
push de la branche. `main` intacte. Rapport en français : énoncés exacts compilés, cibles
omises/modifiées et pourquoi, bloc de build littéral (nombre de jobs), hash, puis
`RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
