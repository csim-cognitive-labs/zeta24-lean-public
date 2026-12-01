# PLAN TDD — le miroir OFF comme second état de la MÊME fréquence (T1–T5, théorème (31)) — 2026-09-28

Suite directe de `PLAN_TDD_DEUX_HORLOGES_20260928.md` (compilé : `Terminal/TwoClocks.lean`,
commit `13df52ff`, branche `piste-deux-horloges-20260928`). Auteur de la demande : l'auteur,
2026-09-28 (« teste cette piste très prometteuse »). Exécutant : Sonnet. Même branche.

## 0. Ce qui est déjà compilé et que ce plan compose (aucune nouvelle prémisse)

- `pi_mul_towerPosition z q : π · towerPosition z q = T·log q − φ_z` (`Terminal/ExplicitFormulaLink.lean:72`)
  — c'est la phase `Θ_z(q)` de `zeroTerm` (`zeroTerm_im_eq_sin_towerPosition`, `phase_identity`).
- `TowerPrimeGapSpan z n = T/π · log(p_{n+1}/p_n)` (base, `TowerPrimeGapSpan.lean:136`) ;
  `thm_towerPrimeGapSpan_eq_iff_height_eq`, `thm_towerPrimeGapSpan_gt_iff_height_gt`.
- Miroir (`Direct/MirrorCount.lean`) : `mirrorMember_ordinate` (même hauteur, l. 50),
  `mirrorMember_radial : β(z*) = 1 − β(z)` (l. 54), `mirrorMember_phase` (l. 73),
  `mirror_precedes`, `sourceIndex_lt_mirror` (sous `β < 1/2`, l. 135-146), `off_lowerSide` (l. 188).
- `mirror_sourceIndex_of_consecutive (hab) : n(z*) = n(z) + 1` (`Direct/PairTowers.lean:49`) — SOUS
  consécutivité seulement.
- `thm_heightEventIndex_eq_of_sameHeight` (base) ; `thm_offMirror_sameHeightEvent_samePrime` (base) ;
  `off_mirror_two_grammars` (`Terminal/EventHeightProgression.lean:220`).
- `thm_offCriticalLine_mirror_distinct` (base, `FunctionalMirror.lean:144`).
- `zeroTerm_norm`, `mirror_zeroTerm_norm`, `mirror_amplitude_exponent_dominates`,
  `conjugate_term_eq_conj`, `pair_term_real` (`ExplicitFormulaLink.lean:198-237`).
- `TwoClocks.lean` : `passage_span_eq_log_occurrences`, `clockState`, `off_clock_slip`.

## 1. Fichier cible

`RHV6Fresh/Terminal/MirrorFrequency.lean`, importé dans `RHV6Fresh.lean` juste après
`RHV6Fresh.Terminal.TwoClocks`. Imports : `RHV6Fresh.Terminal.TwoClocks`,
`RHV6Fresh.Terminal.ExplicitFormulaLink`, `RHV6Fresh.Direct.PairTowers` (vérifier qu'aucun cycle
d'import n'apparaît ; sinon importer seulement ce qui est nécessaire). Namespace `RHV6Fresh`,
`open RHV3Lean`. Docstrings en français. Zéro `sorry`/`admit`/axiome/hypothèse non déchargée.
Construction explicite (`unfold` + `rw` nommés + `ring`) ; `linarith` seulement sur inégalités
explicites.

## 2. Les cibles, dans l'ordre

### (30) — la portée EST l'accroissement de phase sur une arête première
```lean
theorem phase_increment_eq_pi_span (z : TrueZero) (n : ℕ) :
    Real.pi * towerPosition z (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition z (fnPrimeAtRank n : ℝ)
      = Real.pi * TowerPrimeGapSpan z n
```
Chaîne : `pi_mul_towerPosition` deux fois, `unfold TowerPrimeGapSpan rPrimeGapLogRatio rTowerHeight`,
`Real.log_div` (positivité via `thm_primeAtRank_pos`, `fnPrimeSuccessor` = `fnPrimeAtRank (n+1)`),
`field_simp`/`ring`. Ceci ferme le triangle « EV premier ↔ D = ΔΘ/π » : la portée de Tour et
l'accroissement de phase du terme explicite sont le MÊME nombre.

### T1 — même progression de phase pour z et son miroir, sur tout intervalle
```lean
theorem mirror_phase_increment_eq (z : TrueZero) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    Real.pi * towerPosition (mirrorMember z) q₂ - Real.pi * towerPosition (mirrorMember z) q₁ =
      Real.pi * towerPosition z q₂ - Real.pi * towerPosition z q₁
```
`pi_mul_towerPosition` ×4, `mirrorMember_ordinate` (même T), `ring`. (Les hypothèses `0 < q` ne
servent que si `towerPosition` les exige ; sinon les omettre.)

### T2 — le déphasage miroir est une constante indépendante de q
```lean
theorem mirror_phase_offset_const (z : TrueZero) (q : ℝ) :
    Real.pi * towerPosition (mirrorMember z) q - Real.pi * towerPosition z q =
      (towerMotionOf z).phase - (towerMotionOf (mirrorMember z)).phase
```
Et sa valeur explicite via `mirrorMember_phase` (arctan(T/β) − arctan(T/(1−β))), si le lemme le
permet directement ; sinon garder la forme ci-dessus. Corollaire (à prouver seulement s'il découle
sans effort d'un lemme existant, sinon omettre) : ce déphasage est non nul hors ligne.

### T3 — même portée sur toute arête première
```lean
theorem mirror_span_eq (z : TrueZero) (n : ℕ) :
    TowerPrimeGapSpan (mirrorMember z) n = TowerPrimeGapSpan z n
```
`thm_towerPrimeGapSpan_eq_iff_height_eq` + `mirrorMember_ordinate`.

### T4 — l'horloge membre avance de z à z* (deux formes, HONNÊTES)
- Inconditionnelle sous `β < 1/2` : `sourceIndex_lt_mirror hβ : n(z) < n(z*)` (déjà compilé, à
  réexposer) ; et avec `off_lowerSide hOff` on obtient un membre de la paire avec `β < 1/2`.
- Forme `+1` : `mirror_sourceIndex_of_consecutive hab` SOUS l'hypothèse de consécutivité `hab`. NE
  PAS écrire `n(z*) = n(z) + 1` sans `hab` : c'est faux en général (d'autres zéros de même hauteur
  peuvent s'intercaler). Le plan de l'auteur l'écrit sans hypothèse : c'est corrigé ici, l'écrire
  ainsi dans la docstring.

### T5 — l'horloge hauteur ne bouge pas
```lean
theorem mirror_heightEventIndex_eq (z : TrueZero) :
    nZeroHeightEventIndex (tZeroHeightEvent (mirrorMember z)) = nZeroHeightEventIndex (tZeroHeightEvent z)
```
`thm_heightEventIndex_eq_of_sameHeight` + `mirrorMember_ordinate`. Vérifier si
`Terminal/MirrorEventCollision.lean:61` le contient déjà ; si oui, le réutiliser au lieu de dupliquer.

### (31) — le théorème de synthèse, sur la paire miroir OFF
```lean
theorem off_mirror_same_frequency {z : TrueZero} (hOff : PIsOffCriticalLine z.1) :
    rZeroHeight (mirrorMember z).1 = rZeroHeight z.1 ∧                                   -- ΔT = 0
    nZeroHeightEventIndex (tZeroHeightEvent (mirrorMember z)) =
      nZeroHeightEventIndex (tZeroHeightEvent z) ∧                                        -- Δh = 0
    (∀ n : ℕ, TowerPrimeGapSpan (mirrorMember z) n = TowerPrimeGapSpan z n) ∧            -- ΔD = 0 ∀n
    (∀ q₁ q₂ : ℝ, Real.pi * towerPosition (mirrorMember z) q₂ - Real.pi * towerPosition (mirrorMember z) q₁
        = Real.pi * towerPosition z q₂ - Real.pi * towerPosition z q₁) ∧                 -- même ΔΘ
    rZeroRadialPosition (mirrorMember z).1 ≠ rZeroRadialPosition z.1 ∧                    -- Δβ ≠ 0
    nZeroSourceIndex (mirrorMember z).1 ≠ nZeroSourceIndex z.1                            -- Δn ≠ 0
```
`Δβ ≠ 0` : `mirrorMember_radial` + `hOff` (β ≠ 1/2 ⟹ 1 − β ≠ β). `Δn ≠ 0` :
`thm_zeroSourceIndex_injective` + `thm_offCriticalLine_mirror_distinct` (déjà utilisé dans
`off_mirror_two_grammars`). Version forte sous consécutivité :
`off_mirror_same_frequency_of_consecutive (hOff) (hab)` ajoutant `n(z*) = n(z) + 1` et
`occurrence z* = expectedMinimumPrime z` (`expectedMinimum_eq_mirror_occurrence_of_consecutive`).

### Contraste sur la ligne (pour montrer que (31) est bien une signature OFF)
`onLine_mirror_trivial` : sous `β = 1/2`, `mirrorMember z = z` (`mirrorMember_eq_self_of_onLine`),
donc toutes les différences sont nulles ET `Δn = 0` : le « second état de la même fréquence » n'existe
pas sur la ligne.

### Ce qu'il NE faut PAS coder (auteur, explicitement)
- `F_{ρ*} = −F_ρ` ou « quartet OFF ⟹ contribution analytique nulle » : FAUX (Q(1) > 0). Ne pas
  formaliser. Une seule ligne de docstring peut le rappeler en citant `pair_term_real` et
  `mirror_amplitude_exponent_dominates`.
- Toute implication `Δn = 1 ⟹ Δfréquence ≠ 0` : c'est exactement le maillon manquant (⟺ RH via
  `clock_agree_iff_riemannHypothesis`). Ne pas le poser en hypothèse.

## 3. Discipline
Même branche `piste-deux-horloges-20260928` (`git checkout` dessus, `git pull --ff-only` si
nécessaire). `lake env lean` sur le fichier puis `lake build` complet PASS. `#print axioms` sur
`off_mirror_same_frequency` et `phase_increment_eq_pi_span` : standard seulement. grep sorry/admit
vide. Un commit en français, push de la
branche. `main` intacte. Rapport en français : théorèmes compilés avec énoncés exacts, cibles
omises/modifiées et pourquoi (surtout T4), bloc de build littéral, hash, puis
`RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
