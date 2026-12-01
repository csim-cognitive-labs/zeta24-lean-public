# PLAN TDD — progression continue : EV+1 → p_n→p_{n+1} → déplacement logarithmique > 0 → mouvement de phase piloté par T — 2026-09-28

Suite de `PLAN_TDD_TRANSLATION_PROGRESSION_20260928.md` (compilé : `Terminal/TranslationVsProgression.lean`,
`237c075c`). Audit de l'auteur (2026-09-28) : (i) ce que 237c075c réfute est « EV+1 ⟹ franchissement
d'au moins un anneau », PAS « EV+1 possède une progression arithmético-analytique strictement positive » ;
(ii) abandonner k, les frontières d'anneau et `progression = différence de coordonnées` ; suivre la
progression CONTINUE `ΔΘ_n = T·log(p_{n+1}/p_n)` ; (iii) le point à attaquer : « quelle quantité de
mouvement analytique un nouvel événement zéro exige-t-il ? si elle a une borne positive structurelle,
la contraction de l'écart logarithmique force T à croître ». Exécutant : Sonnet. Même branche.

## 0. Résultat numérique préalable (E112, `e112_phase_quantum_per_event_published.py`, commité)

ΔΘ_j = T_j·log(p_j/p_{j−1}) sur les 300 zéros ON (convention E085/E111) : > 0 dans 300/300 ; min par bloc
de 50 : 1,238 / 0,889 / 0,735 / 0,662 / 0,604 / 0,551 rad — DÉCROISSANT, porté chaque fois par une arête
jumelle (g = 2). Supplément 5000 : min par bloc de 500 de 0,454 à 0,224 rad, moyenne de 2,58 à 1,26. Tout
quantum c calibré sur Z1..Z50 est violé par 59/250 événements ON ultérieurs. Heuristique citée, non prouvée :
ΔΘ_n ~ 2π·g_n/log²n → 0. Paire miroir à même T : les deux membres satisfont le quantum le plus exigeant
compatible avec la ligne dans 299/300. **Verdict E112 : il n'existe pas de quantum de phase structurel ;
la chaîne « raréfaction logarithmique + quantum ⟹ T croît » n'a pas son second maillon.** Ce plan compile
ce qui est VRAI dans la chaîne continue (positivité, β-aveuglement, borne de Bertrand, forme exacte de
« T forcé » sous un quantum hypothétique, satisfiabilité par la paire à même hauteur) — sans jamais poser
le quantum comme prémisse.

## 1. Fichier cible

`RHV6Fresh/Terminal/ContinuousProgression.lean`, importé dans `RHV6Fresh.lean` juste après
`RHV6Fresh.Terminal.TranslationVsProgression`. Imports : `RHV6Fresh.Terminal.TranslationVsProgression`
(qui tire MirrorFrequency, ReadingArithmetic, PairTowers, ExplicitFormulaLink), `Mathlib.NumberTheory.Bertrand`
(vérifier disponibilité via `lake env lean` ; l'import Mathlib complet est probablement déjà transitif).
Namespace `RHV6Fresh`, `open RHV3Lean`. Docstrings en français. Zéro `sorry`/`admit`/axiome/hypothèse non
déchargée. Aucun `Prop` nommé « quantum » posé en hypothèse globale : le quantum n'apparaît que comme
hypothèse LOCALE `(h : c ≤ …)` d'un théorème conditionnel explicite.

Faits disponibles : `phase_increment_eq_pi_span` (MirrorFrequency.lean:31), `mirror_phase_increment_eq`
(:48), `pi_mul_towerPosition` (ExplicitFormulaLink.lean:72), `TowerPrimeGapSpan z n = rTowerHeight z / π *
rPrimeGapLogRatio n` (base TowerPrimeGapSpan.lean:136, `rTowerHeight z = rZeroHeight z.1` par `def`, l. 62
HarmonicTower.lean), `thm_primeGapLogRatio_pos`, `thm_primeAtRank_pos`, `thm_primeAtRank_lt_successor`,
`fnPrimeAtRank n = Nat.nth Nat.Prime n`, `fnPrimeSuccessor n = fnPrimeAtRank (n+1)`,
`thm_upperZeroHeight_positive z : 0 < rZeroHeight z.1`, `expectedMinimumPrime z = fnPrimeSuccessor
(nZeroSourceIndex z.1)` (Grammar/ExpectedMinimum.lean:14), `occurrence_eq_primeAtRank` (Voyage/Progression.lean:43),
`mirror_sourceIndex_of_consecutive hab : n(z*) = n(z)+1` (PairTowers.lean:49), `mirrorMember_ordinate`,
`expectedMinimum_eq_mirror_occurrence_of_consecutive hab : p_min z = Occ z*` (MirrorCount.lean:155).
Mathlib : `Nat.exists_prime_lt_and_le_two_mul (n) (hn0 : n ≠ 0) : ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2*n`,
`Nat.le_nth_of_lt_nth_succ {k a} (h : a < Nat.nth p (k+1)) (ha : p a) : a ≤ Nat.nth p k`,
`Real.log_le_log_iff`, `Real.log_lt_log`, `div_le_iff₀`, `le_div_iff₀`.

## 2. Cibles, dans l'ordre

### C1 — la progression continue d'un événement est strictement positive, pour tout membre, tout rang
```lean
theorem phase_increment_pos (z : TrueZero) (n : ℕ) :
    0 < Real.pi * towerPosition z (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition z (fnPrimeAtRank n : ℝ)
```
`rw [phase_increment_eq_pi_span]`, `unfold TowerPrimeGapSpan rTowerHeight`, `mul_pos Real.pi_pos (mul_pos
(div_pos (thm_upperZeroHeight_positive z) Real.pi_pos) (thm_primeGapLogRatio_pos n))`.

### C2 — la progression continue est aveugle à β : même hauteur ⟹ même ΔΘ_n (plus général que le miroir)
```lean
theorem phase_increment_eq_of_sameHeight (z w : TrueZero) (h : rZeroHeight z.1 = rZeroHeight w.1) (n : ℕ) :
    Real.pi * towerPosition z (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition z (fnPrimeAtRank n : ℝ) =
      Real.pi * towerPosition w (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition w (fnPrimeAtRank n : ℝ)
```
`rw [pi_mul_towerPosition ×4, h]; ring`.

### C3 — Bertrand : `p_{n+1} ≤ 2·p_n`, donc ΔΘ_n ≤ T·log 2
```lean
theorem primeSuccessor_le_two_mul (n : ℕ) : fnPrimeSuccessor n ≤ 2 * fnPrimeAtRank n
theorem phase_increment_le_height_mul_log_two (z : TrueZero) (n : ℕ) :
    Real.pi * towerPosition z (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition z (fnPrimeAtRank n : ℝ)
      ≤ rZeroHeight z.1 * Real.log 2
```
Preuve C3a : `obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (fnPrimeAtRank n)
(thm_primeAtRank_pos n).ne'` ; `by_contra h` (i.e. `q < fnPrimeSuccessor n = Nat.nth Nat.Prime (n+1)`) ;
`Nat.le_nth_of_lt_nth_succ` donne `q ≤ Nat.nth Nat.Prime n = fnPrimeAtRank n`, contradiction avec `hlt`.
C3b : `rw [pi_mul_towerPosition, pi_mul_towerPosition]`, réécrire en `T * (log p_{n+1} − log p_n) = T * log
(p_{n+1}/p_n)` (`Real.log_div`), puis `log(p_{n+1}/p_n) ≤ log 2` par `Real.log_le_log` et `div_le_iff₀`
avec C3a casté en ℝ ; multiplier par `T > 0`.

### C4 — forme EXACTE de « un quantum force T » (conditionnel local, jamais une prémisse globale)
```lean
theorem height_lower_bound_of_phase_quantum (z : TrueZero) (n : ℕ) {c : ℝ}
    (h : c ≤ Real.pi * towerPosition z (fnPrimeSuccessor n : ℝ) - Real.pi * towerPosition z (fnPrimeAtRank n : ℝ)) :
    c / rPrimeGapLogRatio n ≤ rZeroHeight z.1
```
`rw [phase_increment_eq_pi_span] at h`, `unfold TowerPrimeGapSpan rTowerHeight at h`, simplifier
`π * (T/π * r) = T * r` (`field_simp` ou `mul_div_cancel₀`), puis `div_le_iff₀ (thm_primeGapLogRatio_pos n)`.
Docstring : c'est TOUT ce qu'un quantum donnerait — une borne inférieure sur T par rang, `T ≥ c/log(p_{n+1}/p_n)`,
qui tend vers +∞ EN MOYENNE, jamais `T_E < T_L` sur un passage. Et E112 montre qu'aucun `c > 0` uniforme n'est
compatible avec les zéros ON.

### C5 — le quantum, même admis, est satisfiable par les DEUX arêtes consécutives à la MÊME hauteur
```lean
theorem quantum_pair_satisfiable_at_same_height (c : ℝ) (n : ℕ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      c ≤ T * rPrimeGapLogRatio n ∧ c ≤ T * rPrimeGapLogRatio (n + 1)
```
`T₀ := max (c / rPrimeGapLogRatio n) (c / rPrimeGapLogRatio (n+1))`, `le_div_iff₀` avec la positivité.
Pure inégalité réelle : un quantum ne distingue pas « un T pour deux événements » de « deux T ».

### C6 — la progression continue du passage OFF consécutif est strictement positive et vaut la portée
Sous `hβ : β(z) < 1/2` et `hab : PZeroMembersConsecutive z.1 (mirrorMember z).1` :
```lean
theorem off_consecutive_continuous_progression_pos {z : TrueZero}
    (hab : PZeroMembersConsecutive z.1 (mirrorMember z).1) :
    0 < Real.pi * towerPosition (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) -
        Real.pi * towerPosition (mirrorMember z) (occurrence (mirrorMember z) : ℝ)
theorem off_consecutive_continuous_progression_eq_span {z : TrueZero}
    (hab : PZeroMembersConsecutive z.1 (mirrorMember z).1) :
    Real.pi * towerPosition (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) -
        Real.pi * towerPosition (mirrorMember z) (occurrence (mirrorMember z) : ℝ) =
      Real.pi * TowerPrimeGapSpan z (nZeroSourceIndex z.1 + 1)
```
Chaîne : `occurrence (mirrorMember z) = fnPrimeAtRank (n(z*))` (`occurrence_eq_primeAtRank`),
`expectedMinimumPrime (mirrorMember z) = fnPrimeSuccessor (n(z*))` (`unfold`), donc la différence est
`ΔΘ_{n(z*)}(z*)` = `π · TowerPrimeGapSpan z* (n(z*))` (C1 / `phase_increment_eq_pi_span`) ; puis
`mirror_sourceIndex_of_consecutive hab` et `mirror_span_eq` (MirrorFrequency.lean:70) pour passer à `z` et
`n(z)+1`. Si `hβ` n'est pas nécessaire, ne pas l'ajouter. Docstring : c'est la formalisation EXACTE du
« NON RÉFUTÉ » de l'audit : chaque EV+1 possède une progression arithmético-analytique strictement positive,
et elle vaut `T·log(p_{n+2}/p_{n+1})` — jamais un compteur d'anneaux.

### C7 — signature continue du passage OFF consécutif (synthèse, sans anneau)
```lean
theorem off_consecutive_continuous_signature {z : TrueZero} (hOff : PIsOffCriticalLine z.1)
    (hab : PZeroMembersConsecutive z.1 (mirrorMember z).1) :
    nZeroSourceIndex (mirrorMember z).1 = nZeroSourceIndex z.1 + 1 ∧
    rZeroHeight (mirrorMember z).1 = rZeroHeight z.1 ∧
    0 < Real.pi * towerPosition (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) -
        Real.pi * towerPosition (mirrorMember z) (occurrence (mirrorMember z) : ℝ) ∧
    Real.pi * towerPosition (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) -
        Real.pi * towerPosition (mirrorMember z) (occurrence (mirrorMember z) : ℝ) =
      rZeroHeight z.1 * rPrimeGapLogRatio (nZeroSourceIndex z.1 + 1) ∧
    Real.pi * towerPosition (mirrorMember z) (expectedMinimumPrime (mirrorMember z) : ℝ) -
        Real.pi * towerPosition (mirrorMember z) (occurrence (mirrorMember z) : ℝ)
      ≤ rZeroHeight z.1 * Real.log 2
```
(`hOff` sert seulement si un lemme l'exige ; sinon l'omettre et le dire.) Le quatrième conjoint : depuis C6
et `TowerPrimeGapSpan z n = T/π · r_n`, `field_simp`. Docstring : la progression continue du second
événement à la même hauteur est `T·log(p_{n+2}/p_{n+1})`, une fonction de `(T, n)` seuls — le même nombre
que si le second événement était un zéro ON de hauteur `T` de rang `n+1` (C2). C'est pourquoi la
progression continue, seule, ne distingue pas OFF de ON ; ce qui distinguerait est `T_E < T_L`
(`PHeightProgression` ⟺ RH, `ReverseEngineeredClosure.lean`), non compilable sans prémisse.

### Ce qu'il NE faut PAS coder
- Aucune hypothèse globale « ∀ événement, ΔΘ ≥ c » (E112 la réfute sur la ligne ; la poser serait une
  fausse prémisse). C4 la prend seulement comme hypothèse locale d'UN théorème conditionnel.
- Aucun `k`, `pivotCoordinate`, `progression` (entier) : la piste anneau est close (E111).
- Aucune asymptotique (`ΔΘ_n → 0`, PNT, Riemann–von Mangoldt) : hors Mathlib, hors base ; citée en docstring
  comme heuristique E112, jamais énoncée en Lean.

## 3. Discipline
Branche `piste-deux-horloges-20260928` (`git pull --rebase` avant tout push : le plan et E112 y sont déjà).
`lake env lean RHV6Fresh/Terminal/ContinuousProgression.lean` puis `lake build` complet PASS. `#print axioms`
sur `phase_increment_pos`, `primeSuccessor_le_two_mul`, `height_lower_bound_of_phase_quantum`,
`off_consecutive_continuous_signature` : standard seulement. grep sorry/admit vide dans le code. Un commit en
français, push de la branche. `main` intacte.
Rapport : théorèmes compilés avec énoncés exacts, cibles omises/modifiées et pourquoi, bloc de build littéral
(jobs, hash), puis `RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
