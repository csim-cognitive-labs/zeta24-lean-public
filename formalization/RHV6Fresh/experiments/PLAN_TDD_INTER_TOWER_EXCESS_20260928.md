# PLAN TDD — excès de phase inter-Tours `J_n` et réduction de la prémisse — 2026-09-28

Suite de `PLAN_TDD_INTER_TOWER_REPULSION_20260928.md` (E114) et de E115 (commit `a434faad`).
Demande de l'auteur (2026-09-28) : auditer la proposition « PITE » (remplacer `PHeightProgression`
par « excès de phase inter-Tours `J(p) > 0` »), puis réduire la prémisse au minimum, par ajout de
théorèmes, jamais par renommage.

## 0. Audit de la proposition `J_n` / PITE contre le code compilé

Définition proposée, sur un passage `p = (z_n → z_{n+1})` de rang source `n` :

    J(p) := ΔΘ(z_n, n) + ΔΘ(z_{n+1}, n+1) − T_n · log(p_{n+2}/p_n)

avec `ΔΘ(z, k) = π·towerPosition z p_{k+1} − π·towerPosition z p_k = π·TowerPrimeGapSpan z k`
(`phase_increment_eq_pi_span`, compilé).

| Affirmation de la proposition | Statut contre le code | Référence compilée |
|---|---|---|
| `J_n = (T_{n+1} − T_n)·log(p_{n+2}/p_{n+1})` (identité (1)) | VRAI, et déjà dans la BASE : `J = π·(Span(z_{n+1},n+1) − Span(z_n,n+1))` | `thm_towerPrimeGapSpan_diff` (`RHV3Lean/Objects/TowerPrimeGapSpan.lean:152`) |
| `J_n > 0 ⟺ T_{n+1} > T_n` (2) | VRAI, trivial (log ratio > 0) | `thm_primeGapLogRatio_pos` |
| « OFF même hauteur ⟹ J = 0 » | VRAI, c'est `nullPassage` | `off_event_increment_without_height`, `thm_zeroPassage_null_iff_sameHeight` |
| « β ne peut pas fabriquer J » | VRAI mais VIDE : `J` ne contient PAS β du tout (aveugle à β, comme `ΔΘ`) | `phase_increment_eq_of_sameHeight` (C2) |
| Les hypothèses de PITE (`EV+1`, raccord `Occ(z_{n+1}) = p_min(z_n)`, `Occ<`, `M^Z=M`) sélectionnent les passages authentiques | FAUX : elles sont vraies sur TOUT passage, sans condition, y compris le passage nul OFF | `passage_event_increment` (tout passage) ; `off_event_increment_without_height` (le passage OFF les satisfait toutes avec `ΔT = 0`) |
| `interTowerExcess_pos_of_primeGrammar : hyps M → 0 < J` serait un théorème différent de RH | FAUX : ses hypothèses étant inconditionnelles, l'énoncé est `∀ p, 0 < J(p)`, c'est-à-dire `∀ p, T_e < T_l` = `PHeightProgression` ⟺ RH | `heightProgression_iff_riemannHypothesis` |
| PITE « n'est pas un des candidats déjà réfutés » | VRAI au sens du nom, FAUX au sens logique : c'est `PHeightProgression` écrite avec `J` | ce plan, cible I5–I6 |
| Il faut « une seconde expression de `J_n` sans `ΔT` » | C'est exactement le verrou déjà identifié (R5) : la seule quantité β-visible du code est l'amplitude `q^β/‖ρ‖` (`zeroTerm_norm`) ; toute expression de `J` par la grammaire première seule est β-aveugle par théorème (`offline_member_leaves_complete_grammar_unchanged`, base séparée, cité CLAUDE.md §4) et ne peut donc pas produire `J > 0` sur le passage OFF où `J = 0` | `ExplicitFormulaLink.lean`, `ContinuousProgression.lean` C2 |

**Verdict d'audit** : PITE est un RENOMMAGE de la prémisse actuelle, pas une réduction. Le fait
nouveau réel de la proposition — l'excès inter-Tours comme quantité de la BASE (`thm_towerPrimeGapSpan_diff`)
et sa nullité exacte sur le passage OFF — mérite d'être compilé comme brique, PAS comme prémisse.

## 1. Ce qu'une « réduction de prémisse » peut et ne peut pas être (fait logique, pas opinion)

Soit `P` une prémisse telle que `P → RH` soit compilée. Deux cas seulement :
- `RH → P` aussi : alors `P ⟺ RH`. Toute réduction est SYNTAXIQUE (domaine de quantification plus
  petit, prédicat plus atomique), jamais logique.
- `RH ↛ P` : alors `P` est STRICTEMENT PLUS FORTE que RH, donc plus difficile, pas « plus réduite ».

Conséquence : la seule réduction LOGIQUE possible consiste à DÉCHARGER une partie de `P` par théorème
(comme `passage_height_lt_of_onLine` a déchargé les passages ON–ON, laissant
`offPassages_heightProgression_iff_riemannHypothesis`). Le résidu, quel que soit son nom (`ΔT>0`,
`J>0`, `n = h`, `V`, lecture, `FiberedMZEqM`…), reste ⟺ RH tant qu'aucun théorème β-visible ne le
décharge. Ce plan compile la forme la plus ATOMIQUE possible du résidu, et prouve que PITE n'en
change pas le contenu.

## 2. Cibles Lean — `RHV6Fresh/Terminal/InterTowerExcess.lean`

Import : `RHV6Fresh.Terminal.ContinuousProgression`, `RHV6Fresh.Terminal.EventHeightProgression`.
Aucun `sorry`/`admit`/axiome ; aucune `def ... : Prop` posée en hypothèse d'un théorème de fermeture
sauf les `↔ RH` explicitement étiquetés.

- **I1 — définition** `interTowerExcess (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
  (hL : 0 < rZeroHeight p.zLaterMember) : ℝ`, avec `n := nZeroSourceIndex p.zEarlierMember`,
  `zE := ⟨p.zEarlierMember, hE⟩`, `zL := ⟨p.zLaterMember, hL⟩` :
  `ΔΘ(zE, n) + ΔΘ(zL, n+1) − rZeroHeight p.zEarlierMember * Real.log (p_{n+2} / p_n)`,
  où `ΔΘ(z,k) := Real.pi * towerPosition z (fnPrimeSuccessor k) − Real.pi * towerPosition z (fnPrimeAtRank k)`
  et `p_{n+2} = fnPrimeSuccessor (n+1)`, `p_n = fnPrimeAtRank n`. (Le rang de `zL` est `n+1` par
  `passage_event_increment` — à énoncer comme lemme `later_sourceIndex_eq`.)
- **I2 — identité** `interTowerExcess_eq (p hE hL) :
  interTowerExcess p hE hL = (rZeroHeight p.zLaterMember − rZeroHeight p.zEarlierMember) *
  rPrimeGapLogRatio (nZeroSourceIndex p.zEarlierMember + 1)`.
  Preuve attendue : `phase_increment_eq_pi_span` ×2, `pi_mul_towerPosition`, `Real.log_div`, `ring`
  (ou `thm_towerPrimeGapSpan_diff`). NE DOIT dépendre d'aucun énoncé sur RH.
- **I3 — signe** `interTowerExcess_pos_iff : 0 < interTowerExcess p hE hL ↔ rZeroHeight e < rZeroHeight l` ;
  `interTowerExcess_eq_zero_iff : interTowerExcess p hE hL = 0 ↔ rZeroHeight e = rZeroHeight l` ;
  `interTowerExcess_nonneg : 0 ≤ interTowerExcess p hE hL` (lex : `thm_zeroMemberPrecedes_iff_height_radial_lex`
  donne `T_e ≤ T_l`).
- **I4 — le passage OFF porte TOUTES les hypothèses de PITE et `J = 0`** :
  `off_excess_zero {z} (hOff : PIsOffCriticalLine z.1) : ∃ p hE hL,
    nZeroSourceIndex l = nZeroSourceIndex e + 1 ∧ occurrence zL = expectedMinimumPrime zE ∧
    occurrence zE < occurrence zL ∧ interTowerExcess p hE hL = 0`
  (depuis `off_event_increment_without_height` + I3).
- **I5 — PITE ⟺ RH** : `interTowerExcess_pos_iff_riemannHypothesis :
  (∀ p hE hL, 0 < interTowerExcess p hE hL) ↔ RiemannHypothesis` ; version restreinte aux passages à
  extrémité OFF, idem.
- **I6 — les hypothèses grammaticales de PITE sont inconditionnelles, donc inertes** :
  `grammar_hypotheses_of_passage (p hE hL) : nZeroSourceIndex l = nZeroSourceIndex e + 1 ∧
    occurrence zL = expectedMinimumPrime zE ∧ occurrence zE < occurrence zL` (= `passage_event_increment`), puis
  `interTowerExcess_pos_of_grammar_iff_riemannHypothesis :
    (∀ p hE hL, [les trois hyps] → 0 < interTowerExcess p hE hL) ↔ RiemannHypothesis`.
  C'est la réfutation formelle de « PITE est une prémisse différente ».
- **I7 — la forme la plus atomique du résidu** :
  `def PNoNullPassage : Prop := ∀ p : TZeroPassage, ¬ PZeroPassageRelationNull p`
  (un seul prédicat de la base, `rZeroPassageHeightGap p = 0`, aucun `β`, aucun `T`, aucune
  positivité, aucune restriction ON/OFF — les passages ON–ON ne sont jamais nuls,
  `passage_height_lt_of_onLine`) ;
  `noNullPassage_iff_riemannHypothesis : PNoNullPassage ↔ RiemannHypothesis` ;
  `riemannHypothesis_of_noNullPassage`. Preuve : `→` via `off_event_increment_without_height` +
  `thm_zeroPassage_null_iff_sameHeight` + `riemannHypothesis_of_noOff` ; `←` via
  `passage_height_lt_of_riemannHypothesis`.
  Corollaire d'atomisation : `noNullPassage_iff_heightProgression`, `noNullPassage_iff_interTowerExcess_pos`
  (les trois prémisses sont la MÊME).
- **I8 — audit de dépendances** : ajouter dans `Audit.lean` (ou en fin de fichier)
  `#print axioms` pour I2, I3, I4, I7 ; vérifier que I2/I3/I4 ne mentionnent `RiemannHypothesis` ni
  dans l'énoncé ni dans la preuve (grep). Ajouter l'import dans `RHV6Fresh.lean`.

## 3. Ce que ce plan NE prétend PAS

- Aucune prémisse strictement plus faible que RH n'est produite : c'est impossible (§1). La prémisse
  la plus réduite obtenue est `PNoNullPassage` (I7), forme atomique de `PHeightProgression`, ⟺ RH.
- La chaîne `M ⟹ J > 0` proposée est RÉFUTÉE comme théorème dérivable de la grammaire seule
  (I4 + I6 + β-aveuglement) ; elle ne peut être établie que par un apport β-visible (amplitude,
  R5), qui reste le verrou, inchangé.
- Aucune expérience numérique n'est rejouée ; E115 (J_1 = (T_2−T_1)·log(5/3) ≈ 3.518) est cité.

## 4. Discipline

`main` uniquement ; `lake build` PASS avant commit ; commit + push directs ; livraison en français
avec bloc de build puis bloc `RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
