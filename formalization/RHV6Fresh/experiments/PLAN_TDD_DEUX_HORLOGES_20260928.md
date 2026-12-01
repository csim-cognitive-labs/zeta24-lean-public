# PLAN TDD — deux horloges (membres `n`, hauteurs `h`) et la portée `S_n(T)` — 2026-09-28

Auteur de la demande : l'auteur (2026-09-28), « nous cherchons une progression obligatoire de T ;
nous avons déjà EV = EV + 1 ». Exécutant prévu : Sonnet. Branche : `piste-deux-horloges-20260928`
(créée depuis `main`). Hiérarchie d'autorité : CLAUDE.md §2 (code compilé d'abord).

## 0. Audit préalable : où `T` entre réellement dans le code (fait, 2026-09-28)

Relecture directe (`grep rZeroHeight`, 20 fichiers RHV6Fresh + base `rhv3_lean`). Points d'entrée
de `T = rZeroHeight z.1`, sans doublon :

| # | Objet compilé | Fichier | Rôle de `T` |
|---|---|---|---|
| 1 | `rTowerPhase z = arctan(T/β)` | `Tower/TrueTower.lean`, `Direct/MirrorCount.lean:75` | phase |
| 2 | `contactAt z k = exp((φ + kπ)/T)` | `Tower/Incidences.lean`, `MirrorCount.lean:82-91` | contacts |
| 3 | `log(C_{k+1}/C_k) = π/T` | `Terminal/ReadingArithmetic.lean:34-91` | pas d'anneau |
| 4 | `towerPosition z q = (T·log q − φ)/π` | `Direct/PivotCell.lean:50` | position continue |
| 5 | `reaches S p ↔ T·log p ≤ φ + (k+m)π` | `Direct/Raccords.lean:149-168` | lecture « atteint » |
| 6 | `zeroTerm`, `zeroPoint_im = T` | `Terminal/ExplicitFormulaLink.lean:44-185` | fréquence analytique |
| 7 | ordre lexicographique `(T, β)` | `thm_zeroMemberPrecedes_iff_height_radial_lex` (base) | horloge membres `n` |
| 8 | `tZeroHeightEvent z = ⟨T, _⟩`, `nZeroHeightEventIndex` | `RHV3Lean/Objects/HeightEventPrimeGap.lean:20-55` | horloge hauteurs `h` |
| 9 | **`TowerPrimeGapSpan z n = T/π · log(p_{n+1}/p_n)`** | `RHV3Lean/Objects/TowerPrimeGapSpan.lean:136` | liaison directe `T`–grammaire première |
| 10 | fibre finie de hauteur `T` | `Voyage/FiberSuccessor.lean:25-61`, `thm_zeroHeightFiber_finite` | même-hauteur |

**Constat décisif de l'audit** : le point 9 (`TowerPrimeGapSpan`, TDD-1 du plan de l'auteur) n'est
PAS à porter : il est déjà dans la base `rhv3_lean` (autorité niveau 1), avec toute sa famille
compilée (`thm_towerPrimeGapSpan_diff`, `_eq_iff_height_eq`, `_gt_iff_height_gt`,
`_heightGap_formula`, `thm_primeGap_recovered_from_span`, `_eq_of_heightGap_zero`). Il est listé dans
`rhv3_lean/RHV3Lean.lean` mais **jamais importé dans RHV6Fresh** (grep négatif). Le point 8
(`HeightEventPrimeGap`) est déjà importé par `Terminal/EventHeightProgression.lean`.

Déjà compilé dans RHV6Fresh sur les deux horloges (`Terminal/EventHeightProgression.lean`) :
- `passage_event_increment` : `Δn = 1`, `Occ(L) = p_min(E)`, `Occ(E) < Occ(L)` sur tout passage ;
- `heightEventIndex_le_sourceIndex` : `h(z) ≤ n(z)` pour tout `z` ;
- `off_heightEventIndex_lt_sourceIndex` : hors ligne, `∃ w, h(w) < n(w)` ;
- `grammarsAgree_iff_riemannHypothesis` : `(∀z, n = h) ↔ RH` ;
- `occurrences_agree_iff_riemannHypothesis` : `(∀z, Occ(z) = p(h(z))) ↔ RH` ;
- `off_event_increment_without_height` : témoin OFF `Δn = 1`, `T_E = T_L`.

Ce qui manque et que ce plan construit : la matérialisation SIMULTANÉE des deux horloges sur un
passage (TDD-2/3), l'instanciation OFF (TDD-4), la version RHV6 de la portée (TDD-1) et la recherche
d'un troisième objet canonique (TDD-5). Aucune contradiction n'est attendue a priori ; le plan
DOCUMENTE ce que le code force, ne fabrique rien.

## 1. Fichier cible

Un seul fichier nouveau : `RHV6Fresh/Terminal/TwoClocks.lean`, importé depuis `RHV6Fresh.lean`
(après `Terminal.EventHeightProgression`). Imports :
```lean
import RHV6Fresh.Terminal.EventHeightProgression
import RHV6Fresh.Direct.PivotCell
import RHV3Lean.Objects.TowerPrimeGapSpan
```
Namespace `RHV6Fresh`, `open RHV3Lean`. Docstrings en français. Aucun `sorry`, `admit`, axiome.
Pas de `linarith`/`nlinarith` aveugle sur des compositions de définitions : `unfold` + `rw` de
théorèmes nommés + `ring`/`field_simp` (leçon du TDD ★ du 2026-09-27, qui a compilé du premier coup
par construction explicite là où la recherche aveugle échouait).

## 2. Les six tests, dans l'ordre

### TDD-1 — la portée du passage en termes d'occurrences (version RHV6)
```lean
theorem passage_span_eq_log_occurrences (p : TZeroPassage)
    (hE : 0 < rZeroHeight p.zEarlierMember) (hL : 0 < rZeroHeight p.zLaterMember) :
    TowerPrimeGapSpan ⟨p.zEarlierMember, hE⟩ (nZeroSourceIndex p.zEarlierMember) =
      rZeroHeight p.zEarlierMember / Real.pi *
        Real.log ((occurrence ⟨p.zLaterMember, hL⟩ : ℝ) / (occurrence ⟨p.zEarlierMember, hE⟩ : ℝ))
```
Chaîne : `unfold TowerPrimeGapSpan rPrimeGapLogRatio rTowerHeight` ;
`occurrence_successor_of_passage p hE hL` (`Occ(L) = fnPrimeSuccessor (n_E)`) ;
`occurrence_eq_canonicalAnchor` + `nMemberCanonicalAnchor` (`Occ(E) = fnPrimeAtRank n_E`,
`MemberSensitiveMZCorrespondence.lean:91`). Modèle : `thm_passage_span_eq_log` dans
`RHV5Fresh/Off/PassageTravel.lean:229` (hors hiérarchie, à réécrire, pas à importer).
Corollaire : `passage_span_pos` : `0 < TowerPrimeGapSpan zE n_E` (`thm_primeGapLogRatio_pos`,
`z.2`, `Real.pi_pos`).

### TDD-2 — dichotomie de l'horloge des hauteurs sur un passage
Théorème nouveau (le seul non trivial du plan) :
```lean
theorem passage_heightEventIndex_dichotomy (p : TZeroPassage)
    (hE : 0 < rZeroHeight p.zEarlierMember) (hL : 0 < rZeroHeight p.zLaterMember) :
    (rZeroHeight p.zEarlierMember < rZeroHeight p.zLaterMember ∧
        nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zLaterMember, hL⟩) =
          nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zEarlierMember, hE⟩) + 1) ∨
    (rZeroHeight p.zEarlierMember = rZeroHeight p.zLaterMember ∧
        nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zLaterMember, hL⟩) =
          nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zEarlierMember, hE⟩))
```
Preuve attendue : `p.precedes` (ou le champ de consécutivité de `TZeroPassage`,
`RHV3Lean/Objects/Passage.lean:68`) + `thm_zeroMemberPrecedes_iff_height_radial_lex` donne
`T_E < T_L ∨ (T_E = T_L ∧ β_E < β_L)`.
- Branche `=` : `thm_heightEventIndex_eq_of_sameHeight` (déjà compilé).
- Branche `<` : construire `g : TZeroHeightGap` avec `earlier := tZeroHeightEvent zE`,
  `later := tZeroHeightEvent zL`, `height_lt := h`, et `consecutive` : s'il existait une hauteur
  habitée `T_m` avec `T_E < T_m < T_L`, son zéro témoin `m` vérifierait
  `PZeroMemberPrecedes zE m ∧ PZeroMemberPrecedes m zL` (par le lemme lex, disjoint gauche des deux
  côtés), contredisant `p.hConsecutive.2` (`PZeroMembersConsecutive`, `ZeroGapGrammar.lean:149`).
  Puis `thm_consecutiveHeightEvents_index_succ g`.
Vérifier d'abord le nom exact du champ de consécutivité de `TZeroPassage` (lire `Passage.lean:68-90`).

### TDD-3 — le record des deux horloges (matérialisation, pas de contradiction)
```lean
structure ClockState (z : TrueZero) where
  n  : ℕ := nZeroSourceIndex z.1
  h  : ℕ := nZeroHeightEventIndex (tZeroHeightEvent z)
  T  : ℝ := rZeroHeight z.1
  pn : ℕ := occurrence z
  ph : ℕ := nHeightEventMZOccurrence (tZeroHeightEvent z)
  Sn : ℝ := TowerPrimeGapSpan z (nZeroSourceIndex z.1)
  kc : ℤ := pivotCoordinate z (expectedMinimumPrime z)
```
Préférer des `def clockState (z) : ClockState z` avec champs SANS valeur par défaut, calculés (jamais
stockés comme certificats). Théorèmes de synchronisation :
- `clock_h_le_n` : `h ≤ n` (`heightEventIndex_le_sourceIndex`) ;
- `clock_pn_eq` : `pn = fnPrimeAtRank n` ; `clock_ph_eq` : `ph = fnPrimeAtRank h`
  (`thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional`) ;
- `clock_ph_le_pn` : `ph ≤ pn` (monotonie de `fnPrimeAtRank` — chercher `thm_primeAtRank_mono`
  ou `thm_primeAtRank_strictMono` dans la base ; sinon le dériver de
  `thm_primeAtRank_lt_successor` par induction, sans hypothèse) ;
- `clock_Sn_pos` : `0 < Sn`.
- `clock_agree_iff_riemannHypothesis` : `(∀ z, (clockState z).n = (clockState z).h) ↔ RH`
  (réécriture de `grammarsAgree_iff_riemannHypothesis`).

### TDD-4 — instanciation OFF : le glissement d'une horloge sur l'autre
```lean
theorem off_clock_slip {z : TrueZero} (hOff : PIsOffCriticalLine z.1) :
    ∃ p : TZeroPassage, ∃ hE : 0 < rZeroHeight p.zEarlierMember,
      ∃ hL : 0 < rZeroHeight p.zLaterMember,
        nZeroSourceIndex p.zLaterMember = nZeroSourceIndex p.zEarlierMember + 1 ∧          -- Δn = 1
        nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zLaterMember, hL⟩) =
          nZeroHeightEventIndex (tZeroHeightEvent ⟨p.zEarlierMember, hE⟩) ∧               -- Δh = 0
        0 < TowerPrimeGapSpan ⟨p.zEarlierMember, hE⟩ (nZeroSourceIndex p.zEarlierMember) ∧  -- S_n > 0
        rZeroHeight p.zEarlierMember = rZeroHeight p.zLaterMember ∧                        -- T_E = T_L
        TowerPrimeGapSpan ⟨p.zLaterMember, hL⟩ (nZeroSourceIndex p.zEarlierMember) =
          TowerPrimeGapSpan ⟨p.zEarlierMember, hE⟩ (nZeroSourceIndex p.zEarlierMember)      -- même portée
```
Composition de `off_event_increment_without_height`, TDD-2 (branche `=`), TDD-1,
`thm_towerPrimeGapSpan_eq_iff_height_eq`. Et le contraste ON :
`onLine_clock_sync` : sur un passage dont les deux extrémités sont sur la ligne, `Δn = 1 ∧ Δh = 1`
(`passage_height_lt_of_onLine` + TDD-2 branche `<`).

### TDD-5 — un troisième objet canonique calculé des deux côtés ? (recherche, verdict écrit)
Question unique de l'auteur : existe-t-il un objet compilé calculé d'une part depuis
`(T, heightEvent)` et d'autre part depuis `(n, occurrence)`, hors ceux déjà connus ?
Ce qui est déjà su : le premier canonique `fnPrimeAtRank` est calculé des deux côtés
(`ph = p(h)`, `pn = p(n)`) et ils coïncident partout ⟺ RH (`occurrences_agree_iff_riemannHypothesis`).
Le carré `(n, p_n) / (h, p_h)` existe donc DÉJÀ ; son pont est RH.
À faire (grep + lecture, résultat consigné dans la docstring finale du fichier, pas de fabrication) :
- `Terminal/ExplicitFormulaLink.lean` : `zeroTerm` dépend de `(β, T, q)` — voit-il `n` ou `h` ?
  (attendu : ni l'un ni l'autre ; `T` seul, donc aveugle à la distinction membre/hauteur) ;
- `Direct/Raccords.lean` : `reaches S p` lit `(T, φ, k, m, p)` avec `p = Occ(w)` : côté membres
  seulement ;
- base `M9` (`psiRecoveredFromZeros_eq_psi`, cité dans `HeightEventPrimeGap.lean:162`) :
  inconditionnel, absorbe la présence hors ligne (cf. CLAUDE.md, bullet rh_gap_criterion) ;
- `TowerPrimeGapSpan z n` : fonction de `(T, n)` avec `n` PARAMÈTRE LIBRE — évaluée en
  `n = nZeroSourceIndex` (membre) ou `n = nZeroHeightEventIndex` (hauteur), elle donne deux portées
  `S_n`, `S_h` ; prouver le lemme de comparaison `S_h ≤ S_n`? NON : `rPrimeGapLogRatio` n'est pas
  monotone en `n` (les écarts premiers ne sont pas monotones), donc aucune comparaison n'est un
  théorème — le consigner, ne pas forcer.
- `pivotCoordinate` / `towerPosition` (`Direct/PivotCell.lean`) : côté membres (via `p_min`) ;
  `pivotCoordinate_sameHeight_shift_le_one` ne vaut qu'à `q` commun (vérifié 2026-09-27).
Verdict attendu et à écrire honnêtement : hors `fnPrimeAtRank`, aucun objet compilé n'est calculé
depuis la seule hauteur ET depuis le seul membre ; le seul pont est `n = h`, équivalent à RH.
Si Sonnet trouve un candidat réel, le formaliser comme théorème sans hypothèse ; sinon écrire le
théorème négatif le plus fort qui compile réellement (p. ex. `off_clock_slip` ci-dessus + le fait
que `TowerPrimeGapSpan` est constante sur la fibre de même hauteur, déjà `thm_sameHeight_span_eq`
côté RHV5, à réécrire en RHV6).

### TDD-6 — McPhedran / multiplicité : NON implémenté dans ce plan
Aucun objet compilé de multiplicité/bifurcation n'existe dans la hiérarchie §2 ; l'introduire serait
une prémisse nouvelle. Reporté ; à ne pas coder. Mention dans la docstring finale.

## 3. Discipline
- Branche `piste-deux-horloges-20260928` depuis `main` ; un commit par TDD compilé (ou un commit
  unique si tout compile d'un bloc), message en français,
  ajouté par l'exécutant.
- `lake build` complet PASS avant tout commit ; `grep -rn "sorry\|admit" RHV6Fresh/Terminal/TwoClocks.lean`
  vide ; `#print axioms` sur `off_clock_slip` et `passage_heightEventIndex_dichotomy` : axiomes
  standard seulement.
- Pas de rebase, pas de push sur `main` ; push de la branche seulement.
- Livraison en français avec le bloc de build puis `RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
- Interdit : toute hypothèse non déchargée, toute comparaison « forcée » (voir TDD-5), tout emprunt
  d'un théorème RHV4/RHV5 par import (réécrire dans RHV6 sur les objets RHV6).

## 4. Ce que ce plan ne prétend pas
Aucun des six tests ne produit RH. Ils matérialisent le carré `(n, h, T, S_n)` sur un passage, prouvent
la dichotomie `Δh ∈ {0, 1}` gouvernée par `T_E < T_L` ou `T_E = T_L`, instancient le glissement OFF
`(Δn, Δh) = (1, 0)`, et consignent la recherche d'un troisième pont. La question de l'auteur —
« quelle structure analytique oblige `Δn = 1` à correspondre à `Δh = 1` plutôt qu'à `Δβ ≠ 0` ? » —
est, dans le code, exactement `grammarsAgree_iff_riemannHypothesis` : elle n'est pas fermée par ce
plan, elle est rendue lisible sur un seul record.
