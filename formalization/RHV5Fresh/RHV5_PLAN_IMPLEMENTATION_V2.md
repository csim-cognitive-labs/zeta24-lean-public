# RHV5Fresh — PLAN D'IMPLÉMENTATION V2 (sortie de cellule) — EXÉCUTÉ le 2026-09-17 : M1 849eb93e, M2+M3 624a29ad, M4 253dbf14

Référence sémantique : `RHV5_STRATEGIE_SEMANTIQUE_V2_SORTIE_DE_CELLULE.md` (Partie B).
Objectif : chemin terminal **sans sorry, sans axiome, sans Pending**, conditionnel
à la seule hypothèse nommée `PCellExitLaw` portée dans la signature du terminal.

Ordre strict (chaque module compile seul avant le suivant) :

## M1 — `Tower/StateAddress.lean` (étape A5) — géométrie pure, compatible avec tout maître

Imports : `RHV5Fresh.Tower.AuthenticContacts`.

```lean
theorem thm_state_hasTowerAddress {z} (S : TTrueHarmonicTowerState z) :
    ∃ k : ℤ, Real.log S.contactMinus = (trueTowerOf z).logIncidence k
noncomputable def stateAddress {z} (S : TTrueHarmonicTowerState z) : ℤ :=
    Classical.choose (thm_state_hasTowerAddress S)
theorem thm_stateAddress_minus {z} (S) :
    Real.log S.contactMinus = (trueTowerOf z).logIncidence (stateAddress S)
theorem thm_stateAddress_plus {z} (S) :
    Real.log S.contactPlus = (trueTowerOf z).logIncidence (stateAddress S + 1)
theorem thm_stateAddress_unique {z} (S) (k : ℤ)
    (h : Real.log S.contactMinus = (trueTowerOf z).logIncidence k) : k = stateAddress S
theorem thm_baseContacts_address (z) : stateAddress (baseContacts z) = 0
```

Esquisse de preuve (B5 du maître V2) : `x := T * log C⁻`, `k := ⌊x/π + 1/2⌋`,
`y := x − kπ ∈ [−π/2, π/2)` ; exclure `y = −π/2` via `Real.tan_neg`,
`Real.tan_pi_div_two` (= 0) contre `tan y = T/β > 0` ; `Real.tan_periodic.sub_int_mul_eq`
pour `tan y = tan x` ; `Real.arctan_tan (hy₁) (hy₂)` ; conclure par
`field_simp`. Unicité : `thm_trueTower_incidence_strictOrder` ou injectivité de
`k ↦ (φ + kπ)/T` (`T ≠ 0`, `π ≠ 0`).

Vérification : `lake build RHV5Fresh.Tower.StateAddress` ; aucun `sorry`.

## M2 — `Bridge/CellExit.lean` + `Prime/CountedPlace.lean` (A7, A10)

```lean
noncomputable def memberPlace {z} (S : TTrueHarmonicTowerState z) : ℕ := contactBlockRightRank S
def PCellExit {z w} (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) : Prop :=
    Sz.contactPlus < Sw.contactMinus
def PSameRung {z w} (Sz) (Sw) : Prop := stateAddress Sz = stateAddress Sw
def PCellExitLaw : Prop :=
    ∀ z w : TUpperNonTrivialZetaZero, PZeroMembersConsecutive z.1 w.1 →
      ∃ (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w),
        PCellExit Sz Sw ∧ (rZeroHeight w.1 = rZeroHeight z.1 → PSameRung Sz Sw)
theorem thm_cellExit_place_mono {z w} (Sz) (Sw) (h : PCellExit Sz Sw) :
    memberPlace Sz ≤ contactBlockLeftRank Sw   -- monotonie du rang de bord (CountingRigidity)
```

Aucun `sorry` : ce sont des définitions plus un lemme de monotonie du comptage.

## M3 — `Off/StateSeparation.lean` (A12–A14) — géométrie pure

Imports : `RHV5Fresh.Tower.StateAddress`, `RHV5Fresh.Bridge.CellExit`.

```lean
theorem thm_sameHeight_phaseShift_lt_halfPi (z w) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    |(trueTowerOf w).phase − (trueTowerOf z).phase| < Real.pi / 2
theorem thm_sameRung_sameHeight_logGap {z w} (Sz) (Sw) (hH) (hR : PSameRung Sz Sw) :
    Real.log Sw.contactMinus − Real.log Sz.contactPlus =
      ((trueTowerOf w).phase − (trueTowerOf z).phase − Real.pi) / rZeroHeight z.1
theorem thm_sameRung_sameHeight_insideCell {z w} (Sz) (Sw) (hH) (hR) :
    Sw.contactMinus < Sz.contactPlus
theorem thm_sameHeightPair_cellExit_impossible {z w} (Sz) (Sw) (hH) (hR) : ¬ PCellExit Sz Sw
```

Preuve : `thm_stateAddress_minus/plus`, `logIncidence_eq`, `thm_trueTower_phase`,
bornes `0 < arctan(·) < π/2` (déjà dans `Diagnostics/P10Refutation.lean` :
`thm_trueTower_logIncidence_zero_bounds`), `Real.log_lt_log_iff`.

## M4 — Terminal (A15) — **à lancer après validation du maître V2**

1. `Terminal/ConditionalRH.lean` :
```lean
theorem thm_offMirror_impossible_of_cellExitLaw (h : PCellExitLaw)
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) : False
theorem thm_noOff_of_cellExitLaw (h : PCellExitLaw) (z) : ¬ PIsOffCriticalLine z.1
theorem thm_genuineZero_onCriticalLine_of_cellExitLaw (h) (z) : rZeroRadialPosition z.1 = 1/2
theorem riemannHypothesis_of_cellExitLaw (h : PCellExitLaw) : RiemannHypothesis
```
   Corps : fibre OFF (`thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage`)
   → passage `(a, b)` même hauteur → `h a b P.hConsecutive` → `⟨Sa, Sb, hExit, hRung⟩`
   → `thm_sameHeightPair_cellExit_impossible Sa Sb hHeight (hRung hHeight) hExit`.
2. Supprimer du chemin terminal : `Pending/ExperimentalInterMemberPiOverT.lean`,
   `Off/InterMemberSeparation.lean`, `thm_projectedLater_outside_previousCell`,
   `thm_memberProgression_ineq_tower_geometry`, `interMemberLogSeparation` (forme anchors),
   `requiredInterMemberProgression`. Conserver P1–P9, PC3, NextEvent (compilés, sans sorry).
3. Certification : `lake build` ; grep `declaration uses` = 0 ; `#print axioms
   riemannHypothesis_of_cellExitLaw` = standard ; mise à jour des maîtres
   mathématique et Lean ; promotion du maître V2 en `RHV5_STRATEGIE_SEMANTIQUE.md`.

## Point d'arrêt CLAUDE.md §2/§7

Le maître actif (route `D_prime`) exige que la formule OFF borne la **même**
grandeur `D_prime` par `< 1`. Ce raccord est absent (aucun objet ne relie
`fnPrimeAtRank (nZeroSourceIndex ·)` aux incidences de Tour) et une grandeur
`≥ 1` par discrétude ne peut être bornée par `< 1` que si la configuration est
déjà contradictoire. Conformément à CLAUDE.md §2, M4 et la promotion du
maître V2 attendent validation ; M1–M3 sont de la géométrie de Tour valable
sous tout maître et sont lancés immédiatement.
