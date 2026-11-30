# RHV5Fresh Dependency Analysis Report
**Date:** 2026-09-18  
**Scope:** 46 .lean files in `/opt/NeuroSymbolicModel/formalization/RHV5Fresh/RHV5Fresh`

---

## A. MODULE IMPORT GRAPH

**Total modules:** 46  
**Format:** Each module lists its direct intra-RHV5Fresh imports and its in-degree (# of modules importing it).

### Import Graph (Adjacency List)

```
Assembly.OffPrimeInvariant
  -> Core.Passage, Global.M9Port, Off.OffSameHeightPassage
  [in-degree: 0]

Bridge.CellExit
  -> Prime.ContactPrimeBlock, Tower.StateAddress
  [in-degree: 2]

Bridge.FibreOccurrence
  -> Global.M9Port, Prime.HeightEventPrimeGap, Zeta.TrueOffMirror
  [in-degree: 1]

Bridge.InterMemberProgression
  -> Prime.ContactProgression, Tower.TowerOfTrueZero
  [in-degree: 1]

Bridge.MemberSensitivePreOffWeld
  -> Prime.ContactPrimeBlock, Prime.ReconstructedEventPaths, Tower.AuthenticContacts, Tower.TowerOfTrueZero
  [in-degree: 0]

Core.ConsecutiveTriple
  -> Tower.AuthenticContacts
  [in-degree: 1]

Core.Passage
  -> Core.Zeta
  [in-degree: 1]

Core.Prime
  (no imports)
  [in-degree: 0]

Core.Tower
  -> Tower.SelectedState, Tower.StateAddress, Tower.TowerTravel
  [in-degree: 0]

Core.Zeta
  -> Zeta.TrueOffMirror
  [in-degree: 1]

Diagnostics.HeightAddressIndependence
  -> Prime.HeightEventPrimeGap, Tower.CountingChain
  [in-degree: 0]

Diagnostics.P10Refutation
  -> Tower.TowerOfTrueZero
  [in-degree: 0]

Global.M9Port
  (no imports)
  [in-degree: 6] <- highly imported

Off.ExactMirrorDisplacement
  -> Tower.TowerOfTrueZero
  [in-degree: 0]

Off.MirrorFullStep
  -> Tower.TowerTravel
  [in-degree: 1]

Off.OffGrammaticalProgression
  -> Off.OffSameHeightPassage, Off.SameRungCounting
  [in-degree: 2]

Off.OffSameHeightPassage
  -> Prime.HeightEventPrimeGap, Zeta.TrueOffMirror
  [in-degree: 4]

Off.PassageArithmetic
  -> Off.PassageRoles, Prime.ContactProgression, Prime.TwoSidedCorrespondence
  [in-degree: 2]

Off.PassageDichotomy
  -> Bridge.InterMemberProgression, Off.OffSameHeightPassage, Off.PassageArithmetic
  [in-degree: 2]

Off.PassageRoles
  -> Off.OffGrammaticalProgression
  [in-degree: 2]

Off.PassageTravel
  -> Off.PassageDichotomy
  [in-degree: 1]

Off.SameHeightFullStep
  -> Off.MirrorFullStep
  [in-degree: 0]

Off.SameHeightJunction
  -> Off.StateSeparation
  [in-degree: 0]

Off.SameRungCounting
  -> Off.StateSeparation, Tower.GrammarJump
  [in-degree: 1]

Off.StateSeparation
  -> Bridge.CellExit
  [in-degree: 4]

Prime.CanonicalEventPaths
  -> Prime.DiscreteEvents, Prime.GapEvent
  [in-degree: 1]

Prime.ContactPrimeBlock
  (no imports)
  [in-degree: 3]

Prime.ContactProgression
  -> Prime.TwoSidedCorrespondence, Tower.AuthenticContactLocalization
  [in-degree: 2]

Prime.DiscreteEvents
  (no imports)
  [in-degree: 1]

Prime.GapEvent
  (no imports)
  [in-degree: 5] <- moderately imported

Prime.HeightEventPrimeGap
  -> Prime.GapEvent
  [in-degree: 3]

Prime.ReconstructedEventPaths
  -> Global.M9Port, Prime.CanonicalEventPaths
  [in-degree: 1]

Prime.TwoSidedCorrespondence
  -> Core.ConsecutiveTriple, Global.M9Port, Prime.GapEvent
  [in-degree: 2]

Terminal.ConditionalRH
  -> Bridge.FibreOccurrence, Off.OffGrammaticalProgression, Off.OffSameHeightPassage,
     Off.PassageArithmetic, Off.PassageDichotomy, Off.PassageRoles, Off.PassageTravel,
     Off.StateSeparation, Terminal.Universalization
  [in-degree: 0]

Terminal.Universalization
  -> Zeta.NontrivialReduction
  [in-degree: 1]

Tower.AuthenticAddress
  -> Global.M9Port, Tower.AuthenticContacts
  [in-degree: 1]

Tower.AuthenticContactLocalization
  -> Prime.GapEvent, Tower.AuthenticAddress
  [in-degree: 1]

Tower.AuthenticContacts
  -> Tower.TowerOfTrueZero
  [in-degree: 4]

Tower.CountingChain
  -> Off.StateSeparation, Prime.ContactPrimeBlock, Tower.SelectedState
  [in-degree: 2]

Tower.GrammarJump
  -> Prime.GapEvent, Tower.CountingChain
  [in-degree: 1]

Tower.SelectedState
  -> Bridge.CellExit, Global.M9Port
  [in-degree: 2]

Tower.StateAddress
  -> Tower.AuthenticContacts
  [in-degree: 2]

Tower.TowerOfTrueZero
  -> Zeta.TrueOffMirror
  [in-degree: 5] <- highly imported

Tower.TowerTravel
  (no imports)
  [in-degree: 2]

Zeta.NontrivialReduction
  -> Zeta.TrueOffMirror
  [in-degree: 1]

Zeta.TrueOffMirror
  (no imports)
  [in-degree: 5] <- highly imported
```

---

## B. TOP MODULES (In-Degree = 0)

**Total:** 10 modules that no other module imports (terminal/leaf modules in the dependency hierarchy).

```
1. Assembly.OffPrimeInvariant
2. Bridge.MemberSensitivePreOffWeld
3. Core.Prime
4. Core.Tower
5. Diagnostics.HeightAddressIndependence
6. Diagnostics.P10Refutation
7. Off.ExactMirrorDisplacement
8. Off.SameHeightFullStep
9. Off.SameHeightJunction
10. Terminal.ConditionalRH
```

**Significance:** These are the "leaves" of the dependency tree. Modules not imported by anything else. `Terminal.ConditionalRH` is among them, indicating the main terminal module is a top-level leaf (it depends on many, but nothing depends on it).

---

## C. TRANSITIVE IMPORT CLOSURES FOR ANCHOR MODULES

**Anchor modules (per specification):**
1. Assembly.OffPrimeInvariant
2. Terminal.ConditionalRH
3. Terminal.Universalization
4. Off.PassageTravel
5. Off.PassageDichotomy
6. Bridge.CellExit
7. Bridge.FibreOccurrence

**Matrix:** Module × Anchor (X = module is in anchor's transitive closure)

| Module | OffPrimeInv | ConditionalRH | Universal | PassageTravel | PassageDichotomy | CellExit | FibreOcc |
|--------|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| Assembly.OffPrimeInvariant | X | | | | | | |
| Bridge.CellExit | | X | | X | X | X | |
| Bridge.FibreOccurrence | | X | | | | | X |
| Bridge.InterMemberProgression | | X | | X | X | | |
| Bridge.MemberSensitivePreOffWeld | | | | | | | |
| Core.ConsecutiveTriple | | X | | X | X | | |
| Core.Passage | X | | | | | | |
| Core.Prime | | | | | | | |
| Core.Tower | | | | | | | |
| Core.Zeta | X | | | | | | |
| Diagnostics.HeightAddressIndependence | | | | | | | |
| Diagnostics.P10Refutation | | | | | | | |
| Global.M9Port | X | X | | X | X | X | X |
| Off.ExactMirrorDisplacement | | | | | | | |
| Off.MirrorFullStep | | | | | | | |
| Off.OffGrammaticalProgression | | X | | X | X | | |
| Off.OffSameHeightPassage | X | X | | X | X | | |
| Off.PassageArithmetic | | X | | X | X | | |
| Off.PassageDichotomy | | X | | X | X | | |
| Off.PassageRoles | | X | | X | X | | |
| Off.PassageTravel | | X | | X | | | |
| Off.SameHeightFullStep | | | | | | | |
| Off.SameHeightJunction | | | | | | | |
| Off.SameRungCounting | | X | | X | X | | |
| Off.StateSeparation | | X | | X | X | X | |
| Prime.CanonicalEventPaths | | | | | | | |
| Prime.ContactPrimeBlock | | X | | X | X | X | |
| Prime.ContactProgression | | X | | X | X | | |
| Prime.DiscreteEvents | | | | | | | |
| Prime.GapEvent | X | X | | X | X | X | X |
| Prime.HeightEventPrimeGap | X | X | | X | X | X | X |
| Prime.ReconstructedEventPaths | | | | | | | |
| Prime.TwoSidedCorrespondence | | X | | X | X | | |
| Terminal.ConditionalRH | | X | | | | | |
| Terminal.Universalization | | X | X | | | | |
| Tower.AuthenticAddress | | X | | X | X | | |
| Tower.AuthenticContactLocalization | | X | | X | X | | |
| Tower.AuthenticContacts | | X | | X | X | X | |
| Tower.CountingChain | | X | | X | X | | |
| Tower.GrammarJump | | X | | X | X | | |
| Tower.SelectedState | | X | | X | X | X | |
| Tower.StateAddress | | X | | X | X | X | |
| Tower.TowerOfTrueZero | | X | | X | X | X | |
| Tower.TowerTravel | | | | | | | |
| Zeta.NontrivialReduction | | X | X | | | | |
| Zeta.TrueOffMirror | X | X | X | X | X | X | X |

---

## D. DEAD MODULES

**Dead modules:** Not in any anchor's transitive closure AND not an anchor themselves.

**Total:** 13 dead modules

```
1. Bridge.MemberSensitivePreOffWeld
2. Core.Prime
3. Core.Tower
4. Diagnostics.HeightAddressIndependence
5. Diagnostics.P10Refutation
6. Off.ExactMirrorDisplacement
7. Off.MirrorFullStep
8. Off.SameHeightFullStep
9. Off.SameHeightJunction
10. Prime.CanonicalEventPaths
11. Prime.DiscreteEvents
12. Prime.ReconstructedEventPaths
13. Tower.TowerTravel
```

**Significance:** These modules are not on the path to any of the 7 specified anchor modules. They may be infrastructure, diagnostics, or old/unused code. The presence of `Core.Prime`, `Core.Tower`, and diagnostic modules suggests they are foundational but not consumed by the active terminal paths.

---

## E. DECLARATION USAGE

**Total declarations:** 408  
**Total unused (0 code uses, 0 comment uses):** 128  
**Unused percentage:** 31.4%

### Summary by File

| File | Unused Decls |
|------|:---:|
| Bridge.CellExit | 1 |
| Bridge.FibreOccurrence | 2 |
| Bridge.InterMemberProgression | 12 |
| Bridge.MemberSensitivePreOffWeld | 10 |
| Core.ConsecutiveTriple | 4 |
| Core.Passage | 1 |
| Diagnostics.P10Refutation | 1 |
| Off.ExactMirrorDisplacement | 5 |
| Off.MirrorFullStep | 2 |
| Off.OffGrammaticalProgression | 2 |
| Off.PassageArithmetic | 5 |
| Off.PassageRoles | 5 |
| Off.SameHeightFullStep | 1 |
| Off.SameHeightJunction | 1 |
| Off.SameRungCounting | 2 |
| Prime.CanonicalEventPaths | 1 |
| Prime.ContactPrimeBlock | 2 |
| Prime.ContactProgression | 2 |
| Prime.DiscreteEvents | 4 |
| Prime.HeightEventPrimeGap | 9 |
| Prime.ReconstructedEventPaths | 3 |
| Prime.TwoSidedCorrespondence | 12 |
| Tower.AuthenticAddress | 7 |
| Tower.AuthenticContactLocalization | 2 |
| Tower.AuthenticContacts | 7 |
| Tower.CountingChain | 2 |
| Tower.GrammarJump | 6 |
| Tower.SelectedState | 7 |
| Tower.StateAddress | 1 |
| Tower.TowerTravel | 7 |
| Zeta.NontrivialReduction | 1 |

### Top Files by Unused Declarations

1. **Bridge.InterMemberProgression:** 12 unused theorems (P1, P3, P4, P5, P6, P7, PC3Distinct, SameEventBoundary, TowerQuantum, AuthenticPair)
2. **Prime.TwoSidedCorrespondence:** 12 unused theorems (RHV4-related, occurrence, order, history, gaps, events)
3. **Tower.AuthenticAddress:** 7 unused theorems
4. **Tower.AuthenticContacts:** 7 unused theorems
5. **Tower.SelectedState:** 7 unused theorems
6. **Tower.GrammarJump:** 6 unused theorems
7. **Tower.TowerTravel:** 7 unused theorems

**Interpretation:** High unused counts in Bridge.InterMemberProgression and Prime.TwoSidedCorrespondence suggest these are foundational modules with helper lemmas that support downstream theorems but are not directly referenced. Tower infrastructure also has many unused helper theorems.

---

## F. THEOREMS BY CONCLUSION

**Target conclusions:** `RiemannHypothesis`, `False`, or `¬...` (negation)  
**Total found:** 3 theorems

### Theorems Concluding RiemannHypothesis or RH-Equivalent

| File:Line | Theorem Name | Conclusion | Hypotheses (P-prefixed Prop defs) |
|-----------|--------------|-----------|-----------------------------------|
| Terminal.ConditionalRH:117 | `riemannHypothesis_of_cellExitLaw` | `RiemannHypothesis` | **PCellExitLaw** |
| Terminal.ConditionalRH:129 | `riemannHypothesis_of_fibreOccurrenceLaw` | `RiemannHypothesis` | **PFibreOccurrenceLaw** |
| Terminal.ConditionalRH:149 | `thm_fibreOccurrenceLaw_iff_riemannHypothesis` | `PFibreOccurrenceLaw ↔ RiemannHypothesis` | *(biconditional, no additional hypotheses in signature)* |

**Key hypotheses:**
- `PCellExitLaw`: Named hypothesis for cell-exit law
- `PFibreOccurrenceLaw`: Named hypothesis for fibre occurrence law

**Significance:** Both theorems are conditional on a single named Prop-valued hypothesis. The biconditional states equivalence. No third hypothesis appears; the terminal is built on two foundational premises.

---

## G. RHV3 SURFACE

**RHV3Lean identifiers imported into RHV5Fresh:** 65 total

### Top 25 by Usage (# of RHV5Fresh modules using it)

| Identifier | # Modules | Primary Modules |
|-----------|:---:|-----------|
| `rZeroHeight` | 35 | Ubiquitous (Assembly, Bridge, Core, Diagnostics, Off, Prime, Tower, Zeta) |
| `rZeroRadialPosition` | 18 | Assembly, Core.Zeta, Diagnostics, Off, Tower |
| `PZeroMembersConsecutive` | 16 | Bridge, Core, Diagnostics, Off, Prime |
| `thm_zeroRadialPosition_positive` | 11 | Diagnostics, Off, Tower |
| `PIsOffCriticalLine` | 8 | Assembly, Bridge, Core, Off, Terminal |
| `cZeroSupport` | 6 | Assembly, Bridge, Off, Terminal, Tower, Zeta |
| `PZeroMemberPrecedes` | 6 | Core, Off |
| `thm_edgeRank_le_iff_lt_primeAtRank` | 6 | Off, Tower |
| `thm_zeroSourceIndex_succ_of_consecutive` | 5 | Core, Diagnostics, Off, Tower |
| `thm_primeAtRank_lt_successor` | 4 | Assembly, Off, Prime, Tower |
| `thm_primeAtRank_isPrime` | 4 | Off, Prime, Tower |
| `thm_primeAtRank_injective` | 3 | Bridge, Global, Prime |
| `thm_cellFoundCount_eq_edgeRankDifference` | 3 | Bridge, Off, Prime |
| `thm_primeAtRank_strictMono` | 3 | Bridge, Off, Tower |
| `thm_consecutive_members_distinct` | 3 | Core, Off, Terminal |
| `thm_zeroMemberPrecedes_iff_height_radial_lex` | 3 | Core, Off, Tower |
| `thm_mirror_radialPosition` | 3 | Off, Zeta |
| `thm_zeroRadialPosition_lt_one` | 3 | Off, Zeta |
| `thm_heightEventIndex_eq_of_sameHeight` | 2 | Diagnostics, Prime |
| `thm_sameHeight_sameReconstructedPrime` | 2 | Diagnostics, Prime |

**Total RHV3 surface:** 65 identifiers  
**Largest connectivity:** `rZeroHeight` (35 modules), the fundamental zero-height reference type

---

## SUMMARY TABLE

| Metric | Value |
|--------|:---:|
| **Total .lean files** | 46 |
| **Total modules** | 46 |
| **Top modules (in-degree 0)** | 10 |
| **Dead modules** | 13 |
| **Total declarations** | 408 |
| **Unused declarations** | 128 |
| **Unused %** | 31.4% |
| **Theorems concluding RiemannHypothesis** | 2 |
| **Theorems with False conclusion** | 0 |
| **Theorems with ¬ (negation) conclusion** | 0 |
| **RiemannHypothesis ↔ ... equivalences** | 1 |
| **Distinct named hypothesis Prop-defs** | 2 (PCellExitLaw, PFibreOccurrenceLaw) |
| **RHV3 surface identifiers** | 65 |
| **Most widely used RHV3 identifier** | `rZeroHeight` (35 modules) |

---

## KEY FINDINGS

1. **Terminal architecture:** Two top-level modules — `Terminal.ConditionalRH` and `Assembly.OffPrimeInvariant`. The main terminal is conditional on two named hypotheses: `PCellExitLaw` and `PFibreOccurrenceLaw`.

2. **Anchor closures:** `Terminal.ConditionalRH` is the largest closure (25+ modules), with `Off.PassageDichotomy`, `Off.PassageTravel`, `Bridge.CellExit`, and `Bridge.FibreOccurrence` as intermediate converging points.

3. **Dead modules:** 13 modules are outside all anchor closures. Notable: foundational Core infrastructure (`Core.Prime`, `Core.Tower`), diagnostics (`P10Refutation`, `HeightAddressIndependence`), and some Off branches (`ExactMirrorDisplacement`, `SameHeightFullStep`, `SameHeightJunction`).

4. **High-import targets:**
   - `Global.M9Port`: 6 importers (foundational infrastructure)
   - `Prime.GapEvent`: 5 importers
   - `Zeta.TrueOffMirror`: 5 importers
   - `Tower.TowerOfTrueZero`: 5 importers
   - `Off.OffSameHeightPassage`: 4 importers

5. **Unused declarations:** 31.4% of declarations are unused. Largest concentrations in:
   - Bridge.InterMemberProgression (12 theorems, mostly RHV4 P-series helper lemmas)
   - Prime.TwoSidedCorrespondence (12 theorems, mostly RHV4 correspondence helpers)
   - Tower infrastructure (Address, Contacts, SelectedState, GrammarJump, TravelTravel combined: 28 unused)

   This suggests substantial RHV4 compatibility scaffolding that does not feed into the active A26–A29 terminal route.

6. **RHV3 dependency:** Heavy use of zero-height/radial geometry (`rZeroHeight`, `rZeroRadialPosition`) and member consecutivity predicates (`PZeroMembersConsecutive`). The 65-identifier surface represents fundamental lemmas about zero localization and member grammar that are not reimplemented in RHV5Fresh.

