# R2 — Assembly audit : nullité OFF et non-nullité première sur le même `TZeroPassage`

Base : `main @ e978d533` (R0 validé). Audit par grep/signatures puis lecture des corps.

## 1. Producteur du passage OFF (objet canonique)

| | |
|---|---|
| OFF_PASSAGE_PRODUCER | `thm_offCriticalLine_existsNullPassage` (RHV3 `Objects/OffFibreAndPassage.lean:209`) : `hOff → ∃ P : TZeroPassage, rZeroPassageHeightGap P = 0 ∧ rZeroHeight P.zEarlierMember = rZeroHeight z` ; forme RHV5 `thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage` (`Off/OffSameHeightPassage.lean:57`) |
| CONDITIONAL / USES_RH / EXTRA_PREMISE | FALSE / FALSE / FALSE |
| objet | `TZeroPassage` (structure `⟨zEarlierMember, zLaterMember, hConsecutive⟩`, `Objects/Passage.lean:68`) |

## 2. Projection A — zéro / OFF : nullité du passage

| THEOREM | FILE | INPUT | OUTPUT | COND | RH | EXTRA | RETARGET |
|---|---|---|---|---|---|---|---|
| `PZeroPassageRelationNull P := rZeroPassageHeightGap P = 0` | `Passage.lean:101` | `TZeroPassage` | Prop (hauteurs égales, `thm_zeroPassage_null_iff_sameHeight`) | — | — | — | déjà sur P |
| `thm_offCriticalLine_existsNullRelationPassage` | `OffFibreAndPassage.lean:227` | `hOff` | `∃ P, PZeroPassageRelationNull P` | F | F | F | déjà sur P |
| `thm_offPassage_never_nonNull` | `OffPassageHeightSignature.lean:128` | `hOff`, P issu de OFF | `¬ PZeroPassageRelationNonNull P` | F | F | F | déjà sur P |
| `thm_tower_preserves_sourceHeightGap_nullity`, `thm_upperOff_tower_preserves_mirrorPassageGap` | `TerminalCoreStrength.lean:134,147` | carrier, P | gap décodé par les Tours = 0 | F | F | F | déjà sur P |
| `thm_off_existsHeightDegenerateZeroTransition` | `TripleTransitionRigidity.lean:184` | `hOff` | `∃ E : TZeroTransitionEvent, E.PHeightDegenerate` | F | F | F | wrapper `⟨P⟩` de P |
| RHV5 : `thm_sameHeight_phaseWindow`, `thm_sameHeight_interleave`, `thm_sameHeight_localRead_exists` | `Off/PassageTravel.lean`, `Off/PassageDichotomy.lean` | `hc, hH` (extrémités de P) | phase/entrelacement/deux barreaux | F | F | F | consomment `P.hConsecutive` + hauteurs |

## 3. Projection B — Seam / histoire première : non-nullité de la transition

| THEOREM | FILE | INPUT | OUTPUT | COND | RH | EXTRA | RETARGET |
|---|---|---|---|---|---|---|---|
| `thm_memberCanonicalAnchors_strict_of_passage` | `MemberPassagePrimeNonNull.lean:26` | `P : TZeroPassage`, hauteurs > 0 | `anchor(earlier) < anchor(later)` (= `p(n) < p(n+1)`) | F | F | F | déjà sur P |
| `thm_memberMZOccurrences_ne_of_passage` | idem `:49` | `hAgree : PM9aChannelIdentityOnNaturals`, P | `occ_MZ(earlier) ≠ occ_MZ(later)` | T (M9a) | F | F — M9a est **prouvée** : `thm_M9aChannelIdentityOnNaturals_proved` | déjà sur P ; version inconditionnelle = composition avec M9a prouvée |
| `thm_memberMZOccurrence_succ_of_passage_unconditional` / RHV5 `thm_M9_memberOccurrence_succ_of_passage` | `MemberSensitiveMZCorrespondence.lean`, `Global/M9Port.lean` | P, hauteurs > 0 | `occ_MZ(later) = fnPrimeSuccessor (index earlier)` | F | F | F | déjà sur P |
| `thm_place_isNeverNull` | `PlaceAndLocalLaw.lean:99` | `TPrimeHistoryPlace` (rang) | `p(r) ≠ p(r+1)` | F | F | F | via `⟨nZeroSourceIndex P.zEarlierMember⟩` |
| `thm_primeTransition_notDiagonal` | `TripleTransitionRigidity.lean:169` | `TPrimeTransitionEvent` (rang) | `entryPrime ≠ exitPrime` | F | F | F | via rang de P |
| `thm_memberPassage_primeNonNull_and_zeroOrder` | `MemberPassagePrimeNonNull.lean:79` | P | non-nullité première **∧** dichotomie zéro (hauteur < ∨ même hauteur ∧ radial <) | F | F | F | déjà sur P |

## 4. Projection dans le canal ψ (ce que P produit dans la reconstruction)

Pour `x > 1` (`smoothed_riemann_explicit_formula`) :

```
smoothedVonMangoldtSum x  =  x/2 − ζ'/ζ(0) + ζ'/ζ(−1)/x + Σ_n trivialZeroResidueTerm x n
                             + Σ_{ρ : IsNontrivialZetaZero} nontrivialZeroResidueTerm x ρ
nontrivialZeroResidueTerm x ρ = −m(ρ) · Perron.f x ρ         (Perron.f x s = x^s/(s(s+1)))
```

Les deux membres `a = P.zEarlierMember`, `b = P.zLaterMember` sont des éléments du type
`{ρ // IsNontrivialZetaZero ρ}` ; leur donnée entrant dans le canal est exactement
`(ρ, m(ρ))` via `Perron.f x ρ`, pour `a = β_a + iT`, `b = β_b + iT` (`|x^a| = x^{β_a}`,
`|x^b| = x^{β_b}`, `β_a ≠ β_b` sous OFF). La fibre de hauteur intervient dans la sommation
symétrique (`nontrivialZetaZerosByHeightFinset`, `_conj`), sans théorème séparant une
contribution OFF. Aucun théorème n'évalue `Σ_ρ` ou `ψ` différemment selon `β`.

CHEBYSHEV_VONMANGOLDT_CANDIDATES : `smoothed_riemann_explicit_formula`,
`psiRecoveredFromZeros_eq_psi`, `thm_psiJump_eq_vonMangoldt`, `thm_prime_iff_vonMangoldt_eq_log`,
`thm_primeCountingFromJ_eq_primeCounting`, `thm_edgePrimeRank_eq_primeCountingFromJ`,
`OffMirrorChebyshevChannel.*` (tous conditionnels à `T1` / `PMirrorSameStageLogGap`),
`TowerPrimeGapSpan` (`thm_towerPrimeGapSpan_eq_iff_height_eq` : même hauteur ⇔ mêmes portées ;
portée > 0 par `thm_primeGapLogRatio_pos` — égalité des portées et positivité coexistent).

## 5. Confrontation sur le même objet

```
OFF_NULLITY_THEOREM        = thm_offCriticalLine_existsNullRelationPassage
                             (conclusion : PZeroPassageRelationNull P, i.e. hauteurs égales)
PRIME_NON_NULLITY_THEOREM  = thm_memberCanonicalAnchors_strict_of_passage
                             (conclusion : fnPrimeAtRank n < fnPrimeAtRank (n+1), n = index earlier)
SAME_CANONICAL_OBJECT      = TRUE   (les deux consomment le même P : TZeroPassage ; aucun wrapper)
RETYPING_REQUIRED          = FALSE
SAME_INVARIANT             = FALSE  (Prop A : écart de hauteur = 0 ; Prop B : p(n) < p(n+1))
```

`exact hNonNull hNull` ne typechecke pas parce que les deux conclusions sont deux Props
différentes, non parce que les objets diffèrent. Le dépôt contient déjà l'audit de ce lien :

- `thm_off_zeroSourceGap_and_strictPrimePlace_coexist` (`TerminalCoreStrength.lean:170`) :
  sur le passage OFF réel, `gap source = 0 ∧ place première non nulle` — coexistence ;
- `thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage` (`:195`) : le transport
  « nullité zéro ⇒ diagonalité première » est **équivalent** à « aucun passage nul »,
  i.e. à la conclusion ; `thm_zeroNullityToPrimeDiagonal_implies_riemannHypothesis` (`:230`) ;
- `thm_off_impossible_of_transitionDegeneracyTransport` (`TripleTransitionRigidity.lean:198`) :
  même structure, hypothèse de transport explicite.

Le seul invariant commun démontré est le canal ψ (§4) ; il est une **identité** valable pour
tout ensemble de zéros et n'assigne pas de valeur différente à `smoothedVonMangoldtSum x`
sous OFF : les deux évaluations (zéro/premier) y coïncident par `smoothed_riemann_explicit_formula`.

## 6. Verdict R2

```
NEW_PREMISE = 0
SUSPECT_SHORTCUT = 0
TERMINAL_COMPOSED = FALSE
```

Premier but non fermé de la chaîne canonique, couche ASSEMBLY :

```
FILE = (Assembly) — GOAL : False
AVAILABLE_FACTS = PZeroPassageRelationNull P ; fnPrimeAtRank n < fnPrimeAtRank (n+1) ;
                  memberMZOccurrence later = fnPrimeSuccessor n ; explicit formula (identité) ;
                  0 < φ_a − φ_b < π/2 ; entrelacement ; lecture deux barreaux j<k
MISSING_INTERFACE = un théorème inconditionnel du dépôt évaluant un même invariant
                    (ψ / comptage / portée) de deux façons incompatibles sous
                    « hauteurs égales ∧ β_a ≠ β_b » ; le seul lien formalisé
                    (`PZeroNullityForcesPrimeDiagonal`) est ↔ « aucun passage nul »
ARCHITECTURAL_LAYER = Assembly (R5) — pas Core, pas Seam, pas Passage, pas OFF
```

Aucune thèse n'est déclarée réfutée : aucun théorème ne nie l'énoncé sémantique S9.
