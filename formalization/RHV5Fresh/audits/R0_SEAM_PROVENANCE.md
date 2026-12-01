# R0 — Audit de provenance du Seam zéro/premier (2026-09-18)

Base : `main @ 7498f54b`. Audit exécuté par agent (Haiku) et contre-vérifié par lecture
directe des corps + `#print axioms` (scratch `scratchpad/AxSeam.lean`).

## R0-Z — zéro

| objet | fichier | nature | dépend de premiers ? |
|---|---|---|---|
| `TNonTrivialZetaZero`, `TUpperNonTrivialZetaZero` | RHV3Lean `Objects/TrueZero.lean` | DEFINITION (sous-type de `riemannZeta ρ = 0`, bande) | non |
| `rZeroHeight`, `rZeroRadialPosition` | `TrueZero.lean` | DEFINITION (`Im`, `Re` du support) | non |
| `PZeroMembersConsecutive`, `TZeroPassage` | `Objects/Passage.lean` | DEFINITION (ordre lex hauteur/radial, voisinage) | non |
| `nZeroSourceIndex z := (upperZerosBelow z).toFinset.card` | `Objects/MemberZeroSourceOccurrence.lean:116` | DEFINITION | non (comptage de membres) |
| `thm_zeroSourceIndex_succ_of_consecutive` | idem | THEOREM | non |

## R0-P — premiers

| objet | fichier | nature | dépend de Tours/zéros ? |
|---|---|---|---|
| `fnPrimeAtRank n := Nat.nth Nat.Prime n` | `Objects/PrimeGapGrammar.lean:57` | DEFINITION (Mathlib `Nat.nth`) | non |
| `fnPrimeSuccessor n := fnPrimeAtRank (n+1)`, `nPrimeGap` | idem | DEFINITION | non |
| `Nat.primeCounting`, `Nat.Prime` | Mathlib | EXTERNAL | non |
| `nEdgePrimeRank x = π(⌊x⌋)` | `Objects/CountingRigidity.lean:71` | DEFINITION | non |

## R0-S — Seam : graphe réel des flèches

```
riemannZeta, {ρ // IsNontrivialZetaZero ρ}, logDeriv riemannZeta 0 / (-1), zéros triviaux
   │ DEFINITION  smoothedZeroFormula x  (ZetaSmoothedZeroFormulaP5.lean:15)
   ▼
smoothedZeroFormula x = smoothedVonMangoldtSum x   (x > 1)
   │ THEOREM  smoothed_riemann_explicit_formula  (ZetaSmoothedExplicitFormulaP4_6.lean:217, Perron)
   ▼
smoothedZeroPrimitive x := x·smoothedZeroFormula x ;  psiRecoveredFromZeros x := Δ_N smoothedZeroPrimitive
   │ THEOREM  psiRecoveredFromZeros_eq_psi (x ≥ 2) = Chebyshev.psi x  (ZetaSmoothedUnsmoothingP5.lean:130)
   ▼
rPsiZeroChannel x := if 1 < x then (psiRecoveredFromZeros x).re else 0   (ZeroSourceExplicitFormulaChannel.lean:124)
   │ DEFINITION (côté zéro ; ne mentionne ni fnPrimeAtRank, ni Nat.Prime, ni Nat.primeCounting)
   ▼
fnReconstructGrammar ψ := ⟨ψ, weightFromPsi, PPrimeFromPsi, countingFromPsi, primeAtRankFromPsi, gapAtRankFromPsi⟩
   │ DEFINITION (foncteur, argument = canal ; ZeroSourceReconstruction.lean:236)
   ▼
(fnReconstructGrammar rPsiZeroChannel).{isPrime, primeAt, counting, gapAt, succ} = {Nat.Prime, fnPrimeAtRank, Nat.primeCounting, nPrimeGap, fnPrimeSuccessor}
   │ THEOREM  thm_M9a_M9b_components_unconditional (:270) via thm_M9aChannelIdentityOnNaturals_proved,
   │          thm_prime_iff_vonMangoldt_eq_log (VonMangoldtChebyshev.lean:95)
   ▼
nMemberMZOccurrence z := (fnReconstructGrammar rPsiZeroChannel).primeAt (nZeroSourceIndex z)   (côté zéro)
nMemberCanonicalAnchor z := fnPrimeAtRank (nZeroSourceIndex z)                                  (côté premier)
   │ THEOREM  thm_memberMZOccurrence_eq_canonicalAnchor_unconditional (MemberSensitiveMZCorrespondence.lean:113)
   ▼
RHV5 `memberMZOccurrence`, `memberCanonicalAnchor`, `thm_M9_memberOccurrence_eq_canonicalAnchor`,
`thm_M9_canonicalGrammar_components` (Global/M9Port.lean) — wrappers `:=` + `exact`.
```

Classement : aucune flèche `SUSPECT_SHORTCUT`. Le seul `rfl` est
`thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex` (côté premier, par définition de
l'ancre canonique — ce n'est pas le Seam). Le Seam est le théorème
`thm_memberMZOccurrence_eq_canonicalAnchor_unconditional`.

## Axiomes

Aucune déclaration `axiom` dans RHV3Lean ni RHV5Fresh. `#print axioms` sur
`smoothed_riemann_explicit_formula`, `psiRecoveredFromZeros_eq_psi`,
`thm_M9a_M9b_components_unconditional`, `thm_M9aChannelIdentityOnNaturals_proved`,
`thm_memberMZOccurrence_eq_canonicalAnchor_unconditional`,
`thm_M9_canonicalGrammar_components` : `[propext, Classical.choice, Quot.sound]`.

## Réponses aux six questions

1. `rPsiZeroChannel` : construit depuis `riemannZeta` (logDeriv, somme sur les zéros non
   triviaux) via la formule explicite lissée ; aucun objet premier dans son corps.
2. `fnReconstructGrammar` : construit la primalité par la condition de von Mangoldt
   (`ψ(n) − ψ(n−1) = log n`), le comptage, le rang et les écarts depuis le canal réel ;
   ne retourne pas `fnPrimeAtRank`.
3. `memberMZOccurrence z` ne se réduit **pas** définitionnellement à
   `fnPrimeAtRank (nZeroSourceIndex z)` ; l'égalité est le théorème M9a.
4. `nZeroSourceIndex` : aucune dépendance première.
5. `fnPrimeAtRank`, `nPrimeGap` : aucune dépendance Tour/zéro.
6. `thm_M9_canonicalGrammar_components` : `exact thm_M9a_M9b_components_unconditional`,
   théorème analytique (pas `rfl`).

## Verdict

```
IMPLEMENTATION_SHORTCUT_FOUND = FALSE
NORMATIVE_ZERO_PRIME_SEAMS (source) = 1  (thm_memberMZOccurrence_eq_canonicalAnchor_unconditional
                                          + thm_M9a_M9b_components_unconditional)
```

Observation structurelle (pour R5) : le Seam identifie la **fonction** reconstruite à
l'histoire première ; l'index d'un membre n'y entre que comme argument de `primeAt`.
La contribution d'un zéro individuel au canal est le terme
`nontrivialZeroResidueTerm x ρ` de `smoothedZeroFormula`.

## Outils analytiques disponibles (RHV3Lean, noms)

`Chebyshev.psi`, `rVonMangoldtWeight`, `rChebyshevPsiNat`, `thm_psiJump_eq_vonMangoldt`,
`thm_prime_iff_vonMangoldt_eq_log`, `nPrimeCountingFromJ`, `thm_primeCountingFromJ_eq_primeCounting`,
`thm_edgePrimeRank_eq_primeCountingFromJ`, `nEdgePrimeRank`, `thm_edgeRank_le_iff_lt_primeAtRank`,
`nCellFoundCount`, `thm_cellFoundCount_eq_edgeRankDifference`, `smoothedVonMangoldtSum`,
`smoothedZeroFormula`, `smoothed_riemann_explicit_formula`, `nontrivialZeroResidueTerm`,
`psiRecoveredFromZeros`, `PiMangoldtFromZeros`, `rPsiZeroChannel`, `fnReconstructGrammar`,
`TowerPrimeGapSpan`, `rPrimeGapLogRatio`.
