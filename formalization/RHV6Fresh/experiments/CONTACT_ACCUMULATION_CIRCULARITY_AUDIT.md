# Audit de non-circularité — accumulation par contacts (E414–E419, modules A–E + chaîne), 2026-11-03

## 1. Graphe des dépendances Lean (imports réels, modules isolés, non ajoutés à `RHV6Fresh.lean`)

```
TowerWinding (corpus) ──► ContactValueGeometry (A)
HeightPacket (corpus) ──┐
ContactValueGeometry ───┴► CollectiveContactAccumulation (B)
RawSpectralChannel (E406–E411, corpus) ──┐
CollectiveContactAccumulation ───────────┴► ContactSpectralLimit (C)
ContactSpectralLimit ──► RawEventReconstruction (D) ──► PrimeGapReconstruction (E) ──► ContactAccumulationChain
```
Dépendances mathématiques externes (rhv3_lean, compilées) : `nontrivial_zero_residue_series_summable` (convergence absolue
du canal intégré), `smoothedZeroPrimitive_nat_difference` (formule explicite lissée : `ψ₁(N+1) − ψ₁(N) = ψ(N)`),
`smoothedZeroFormula_sub_background`, `zetaZeroMultiplicity_conj`, `isNontrivialZetaZero_conj_iff`,
`thm_weightFromPsi_chebyshev` (`ψ(n) − ψ(n−1) = Λ(n)`), `riemannHypothesis_of_psiRemainder_at_events` (E405),
`off_member_forces_raw_excess_at_event` (E405). Mathlib : `vonMangoldt_apply`, `vonMangoldt_eq_zero_iff`,
`vonMangoldt_apply_prime`, `Nat.prime_def_minFac`, `Nat.nth_strictMono`, `Complex.cpow_conj`, `Real.cos_arctan`, …

## 2. Questions de l'audit (§22 de la mission), réponses vérifiées

| Question | Réponse | Preuve |
|---|---|---|
| La reconstruction utilise-t-elle les premiers à reconstruire ? | NON dans les définitions. `spectralPrimitive`, `reconstructedPsi`, `reconstructedVonMangoldt`, `reconstructedPrimeEvent`, `ReconstructedPrimeAbove`, `reconstructedPrimeAtRank`, `reconstructedPrimeGap` ne mentionnent ni `Chebyshev.psi`, ni `Λ`, ni `Nat.Prime` (vérifié par grep : seules `PrimeAbove`, `primeAtRankAbove`, `actualPrimeGap` — objets de VALIDATION — les mentionnent). Numériquement : `sieve_lambda` n'est appelé qu'après le calcul de Λ̂ (sections marquées VALIDATION). | grep des `def` ; scripts E415/E416 |
| Une formule d'inversion suppose-t-elle la position des cassures ? | NON. L'inversion est la seconde différence de la primitive spectrale aux entiers consécutifs (`reconstructedVonMangoldt`), appliquée à TOUS les entiers de la fenêtre. | D |
| Un seuil exploite-t-il la validation ? | NON. La règle E416 (valeur admissible la plus proche parmi {0, log n, log n/k pour n = mᵏ}) est fixée avant exécution, sans paramètre ; le test de puissance exacte porte sur n, pas sur les premiers. | PROTOCOL E416 |
| Une fonction « spectrale » contient-elle ψ ? | NON. `spectralPrimitive x = backgroundPrimitive x + zeroChannelPrimitive x` (fond compilé + canal des zéros). L'égalité à ψ est un THÉORÈME (`reconstructedPsi_eq_psi`), pas une définition. | D |
| Les données des zéros sont-elles complètes sans justification ? | Les théorèmes Lean portent sur TOUS les zéros non triviaux (type `ExplicitIndex`), sans liste. Numériquement, les 2 001 052 hauteurs d'Odlyzko sont une troncature déclarée (γ ≤ 1 132 490,66) ; aucune complétude n'est supposée : E417 mesure l'effet de la troncature. | C, E417 |
| Les hauteurs connues sont-elles supposées représenter tous les zéros SUR LA LIGNE ? | Hypothèse de DONNÉES, déclarée dans chaque README (β = ½ posé pour le jumeau numérique). Les théorèmes Lean ne la posent pas : `ExplicitIndex` porte `Re ρ` quelconque. E418 mesure explicitement l'écart hors ligne (scénario synthétique). | READMEs |
| Une borne de reste dépend-elle déjà de RH ? | La seule borne (prémisse de `riemannHypothesis_of_contact_accumulation_bound`) est ÉQUIVALENTE à RH et n'est JAMAIS posée : elle reste une hypothèse explicite du théorème conditionnel. `norm_cellCorrection_le`, `trivialZeroSum_norm_le` (corpus) sont inconditionnelles. | Chaîne |
| Un théorème de reconstruction est-il une reformulation de la formule explicite ? | OUI, et c'est dit : `reconstructedPsi_eq_psi` EST la formule explicite lissée (`smoothedZeroPrimitive_nat_difference`) lue sur un objet défini côté spectral ; `contact_accumulation_eq_endpoint_difference` est un télescopage. Aucun de ces théorèmes n'est présenté comme une preuve de RH. | A, D, §19 |

## 3. Statut des flèches (§2 de la mission)

| Flèche | Définition | Lean | Statut |
|---|---|---|---|
| Zéros → Tours | `towerValue ρ x = x^ρ/ρ`, `integratedTower` | A | identité algébrique |
| Tours → Contacts | `contactAt β T k` (= `windingContact`) ; `contact_is_axis_passage` | A | théorème (Im = 0 aux contacts) |
| Contacts → Intervalles | `contactInterval`, `contact_interval_positive`, `contactAt_ratio`, `contactAt_log_step` | A | théorèmes |
| Intervalles → Contributions signées | `contactVariation` (valeur complexe) | A | définition |
| Contributions → Accumulation collective | `accumulationFrom`, `collectiveAccumulation`, `finite_contact_accumulation_eq_spectral_difference`, `_real` | A, B | identité algébrique (télescopage) |
| Accumulation finie → somme infinie | canal intégré : `integrated_accumulation_limit` (inconditionnel) ; canal brut : `RawExplicitFormulaAt` (prémisse isolée, non compilée) | C | théorème analytique / hypothèse ouverte |
| Somme → cassures arithmétiques | `reconstructedPsi_eq_psi`, `reconstructedVonMangoldt_eq` | D | théorème analytique (formule explicite lissée) |
| Cassures → événements premiers | `vonMangoldt_eq_log_iff`, `reconstructedPrimeEvent_iff` | D | théorème arithmétique |
| Événements → écarts | `reconstructedPrimeGap_eq_actualGap`, `contact_accumulation_reconstructs_prime_gaps` | E | théorème |
| Écarts → position radiale (exclusion OFF) | `riemannHypothesis_of_contact_accumulation_bound` (prémisse ⟺ RH), `off_member_forces_contact_excess` | Chaîne | CONDITIONNEL ; non obtenu |
