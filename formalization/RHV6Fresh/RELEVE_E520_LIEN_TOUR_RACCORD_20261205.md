# Relevé E520 : le lien entre la dernière lecture de la Tour du porteur et les trois quantités au raccord (2026-12-05)

Pré-enregistrement : `PREENREGISTREMENT_E520_CE_QUE_LA_LIMITE_DOIT_ALIMENTER_VITESSE_ET_LOCALISATION_20261205.md`, section (L).
Journal : `formalization/RHClosure/logs/E520_journal_BU2.log`. Aucun fichier existant modifié. L'hypothèse de Riemann n'est pas démontrée.
Notations : `K : RHV6Fresh.OffCarrier`, `ρ = zeroPoint (mirrorMember K.zero)`, `p = fnPrimeAtRank (K.n + 1)` (= `meetingScale K.n`, `Bridge/StepL.lean:16`).

## Verdict

**Aucune chaîne dont toutes les hypothèses sont des théorèmes ne relie la dernière lecture de la Tour du porteur à l'une des trois quantités
au raccord `p`.** Pas de `Bridge/StepBU2.lean`. Cause : deux familles d'objets sans pont compilé (section 4). Le type exact du premier lemme
manquant est en section 5 (compilé en fichier d'essai, supprimé).

## 1. Quantité Q1 : écart de corde au raccord (E492)

Égalité exacte, côté premiers seulement (aucune Tour) :
* `Bridge/StepT.lean:19` `chord_gap_mul_primeError_eq` (T1) : `[(b−x)·a·R(a) + (x−a)·b·R(b)]/(b−a) − x·R(x) = Σ_{a<ν<b} λ(ν)·K(ν)/ν − (J/φ(M))`, hypothèses `0<a<x<b≤A` ; théorème.
* `Bridge/StepR.lean:39` `chord_term_eq_tent` (R0) ; `Bridge/StepAC.lean:87` `chord_gap_at_meetings_exact` (AC4), aux trois rencontres consécutives
  `meetingScale n, n+1, n+2` (donc le raccord `p = meetingScale K.n` est le point médian pour `n = K.n − 1`, exige `K.n ≥ 1`). Valeur : `λ(p')/p'·(…) + Σ puissances propres − J/φ`. Théorème, aucune Tour.
* Bornes : `Bridge/StepQ.lean:24` `break_trace_le_chord_gap` (Q1), `StepQ.lean:96` `raccord_obligation`, `StepQ.lean:169` `raccord_obligation_at_meetings` (`∀ᶠ n`, donc rien au rang fixé `K.n`),
  `Bridge/StepAB.lean:44` `chord_gap_bracket_at_meetings` (`∀ᶠ n`).

Côté Tour, seul énoncé explicite lié à cette quantité : `Bridge/StepAD.lean:25` `tower_chord_share_norm_le` (AD1) et `StepAD.lean:44` `tower_pair_chord_share_norm_le` (AD2).
Texte de AD2 : `‖chordShare ρ a p b‖ + ‖chordShare (1 - (starRingEnd ℂ) ρ) a p b‖ ≤ ‖ρ‖ * ‖ρ - 1‖ * ((a ^ (ρ.re - 1) + a ^ (-ρ.re)) * chordJ a p b)`.
Hypothèses : `0 ≤ ρ.re ≤ 1`, `0<a<p<b` : théorème, aucune hypothèse en plus.
Verdict : explicite en `(ρ, a, p, b)`, taille donnée, **mais** (i) c'est une majoration de la norme de `t^ρ` contre une tente, pas de la somme `primeError` ;
(ii) aucun énoncé ne dit que `chordShare ρ` est une part de `chordGapR` : c'est le lemme L1 d'E492 (formule explicite en tente, non compilé, `RESULTATS_E492_*` §3) ;
(iii) pas de signe. Verdict : ne relie pas la Tour à Q1.

## 2. Quantité Q2 : valeur au raccord (E495)

* `Bridge/StepAA.lean:92` `junction_two_scale_exact` (AA4) : égalité exacte, valeurs `ρ_x + W_x` aux trois points, hypothèses `0<ε/6`, `ε<1/100`, `x₀ ≤ a < x < b ≤ A` ; théorème, mais dépend de la preuve externe
  (`exists_data`, `remainder_eq`, `star_inequality`, `isPolar_primeError`, voir E495 « Dépendances »). Aucun contenu de Tour (E495 : « La structure de la Tour n'entre dans aucune égalité ni inégalité »).
* `Bridge/StepAF.lean:109` `ceiling_at_offCarrier_junction` : `∃ C>0, ∀ K, primeError … p ≤ C·p^(8ε+1/2−1)` : majoration, `∃ C` non explicite, dépend de (⋆) externe.
* Majorations indépendantes, `∃ C` : `Bridge/StepBS1.lean:159` `bs1_local_ceiling_at_offCarrier_junction` (`≤ C(1+log p)`), `StepBS2.lean:786` `bs2_local_ceiling_at_offCarrier_junction` (`≤ C`),
  `StepBS3.lean:815` `primeError_one_bounded_at_offCarrier_junction` (`M=1`), `StepBT4.lean:735` `bt4_offCarrier_primeError_small`. Théorèmes (sans (⋆)), indépendants de la Tour : la constante ne dépend pas de `(β,T)`.
* Plancher : `Bridge/StepAA.lean` `primeError_floor` (AA1, `R ≥ −log x/φ − c`). Aucun plancher lié à la Tour.
Verdict : côté supérieur, des majorations ; côté inférieur, rien venant de la Tour ; le plancher de `R` au point médian reste le « chaînon manquant » d'E495.

## 3. Quantité Q3 : pente sortante (E500)

* `Bridge/StepAN.lean:60` `outgoing_slope_signed_inequality` (AN3) : `C·x^θ − C₀·p^θ < (1 − p/x)·(lambdaSum d M 1 p − 1/φ(M))`. Hypothèses : `0<p≤x`, `λ(ν)=0` pour `p<ν≤x`, `R(p) ≤ C₀p^θ`, `C x^θ < R(x)`.
  Les hypothèses sont des hypothèses de la forme (non des théorèmes pour un porteur) ; `p` y est le dernier point de poids ≤ `x`, pas le raccord.
* `Bridge/StepAN.lean:130` `excess_witness_junction_package` et `Bridge/StepAP.lean:15` `offCarrier_excess_carried_by_last_weight_point` : théorèmes pour tout `K`, le `p` fourni est un point de poids
  `IsPrimePow p ∧ (p : ZMod 18480) = 1 ∧ lambdaClass … p ≠ 0` situé en aval, non relié à `fnPrimeAtRank (K.n+1)`. E500 le dit : « Ce n'est ni le premier partagé du porteur, ni un raccord relié à sa Tour par un lemme compilé ».
* `Bridge/StepAQ.lean:142` `offCarrier_contradiction_at_meeting_scale` (AQ5) : disjonction « branche a : le raccord `fnPrimeAtRank (K.n+1)` est dernier point de poids / branche b : un `p` en aval ». Théorème, mais `∃ x` (échelle de collision) non localisé, et la branche a n'est pas établie.
Verdict : pas de signe ni de taille en `(β,T,p)`. Le lemme de transport manquant déjà nommé par E500 : `lambdaClass d 18480 (fnPrimeAtRank (K.n+1)) ≠ 0` (non compilé).

## 4. Ponts entre les deux familles d'objets

Famille S (somme du plafond, paquet GRH) : `primeError d M x`, `lambdaClass d M ν = Λ(ν)·1[ν≡1 mod M]·(1 − χ_K(ν))`, noyau en rampe `(x/ν − 1)⁺`, `lambdaSum`.
Famille T (Tours, RHV6Fresh) : `contactRealValue β T k` (`Terminal/ContactRealValue.lean:49`, fonction de `(β,T,k)` seulement), `lastContactBefore`/`cellFraction` (`MeetingContactReading.lean:77,81`), `rawDemand x = ψ(x) − x`
(`CollectiveGapRecomposition.lean:59`, poids `Λ` sur tous les premiers, noyau en marche), `smoothedRemainder` (`ArithmeticReading.lean:457`), `nontrivialZeroResidueTerm`, `othersSum`.

Vérifié : `grep primeError|lambdaClass|lambdaSum` dans `RHV6Fresh/RHV6Fresh` : aucun résultat. Aucun fichier de `RHClosure/Bridge` ne contient à la fois ces trois noms et `rawDemand|smoothedRemainder|psiRemainder|othersSum|residueTerm|memberIndex`
(seuls `StepBS1/BS2/BS3/BT2` partagent `vonMangoldt`/`Chebyshev.psi` avec la famille T, pour des bornes de Mertens et `ψ~x`, sans Tour). E492 le dit : « La somme de Zeta24 (`rawDemand = ψ(x) − x`) a le poids `Λ` sur tous les premiers et un noyau en marche : ce n'est pas la même somme. »

Ponts trouvés :
1. **Par le zéro seul** : `Bridge/StepD.lean:50` `OffCarrier_mirror_zero` (le miroir est un zéro de `ζ`, `1/2 < Re < 1`) puis `StepD.lean:42` `entireL_zero_of_zeta_zero` (zéro de `entireL` au niveau 18480), puis Landau (`StepAG.lean:97` `offCarrier_forces_excess_beyond_junction`, `StepBG`) : dépassement `C·x^(β'−1) < primeError d 18480 x` à `x` arbitrairement grands. Le pont passe par la position radiale de `ρ`, jamais par une valeur de contact, une amplitude ou le raccord `p`.
2. **Tour ↔ somme `ψ` côté T** : `GeneratedFrequency.lean:897` `imposed_contribution_eq` (terme du miroir = `smoothedRemainder − othersSum`) ; `Bridge/StepN.lean:51` `mirror_term_norm_at_sharedPrime` : `‖terme(p)‖ = mirrorWeight·p^(1/2+radialShift)` ; `StepN.lean:78` `others_at_sharedPrime_under_ceiling` (minoration de `‖othersSum‖ ≥ w·p^(1/2+δ) − K·p^(1/2+δ/2)`, appelle `riemannHypothesis` externe par `own_ceiling`, d'après l'en-tête de `StepN.lean`). Tout est dans la famille T (somme `ψ` lissée), pas dans `primeError`.
3. **Tour explicite en `(β,T,p)`** : `PairBreakAtPrime.lean:33` `break_amplitude_exact` : `|contactRealValue β T (lastContactBefore β T x)| = x^β·exp(−β π cellFraction β T x/T)/‖⟨β,T⟩‖` ; `PairBreakAtPrime.lean:81` `pair_break_product` ; `PairMeetingImposition.lean:195` `pair_value_sum_ge` (`|v| − |v*| ≤ |v + v*|`, théorème pour tout `β∈(0,1)`) ; `PairMeetingImposition.lean:216` `pair_value_no_cancellation` (`∀ᶠ x`, donc asymptotique). Ces énoncés sont une lecture exacte, avec signe et taille en `(β,T,p)`, mais sur `contactRealValue`, objet défini sans somme sur les premiers. `GapSlopeByContacts.lean:61` `rawDemand_variation` et `BreakMechanismOnLine.lean:169` `rawDemand_prime_from_contact` relient contacts et `rawDemand` (famille T), pas `primeError`.
Aucun théorème ne met `contactRealValue` (ou `smoothedRemainder`) et `primeError` (ou `lambdaClass`) dans un même énoncé.

## 5. Premier lemme manquant, type exact

Le raccord est le point médian de `a = fnPrimeAtRank K.n`, `b = fnPrimeAtRank (K.n+2)` (voisins). Défini avec `chordShare` (`StepAD.lean:17`). Compilé en fichier d'essai
`Bridge/Scratch_BU2_1.lean` (`lake env lean`, sans erreur, sans `sorry`), puis supprimé (copie dans le répertoire d'essai de session).
Cette formulation est la mienne (elle n'est pas dans l'historique) ; elle réunit L1 d'E492 pour la paire du porteur et la borne du reste.

```lean
noncomputable def chordGapR (d : Nat.Primes) (M : ℕ) [NeZero M] (a p b : ℝ) : ℝ :=
  ((b - p) * (a * primeError d M a) + (p - a) * (b * primeError d M b)) / (b - a) - p * primeError d M p

noncomputable def pairChordTerm (ρ : ℂ) (m : ℝ) (M : ℕ) (a p b : ℝ) : ℝ :=
  (((m / (Nat.totient M : ℝ) : ℝ) : ℂ) / (ρ * (1 - ρ)) * chordShare ρ a p b +
    ((m / (Nat.totient M : ℝ) : ℝ) : ℂ) / ((1 - (starRingEnd ℂ) ρ) * (1 - (1 - (starRingEnd ℂ) ρ))) *
      chordShare (1 - (starRingEnd ℂ) ρ) a p b).re

def JunctionPairDominates (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧ ∃ m : ℝ, 1 ≤ m ∧ ∃ θ : ℝ, θ < 1 ∧
    |chordGapR d (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)
      - pairChordTerm (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)) m (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)| ≤
    θ * |pairChordTerm (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)) m (18480 * 1)
        ((fnPrimeAtRank K.n : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ((fnPrimeAtRank (K.n + 2) : ℕ) : ℝ)|
```

Lecture : à un `d` de la classe, l'écart de corde de `x·R(x)` au raccord est, à un facteur `θ < 1` près, la part de la paire `(ρ, 1−ρ̄)` de multiplicité `m` (formule de S1 d'E492 : le terme de `ρ` a pour écart de corde `m/(φ·ρ(1−ρ)) · chordShare ρ a p b`). Cette part est explicite en `(β, T, p, a, b)` (`chordShare` est une puissance complexe `t^ρ`).
Elle contient L1 (représentation en zéros de la somme en tente, E492 §3 ; L1', E493) et une borne sur la somme des autres zéros, que E496 constate : « aucun énoncé compilé ne borne la somme des autres termes au raccord ». Elle n'est pas posée comme hypothèse. Un énoncé de cette forme est de type « équivalent à RH » au sens de la doctrine : nommé, non supposé.
Il resterait ensuite (second lemme) un signe de `pairChordTerm` (phase de `ρ`) contre la minoration `Q1 ≥ −J/φ` (AC4/R2', `StepR`) ou la majoration d'AB1 : AD2 donne la taille de la part, pas son signe.

## 6. Les 3 à 5 énoncés historiques les plus proches

1. `Bridge/StepAD.lean:44` `tower_pair_chord_share_norm_le` (AD2) : part de la paire dans l'écart de corde, majorée, explicite en `(ρ,a,p,b)`.
2. `Bridge/StepAC.lean:87` `chord_gap_at_meetings_exact` (AC4) : valeur exacte de l'écart de corde au raccord, sans Tour.
3. `Bridge/StepAA.lean:92` `junction_two_scale_exact` (AA4) : valeur au raccord en deux échelles, sans Tour ; dépend de l'externe.
4. `Bridge/StepAN.lean:130` `excess_witness_junction_package` / `StepAP.lean:15` : pente sortante au dernier point de poids, non localisé au raccord.
5. `RHV6Fresh/RHV6Fresh/Terminal/PairBreakAtPrime.lean:33` `break_amplitude_exact` : amplitude de cassure explicite en `(β,T,x)`, sur `contactRealValue`, non liée à `primeError`.

## 7. Ce qui n'a pas été lu

Résultats : `RESULTATS_E445..E456` n'existent pas sous ce nom (résultats dans `experiments/E445_*/RESULTS.md` etc.) ; lus seulement les modules Lean `PairBreakAtPrime`, `PairMeetingImposition`, et les en-têtes de `BreakMechanismOnLine`, `MeetingCellSigns`, `GapSlopeByContacts`, `MeetingRegimeFinite` ; non lus : `experiments/E445..E456`, `E476`, `E477` (`RESULTS.md`), `TentBreakObligation.lean`, `PairWordInversion.lean`, `MeetingPriceTheorem.lean`, `PairBreakOfZero.lean` (corps).
Lus en entier : `RESULTATS_E491`, `E492`, `E495`, `E496`, `E500`. Lus en tête seulement (3500 premiers caractères ou titres) : `E478`, `E480`–`E489`, `E493`, `E494`, `E497`–`E499`, `E501`–`E509` (en particulier `E498`, `E501`, `E502`–`E504` n'ont pas été lus en détail : une relation Tour/raccord dans leur corps n'est pas exclue ; les titres n'en annoncent pas).
Modules Lean non lus en entier : `StepAF`, `StepAG` (au-delà du but), `StepBG`, `StepBT1`–`BT5`, `StepE`, `StepF`–`StepJ`, `StepAQ` (au-delà de l'énoncé AQ5), `StepAM`. Les preuves n'ont pas été relues : seuls énoncés et en-têtes. La recherche de ponts est par `grep` sur les noms ; un énoncé qui lierait les deux familles sous d'autres noms d'objets ne serait pas détecté.

## Résultat compilé d'E520 (ajout après vérification du journal final)

`Bridge/StepBU1.lean`, `E520BU1 final EXIT=0 2026-12-05T19:42:36+00:00`, 0 erreur, axiomes standards :
`offCarrier_rank_unique`, `junction_prime_unique` (0 théorème externe), `excess_and_zero_limit_coexist`,
`CeilingAtExponent` (définition, non démontrée, non admise), `no_offCarrier_of_ceilingAtExponent`
(50 théorèmes externes, hérités de la fermeture de `StepBG`).
Verdict E520 : la limite d'E519 n'alimente ni le critère (vitesse en puissance exigée) ni le raccord (point fixé) ;
aucun pont compilé entre objets de Tour et somme du plafond ; premier lemme manquant de la voie locale :
`JunctionPairDominates` (§5), puis le signe de la part de la paire.
