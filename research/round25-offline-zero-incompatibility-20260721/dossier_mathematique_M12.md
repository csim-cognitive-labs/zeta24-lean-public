# Tour 25 — Dossier mathématique obligatoire (I.3 / M.10 / M.12)

`MAIN_SHA = 177722356eeff73aa961db15196f50bad2f70628`

Ce dossier précède tout code Lean, conformément à M.12. Il a été construit par
inspection directe du dépôt (`formalization/rh_gap_criterion/RhGapCriterion/*.lean`),
pas depuis la mémoire du programme. Toutes les signatures citées ci-dessous ont été
vérifiées au fichier:ligne indiqué.

## 0. Actifs prouvés du Tour 25 (M.10, items 1–10) — état vérifié

| # | Actif exigé | Nom Lean réel | Fichier:ligne | État |
|---|---|---|---|---|
| 1 | pont zéros–π–positions–gaps (Tour 23) | `round23_zero_prime_gap_reconstruction` | `Round23TerminalClosure.lean:12` | prouvé, 0 sorry (M.32) |
| 2 | égalité méta-pattern (Tour 24) | `zero_reconstructed_complete_metapattern_eq` | `ZeroReconstructedMetaPattern.lean:570` | prouvé, 0 sorry (M.34/M.35) |
| 3 | `transformation_conditioned_increment_decomposition` (Tour 19) | idem | `TransformDecomposition.lean:129` | prouvé |
| 4 | `energy_kernel_class_partition` (Tour 19) | idem | `TransformDecomposition.lean:177` | prouvé |
| 5 | `recentering_preserves_total_mode` (Tour 20) | idem | `TiltDriftLaw.lean:188` | prouvé (identité `ring`) |
| 6 | obstruction + effondrement (Tour 21) | `circulation_obstruction_quantized_complete_state`, `circulation_obstruction_decade_cells`, `witness_increments_differ` | `CompleteStateCirculation.lean` | prouvé, 23 théorèmes, 0 sorry |
| 7 | `windowed_mode_scale_intertwining` (Tour 22) | idem | `PrimeZeroIntertwining.lean:115` | prouvé |
| 8 | `zeroMode_norm` (Tour 22) | idem | `PrimeZeroIntertwining.lean:144` | prouvé |
| 9 | `classed_path_sum_partition` / `_translation_commute` (Tour 22) | idem | `PrimeZeroIntertwining.lean:254,270` | prouvé |
| 10 | contraction (Round 14) | `contractive_energy_recurrence` | `ScaleDifference.lean:36` | prouvé |

Anchor supplémentaire nécessaire et déjà disponible (non listé explicitement en M.10
mais indispensable à 25-B) :

- **formule explicite lissée avec terme individuel de zéro** :
  `smoothed_riemann_explicit_formula` (`ZetaSmoothedExplicitFormulaP4_6.lean:216`),
  gate `ROUND23B_ITERATIONP3_SMOOTHED_EXPLICIT_FORMULA_PROVED = true`,
  `ROUND23B_ITERATIONP4_ZERO_SUM_CONVERGENCE_PROVED = true` (M.29). Le terme
  individuel est `nontrivialZeroResidueTerm x ρ = -(mult ρ : ℂ) * Perron.f x ρ`
  (`ZetaNontrivialZeroResidueSeriesP4_5.lean:20`).
- **prédicat de zéro non trivial** : le contrat M.10 écrit `IsNontrivialZero ζ ρ`.
  Le nom réel dans le dépôt est `IsNontrivialZetaZero ρ :=
  riemannZeta ρ = 0 ∧ ¬IsTrivialZetaZero ρ ∧ ρ ≠ 1` (`ZetaZeroMultiplicity.lean:33`),
  strictement la même conjonction que `IsNontrivialZeroOf riemannZeta ρ`
  (`PrimeDeterminesZetaAndZeros.lean:43`) spécialisée à `F = riemannZeta`. Table de
  correspondance (M.13, renommage documenté, force conservée) :
  `IsNontrivialZero ζ ρ ↔ IsNontrivialZetaZero ρ` avec `ζ = riemannZeta` fixé.

**Contenu exact de l'obstruction du Tour 21 (item 6)** — ce que Round 25 n'a PAS le
droit de faire : construire un couple potentiel–reste (ou toute quantité isolante)
déterminé UNIQUEMENT par le profil quantifié fini `(état mod 6, gap, gap précédent,
cellule de densité)`. La preuve : les témoins `n=10` et `n=17` partagent ce profil
exactement (`witness_profiles_equal_10_17`) mais `ΔT₁₀ = 6-log 31 ≠ 6-log 61 = ΔT₁₇`
(`witness_increments_differ`). Toute quantité coercive proposée en 25-G doit donc
dépendre de plus que ce profil fini — elle doit porter l'information exacte, non
quantifiée, du zéro `ρ` lui-même.

## 1. Orbite complète de ρ (25-A)

Pour `ρ = β + iγ`, `β > 1/2`, `hzero : IsNontrivialZetaZero ρ` :

- conjugaison : `riemannZeta (conj ρ) = 0` (via `riemannZeta` à coefficients réels,
  `Complex.conj_eq_iff_im`/`map_conj` sur la série de Dirichlet — lemme standard
  Mathlib, aucun nouvel axiome) ⇒ `conj ρ` est aussi un zéro non trivial ;
- équation fonctionnelle : `riemannZeta (1 - ρ) = 0` n'est **pas** utilisée ici — la
  réflexion `ρ ↦ 1-ρ` mélangerait `β>1/2` avec `1-β<1/2`, ce qui est exactement le fait
  à réfuter, pas une prémisse. L'orbite pertinente pour 25-A est donc seulement
  `{ρ, conj ρ}`, tous deux de partie réelle `β`, plus leurs multiplicités
  `zetaZeroMultiplicity` (déjà formalisées, `ZetaZeroMultiplicity.lean`).
- multiplicité : `mult ρ = mult (conj ρ) ≥ 1` (ordre du zéro invariant par conjugaison,
  standard).

Ceci est un théorème de transport straightforward, sans obligation nouvelle.

## 2. Contribution individuelle exacte à la formule explicite (25-B)

Par `smoothed_riemann_explicit_formula` (`ZetaSmoothedExplicitFormulaP4_6.lean:216`),
le terme de `ρ` dans la somme `∑' ρ, nontrivialZeroResidueTerm x ρ` est
`-(mult ρ : ℂ) * Perron.f x ρ`. Sa norme est calculable exactement via `zeroMode_norm`
(`PrimeZeroIntertwining.lean:144`) une fois `Perron.f x ρ` réécrit sous la forme
`zeroMode ρ A` pour l'amplitude `A` adéquate (`A` dépend de `mult ρ` et de la
normalisation du noyau de Perron — **point de vérification Lean, pas point ouvert
mathématiquement** : `Perron.f` est déjà défini et compilé dans `PerronPort`).

## 3. Non-annulation de l'amplitude (25-B, suite)

`A ≠ 0` ⟺ `mult ρ ≠ 0`, qui tient par définition (`mult ρ ≥ 1` pour tout zéro non
trivial — c'est la définition même d'être un zéro). **Aucune hypothèse
supplémentaire n'est nécessaire ici** : ce n'est pas le point difficile du Tour 25,
contrairement à ce que I.3 §25-F semble anticiper (`offline_zero_mode_amplitude_ne_zero`
est un corollaire immédiat de `hzero`, pas un théorème analytique profond).

## 4. Propagation par Möbius vers π, positions, gaps, innovation exacte (25-C, 25-D)

Chaîne exacte disponible et déjà prouvée :
`smoothed_riemann_explicit_formula` → `PiWeighted_eq_psi_abel_raw` /
`psi_eq_PiMangoldt_abel_raw` (`ExplicitFormulaBridge.lean:139,167`) →
`round23_zero_prime_gap_reconstruction` (`Round23TerminalClosure.lean:12`) →
`zero_reconstructed_gap_innovation_eq` (`ZeroReconstructedMetaPattern.lean:323`).
Chaque flèche est un théorème d'égalité/transport déjà compilé. La composition ne
soulève pas d'obligation nouvelle : c'est une composition de faits acquis.

## 5. Projection jusqu'au mode total T (25-E)

Par `transformation_conditioned_increment_decomposition`
(`TransformDecomposition.lean:129`) et `classed_path_sum_partition`
(`PrimeZeroIntertwining.lean:254`), l'innovation `a_n = g_n - log p_n` portée par la
contribution du zéro se recompose exactement dans `Tmode b - Tmode a` sur toute
fenêtre `[a,b)`, tous les termes croisés entre classes `{0,2,4}` étant conservés
explicitement par la somme sur `c ∈ {0,2,4}` (aucun terme n'est éliminé — exigence
M.10 « sans élimination de termes croisés »). `recentering_preserves_total_mode`
(`TiltDriftLaw.lean:188`) garantit que ce transport est indépendant de tout choix de
recentrage interne `(dB, dO)` : `T` reste invariant, seuls `B` et `O` bougent.

## 6. Croissance mode par mode (25-F)

Par `zeroMode_norm` (`PrimeZeroIntertwining.lean:144`) :
`‖f_ρ(U)‖ = ‖A‖·exp((β - 1/2)·U)`, avec `A ≠ 0` (§3) et `β > 1/2` (hypothèse `hoff`) :
`‖f_ρ(U)‖ → ∞` exponentiellement en `U`, taux exact `β - 1/2 > 0`. Ceci est un calcul
exact, pas une mesure — conforme à l'exigence 25-F (« la non-annulation de l'amplitude
doit être démontrée par la formule explicite formalisée, jamais supposée ou seulement
mesurée »).

## 7. Le point qui ne se ferme PAS honnêtement (25-G) — obligation exacte restante

Les étapes 1–6 ci-dessus établissent, sans obligation nouvelle, que **le terme
individuel** de `ρ` croît comme `exp((β-1/2)U)` et se transporte, en tant que terme
isolé, jusqu'à une contribution isolée dans `T`. Ceci ne suffit PAS à obtenir
`False` : `T(U)` (ou la fenêtre `W_T(U)`) est une somme sur **tous** les zéros non
triviaux (`∑' ρ, nontrivialZeroResidueTerm x ρ` — somme infinie, seulement
conditionnellement convergente au sens de la limite de fenêtre déjà formalisée dans
`ZetaSmoothedExplicitFormulaP4_6.lean`). Le mode individuel de `ρ` croît, mais rien
dans les actifs 1–6 n'exclut qu'il soit exactement compensé par les contributions des
`ρ' ≠ ρ, conj ρ` restants — c'est précisément le phénomène que le Tour 21 interdit de
« résoudre » par un potentiel fini (§0, item 6), et que les Tours 6, 8, 9, 9A, 10 ont
chacun ré-identifié sous un nom différent (`LEMMA-T-SPECTRAL-RIGIDITY`,
`LEMMA-META-DENSITY-PAIR-CANCELLATION`, obligation `OBL-RH-1`).

**Réduction exacte et nouvelle apportée par ce dossier** (c'est la contribution
propre du Tour 25, pas une reformulation vague) : soit

```
R_ρ(X) := W_T(U) − windowedPairing w c v (zeroMode ρ A) U
```

le reste de fenêtre après soustraction du mode isolé de `ρ` (bien défini via
`windowed_identity_exact`, `PrimeZeroIntertwining.lean` §1, et
`windowed_mode_scale_intertwining`, ligne 115, pour le transport d'échelle du reste).
La contradiction 25-G est **exactement** équivalente à :

```
∃ ε > 0, R_ρ(U) = o(exp((β − 1/2 − ε) U))  uniformément en U → ∞.
```

C'est-à-dire : le reste (tous les autres zéros) doit croître strictement plus
lentement que le mode isolé de `ρ`. C'est une borne de non-cancellation sur une somme
infinie de modes de fréquences/amplitudes distinctes — **exactement** l'objet
`LEMMA-T-SPECTRAL-RIGIDITY` (Round 6/9/9A) et le critère de von Koch–Schoenfeld déjà
identifié comme équivalent à RH dans ce même programme (Théorème B). Cette borne
n'est démontrable ni par calcul fini (interdit M.10), ni par un opérateur spectral
global (interdit, leçon Round 9A), ni par le potentiel quantifié du Tour 21 (interdit
§0 item 6), ni en la passant comme hypothèse déguisée (interdit M.10, I.3).

**Conclusion honnête du dossier : l'obligation mathématique exacte restante avant
25-G est**

```
LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION :
  ∀ ρ hors ligne, le reste de fenêtre R_ρ(U) après soustraction du mode isolé de ρ
  vérifie R_ρ(U) = o(exp((Re ρ − 1/2 − ε) U)) pour un ε > 0, uniformément.
```

Ce lemme est de force RH (il implique, combiné aux étapes 1–6, exactement
`offline_zero_incompatible_with_exact_prime_gap_metapattern`, et il est impliqué par
RH — c'est une nouvelle formulation ligne-par-ligne équivalente à
`LEMMA-T-SPECTRAL-RIGIDITY`, pas un problème différent). Aucune preuve n'en est
donnée ici. Le théorème terminal du Tour 25 ne peut donc pas être démontré
inconditionnellement dans cette mission.

## 8. Ce qui est livré à la place (honnête, borné, non nul)

- Les étapes 25-A à 25-F sont formalisées inconditionnellement (nouveaux contrats
  `offline_zero_orbit_contribution`, `offline_zero_mode_amplitude_ne_zero`,
  `offline_zero_propagates_to_prime_positions`, `offline_zero_propagates_to_gaps`,
  `offline_zero_propagates_to_total_mode`, `offline_zero_forces_exponential_scale_growth`
  — M.10), en composant exactement les actifs du §0.
- Un théorème CONDITIONNEL (paramètre explicite, jamais un axiome caché, suivant le
  précédent établi par `theoremF_RH_from_T_spectral_rigidity` du Tour 22 et
  `RH_from_density_order_scale_rigidity` du Tour 9) :
  `exact_metapattern_excludes_exponential_scale_growth` prenant en hypothèse
  EXPLICITE `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION` et concluant `False`.
- Le théorème terminal inconditionnel
  `offline_zero_incompatible_with_exact_prime_gap_metapattern` **n'est pas prouvé**.
  Porte : `ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN = false`
  (inchangée).

## M.12 — Matrice obligatoire

| Champ | Contenu |
|---|---|
| Théorème terminal | `offline_zero_incompatible_with_exact_prime_gap_metapattern (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (hoff : 1/2 < ρ.re) : False` — **NON PROUVÉ inconditionnellement** |
| Domaine | `ρ : ℂ`, `IsNontrivialZetaZero ρ`, `1/2 < ρ.re` (pas de borne supérieure sur `ρ.re` ni sur `|ρ.im|`) |
| Cas frontières | `ρ.re = 1/2` exclu par `hoff` (strict) ; `ρ` réel impossible (`riemannZeta` n'a pas de zéro réel non trivial, standard) ; `ρ.im = 0` sous-cas de ce qui précède ; multiplicité `mult ρ > 1` couverte par §1 (facteur scalaire, ne change pas le signe de croissance) |
| Hypothèses autorisées | `hzero`, `hoff` ; les 10 actifs du §0 (déjà prouvés, 0 sorry) ; standard Mathlib (`riemannZeta`, `Complex.exp`, conjugaison) |
| Hypothèses interdites | tout potentiel/reste déterminé uniquement par le profil quantifié fini (Tour 21) ; tout opérateur spectral global sur l'ensemble des zéros ; toute borne asymptotique passée en hypothèse cachée équivalente à RH ; toute conjecture de corrélation ; tout calcul fini présenté comme preuve |
| Dépendances | §0, items 1–10 (tous compilés, fichier:ligne cités) + `smoothed_riemann_explicit_formula`, `nontrivialZeroResidueTerm`, `windowed_identity_exact` |
| Convergence | limite de fenêtre `Tendsto ... atTop (𝓝 ...)` déjà établie dans `smoothed_riemann_explicit_formula` pour la somme complète ; AUCUNE convergence absolue terme-à-terme supplémentaire n'est requise ni supposée pour §1–§6 ; §7 requiert une borne uniforme sur le reste, non disponible |
| Bords | terme trivial (`trivialZeroResidueTerm`) et terme spécial (`special`) conservés explicitement dans la formule, non absorbés ; ils n'affectent pas le raisonnement 25-A–25-F (ils sont indépendants de `ρ`) |
| Multiplicités | `mult ρ = mult (conj ρ)`, transportée exactement dans l'amplitude `A` (§2–§3), jamais fixée à 1 |
| Termes croisés | conservés explicitement par la somme sur les classes `{0,2,4}` (§5) et par la définition de `R_ρ` comme reste EXACT (pas approché) de la fenêtre (§7) |
| Test Lean de contrat | `example : True` compilant les 6 déclarations conditionnelles §25-A–F comme `example`, plus `example (h : LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION) : ...) : False` pour le théorème conditionnel — livré dans l'implémentation |
| Porte | `ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN` reste `false` |

## Correspondance dossier papier ↔ Lean (M.10, item 10)

| Étape papier | Déclaration Lean prévue |
|---|---|
| §1 orbite | `offline_zero_orbit_contribution` |
| §2–3 amplitude | `offline_zero_mode_amplitude_ne_zero` |
| §4 positions | `offline_zero_propagates_to_prime_positions` |
| §4 gaps | `offline_zero_propagates_to_gaps` |
| §5 mode T | `offline_zero_propagates_to_total_mode` |
| §6 croissance | `offline_zero_forces_exponential_scale_growth` |
| §7–8 conditionnel | `exact_metapattern_excludes_exponential_scale_growth` (hypothèse explicite `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION`) |
| terminal inconditionnel | `offline_zero_incompatible_with_exact_prime_gap_metapattern` — **non prouvé**, pas de squelette factice |

---

## 2026-07-21 — Continuation M.37 items 2–5 : décomposition orbite/reste et canal `zeroChannel`

`MAIN_SHA (base) = b0027deee7f97250005d37c9921d0bfd16b3f7a7`. Append-only : aucune
section ci-dessus n'est modifiée ou supprimée. Nouveau module Lean :
`formalization/rh_gap_criterion/RhGapCriterion/OfflineZeroOrbitDecomposition.lean`
(+ `...Contract.lean`, `...Audit.lean`), enregistré dans `RhGapCriterion.lean`.
`lake build RhGapCriterion` : succès complet (8742/8742 jobs). Audit d'axiomes :
`[propext, Classical.choice, Quot.sound]` uniquement sur toutes les déclarations
inconditionnelles (voir §2.6 ci-dessous, sortie brute collée). Aucun `sorry`, aucun
`admit`.

### 2.1 Item 2 — décomposition orbite/reste, moitié `Π_𝒵` (résolue, inconditionnelle)

Objet réel utilisé : `smoothed_riemann_explicit_formula`
(`ZetaSmoothedExplicitFormulaP4_6.lean:216`), qui exprime
`smoothedVonMangoldtSum x` (l'objet Λ-linéaire, i.e. `Π_𝒵` au sens de M.37 — voir §2.3
pour la distinction avec `PiMangoldtFromZeros`/`zerosWeightedCount`) comme somme des
termes spéciaux, de la série ENTIÈRE des zéros triviaux, et du **tsum ABSOLUMENT
convergent** `∑' ρ' : {ρ':ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm x ρ'`
— convergence absolue prouvée par `nontrivial_zero_residue_series_summable`
(`ZetaNontrivialZeroResidueSeriesP4_5.lean:102`), pas seulement conditionnelle en
limite de fenêtre.

**Découverte clé** (absente du dossier du 2026-07-20) : parce que cette somme est
ABSOLUMENT sommable — pas seulement une limite de fenêtre conditionnellement
convergente — Mathlib fournit directement l'outil exact requis :
`Summable.sum_add_tsum_subtype_compl : Summable f → ∀ (s : Finset β),
∑ x ∈ s, f x + ∑' x : {x // x ∉ s}, f x = ∑' x, f x`
(`to_additive` de `Multipliable.prod_mul_tprod_subtype_compl`,
`Mathlib/Topology/Algebra/InfiniteSum/Group.lean:315`). Avec
`s := offlineZeroOrbitFinset hzero := {⟨ρ,hzero⟩, ⟨conj ρ, ...⟩}` (au plus deux points,
dédoublonnage automatique du `Finset` si `ρ = conj ρ`), ceci donne EXACTEMENT et
INCONDITIONNELLEMENT :

```lean
theorem offline_zero_orbit_rest_tsum_decomposition
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    (∑' ρ' : {ρ' : ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm x ρ')
      =
    (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
      +
    (∑' ρ' : { ρ' // ρ' ∉ offlineZeroOrbitFinset hzero },
        nontrivialZeroResidueTerm x (ρ' : _))
```

(`OfflineZeroOrbitDecomposition.lean:81`). Puis, propagé à travers
`smoothed_riemann_explicit_formula` par un simple `ring` (regroupement algébrique
d'une égalité déjà prouvée entre sommes absolument convergentes — AUCUN terme n'est
tronqué ni approché) :

```lean
theorem offline_zero_Pi_orbit_rest_decomposition
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    smoothedVonMangoldtSum x
      = (spécial + série triviale entière)
        + (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
        + (∑' ρ' : {ρ' // ρ' ∉ offlineZeroOrbitFinset hzero}, nontrivialZeroResidueTerm x (ρ' : _))
```

(`OfflineZeroOrbitDecomposition.lean:106`). Ceci EST `Π_𝒵 = Π_{ρ-orbit} + Π_{rest}`,
avec la partie triviale/spéciale, indépendante de `ρ`, explicitement conservée à part
(comme en 25-A–F).

**Auto-vérification (anti-vacuité) :** remplacer `ρ` par un zéro non trivial `ρ''`
distinct change `offlineZeroOrbitFinset` (Finset différent), donc change la valeur des
DEUX membres de l'égalité (le terme extrait de la somme change) — l'énoncé n'est donc
pas une identité indépendante de `ρ` déguisée ; c'est un vrai découpage `ρ`-dépendant,
rendu possible par la convergence absolue (pas de perte de bord, pas d'hypothèse
supplémentaire).

### 2.2 Item 2 — décomposition orbite/reste, moitié `π_𝒵` (Möbius) : PARTIELLEMENT
résolue, obligation exacte localisée

Round 23 a déjà prouvé (avant cette session) l'inversion de Möbius complète :
`zerosPrimeCountReal x := ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
(μ(m)/m) · zerosWeightedCount(x^{1/m})`, et
`zerosPrimeCountReal_eq_piReal : zerosPrimeCountReal x = piReal x`
(`ZeroPrimeTerminalReconstruction.lean:140,161`). Point capital découvert cette
session : **c'est une somme FINIE** (`Finset.Icc 1 (canonicalPiCutoff x)`, pas une
série infinie) — donc, contrairement à la crainte initiale de M.37 §3 (« rupture de
convergence conditionnelle en séparant un nombre fini de termes »), AUCUNE perte de
convergence ne PEUT survenir à cette étape : c'est une distributivité finie pure.
Théorème inconditionnel livré :

```lean
theorem zerosPrimeCountReal_orbit_rest_of_weighted_split
    {x : ℝ} (orbitPart restPart : ℝ → ℝ)
    (hsplit : ∀ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      zerosWeightedCount (x ^ (1/(m:ℝ))) = orbitPart (x^(1/(m:ℝ))) + restPart (x^(1/(m:ℝ)))) :
    zerosPrimeCountReal x =
      (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), (μ(m)/m) * orbitPart (x^(1/(m:ℝ))))
      + (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), (μ(m)/m) * restPart (x^(1/(m:ℝ))))
```

(`OfflineZeroOrbitDecomposition.lean:180`, preuve : `Finset.sum_add_distrib` +
`Finset.sum_congr`, 5 lignes). Ceci localise EXACTEMENT ce qui manque : `hsplit`, un
découpage orbite/reste de `zerosWeightedCount = PiMangoldtFromZeros` (pas de
`smoothedVonMangoldtSum`) À CHAQUE échelle `x^{1/m}`. Or `PiMangoldtFromZeros`
(`ZetaSmoothedUnsmoothingP5.lean:139-144`) n'est PAS directement le tsum de §2.1 : elle
en est une transformée par sommation d'Abel —
`(log x)⁻¹·ψ_recovered(x).re − ∫_2^x (-t⁻¹/log²t)·ψ_recovered(t).re dt` — elle-même
LINÉAIRE en `ψ_recovered` (différence, produit scalaire, intégrale sont tous des
opérateurs linéaires), donc le découpage §2.1 se propagerait EN PRINCIPE, à condition
de disposer d'un résultat d'intégrabilité-en-`t` de la partie « reste » — un fait de
routine (type convergence dominée) **absent de ce dépôt**, et explicitement **pas** de
force RH (contrairement à l'obligation de l'item 5, voir §2.5). C'est la localisation
exacte demandée par M.37 (« son échec doit être localisé exactement ») : la moitié
Möbius de l'item 2 n'échoue PAS par manque de linéarité ou de convergence — elle
échoue par l'absence d'un lemme d'intégrabilité qui reste à écrire, distinct de et
plus facile que l'obstruction RH-équivalente de l'item 5.

### 2.3 Item 3 — non-linéarité positions/gaps : option **(B)** choisie et construite

`π ↦ p_n ↦ g_n` passe par `posOfCount c n := sInf {m : ℕ | c m = n+1}`
(`ZeroPrimeReconstruction.lean:63`) — un infimum sur un ensemble de niveau, **PAS** une
fonctionnelle linéaire de `c`. Round 25 choisit donc l'option (B) de M.37 §4 : un canal
`T` construit DIRECTEMENT comme somme sur les zéros, jamais via `p_n`/`g_n`.

```lean
noncomputable def zeroChannel (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    (∑' ρ' : {ρ' : ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm (Real.exp U) ρ')
```

(`OfflineZeroOrbitDecomposition.lean:215`) — exactement le tsum de §2.1, rééchelonné
comme en 25-B. C'est un objet analytique LINÉAIRE en la série des zéros par
construction ; il évite intégralement l'extraction non linéaire.

### 2.4 Item 4 — 25-E réel : `hdecomp` PROUVÉ pour un témoin concret (pas supposé)

```lean
noncomputable def zeroChannelRemainder (ρ : ℂ) (U : ℝ) : ℂ :=
  zeroChannel U - zeroMode ρ (offlineZeroAmplitude ρ) U

theorem offline_zero_channel_decomposition (ρ : ℂ) (U : ℝ) :
    zeroChannel U = zeroMode ρ (offlineZeroAmplitude ρ) U + zeroChannelRemainder ρ U
```

(`OfflineZeroOrbitDecomposition.lean:224,236`). La signature mentionne explicitement
`ρ`, `offlineZeroAmplitude ρ`, `zeroMode ρ (offlineZeroAmplitude ρ)`, et le canal `T`
analogue `zeroChannel` — exigence M.37 §5. **Honnêteté sur la nature de ce pas** :
`offline_zero_channel_decomposition` est, comme `windowed_identity_exact` du Tour 22,
tautologique par construction de `zeroChannelRemainder` (un `ring` suffit) — elle vaut
pour n'importe quel `ρ : ℂ`, zéro ou non. Le contenu mathématique réel n'est PAS dans
cette égalité : il est dans le fait que `WT`/`R` ne sont plus des paramètres LIBRES
mais des objets analytiques CONCRETS, ce qui permet d'instancier le théorème
conditionnel 25-G existant SANS supposer `hdecomp` :

```lean
theorem offline_zero_channel_incompatible_conditional
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1/2 < ρ.re)
    (hWT : Subexponential (fun U => ‖zeroChannel U‖))
    (hnoncancel : WindowRemainderNonCancellation (zeroChannelRemainder ρ) ρ.re) :
    False
```

(`OfflineZeroOrbitDecomposition.lean:263`) — `hzero`/`hoff` sont ici RÉELLEMENT
utilisés (via l'appel interne à `offline_zero_mode_amplitude_ne_zero hzero hoff` dans
`exact_metapattern_excludes_exponential_scale_growth`) : retirer `hzero`/`hoff` ferait
échouer la compilation de `exact_metapattern_excludes_exponential_scale_growth` (elle
en a explicitement besoin pour l'amplitude non nulle), donc ce ne sont pas des
arguments morts. `hWT`/`hnoncancel` restent des paramètres explicites, non prouvés.

Enfin, `offline_zero_channel_orbit_rest_expansion_of_im_ne_zero` (cas générique
`ρ.im ≠ 0`, `OfflineZeroOrbitDecomposition.lean:278`) relie §2.1 à §2.4 : le reste
`zeroChannelRemainder ρ U` se décompose EXACTEMENT en `zeroMode (conj ρ) (...) U`
(le mode du conjugué — pas un inconnu libre, il croît EXACTEMENT au même taux
`ρ.re - 1/2` par symétrie de conjugaison) plus le tsum infini authentiquement ouvert
sur le complément de l'orbite.

### 2.5 Item 5 — recherche de séparation coercive : obstruction identifiée (non fermée,
honnêtement)

Recherche effectuée : peut-on utiliser les actifs Tours 19–22 (`windowed_mode_scale_
intertwining`, `classed_path_sum_partition`, l'énergie/le recentrage du Tour 19/20,
la contraction) pour isoler coercivement l'orbite hors ligne SANS supposer `hWT` sur
`zeroChannel` ? **Obstruction précise trouvée** : ces actifs sont TOUS énoncés en
termes de `Tmode`/`gnat`/`p` — `Tmode (m : ℕ) : ℝ := S6 0 m + S6 2 m + S6 4 m`
(`Basic.lean:459`), `R (m : ℕ) : ℝ := ∑ n ∈ range m, (g n - log (p n))` (`Basic.lean:36`)
— c'est-à-dire en AVAL de l'extraction non linéaire `posOfCount`. `zeroChannel` est en
AMONT (purement analytique, linéaire dans la somme des zéros). Relier les deux
nécessite SOIT :

(a) compléter §2.2 (le lemme d'intégrabilité, non RH-équivalent) PUIS traverser
`posOfCount` — mais `posOfCount` est un infimum sur un ensemble de niveau, donc même
une décomposition additive exacte de `π_𝒵` ne donne PAS automatiquement une
perturbation contrôlée/coercive d'une position ou d'un gap SPÉCIFIQUE (l'option (A) de
M.37 §4, qui resterait entièrement à construire — un lemme de perturbation d'inverse
de fonction de comptage, absent de ce dépôt, non trivialement équivalent à RH mais non
plus trivial) ; SOIT

(b) prouver `hWT` directement sur `zeroChannel` — et ceci EST de force RH : un
`zeroChannel` sous-exponentiel (`∀ε>0`, éventuellement `≤ C_ε exp(εU)`) est, après le
rééchelonnement `exp(-U/2)·x`, exactement un énoncé de type `x^{1/2+ε}` sur la partie
zéro de `ψ`-lissé — la force classique de `VonKochSchoenfeld`
(`Basic.lean:75`, `RH ⟺ |θ(x)-x| = O(√x·log²x)`), strictement plus forte que la
région-sans-zéro classique inconditionnelle (qui ne donne que
`O(x·exp(-c√(log x)))`, insuffisant : après rééchelonnement le taux de croissance reste
exactement `1/2`, pas sous-exponentiel).

**Obligation exacte qui reste, strictement à l'intérieur du Tour 25 :**

```
LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL :
  ∀ ε > 0, ∃ C_ε > 0, ∀ U ≥ 0, ‖zeroChannel U‖ ≤ C_ε · exp(ε·U)
```

C'est une reformulation, au niveau du canal analytique concret construit dans cette
session (plutôt qu'au niveau abstrait `WT`), de `LEMMA-T-SPECTRAL-RIGIDITY`
(Rounds 6/9/9A) — même force, RH-équivalente, NON prouvée ici. Aucun raccourci n'a été
pris : la piste (a) a été examinée et rejetée comme ne fermant PAS §2.5 (elle referait
exactement l'extraction non linéaire qu'Option (B) évite), et la piste consistant à
utiliser la borne triviale `O(x)` issue de la seule sommabilité absolue
(`nontrivial_zero_residue_series_summable`) a été examinée et rejetée : après
rééchelonnement elle donne un taux `1/2`, qui ne bat JAMAIS le taux du mode isolé
`β - 1/2 < 1/2` pour `β ∈ (1/2,1)` — elle ne peut donc jamais servir à établir
`hnoncancel`, quel que soit `β`.

### 2.6 Audit d'axiomes (sortie brute, `lake env lean OfflineZeroOrbitDecompositionAudit.lean`)

```text
'RhGap.offline_zero_orbit_rest_tsum_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_Pi_orbit_rest_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offlineZeroOrbitFinset_sum_of_im_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.zerosPrimeCountReal_orbit_rest_of_weighted_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_decomposition_instantiates_hdecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_orbit_rest_expansion_of_im_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_incompatible_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.7 État des portes après cette session

```text
ROUND25_CLOSED = false
OFFLINE_ZERO_ORBIT_REST_DECOMPOSITION_PI_PROVED = true      -- §2.1, inconditionnel
OFFLINE_ZERO_ORBIT_REST_MOEBIUS_PROPAGATION_PROVED = false  -- §2.2, réduit à un lemme d'intégrabilité non-RH
OFFLINE_ZERO_CHANNEL_HDECOMP_PROVED = true                  -- §2.4, inconditionnel (tautologique mais réel : témoin concret)
OFFLINE_ZERO_CHANNEL_COERCIVE_SEPARATION_PROVED = false     -- §2.5, réduit à LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL (RH-équivalent)
ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN = false
RH_FOUND = false
```

Le théorème terminal inconditionnel `offline_zero_incompatible_with_exact_prime_gap_
metapattern` reste NON prouvé. `rh_claimed = false`.

## 3. 2026-07-21 — M.39 : correctif de portée §2.1/§2.2, Obligations A et B

### 3.1 Correctif §2.1 — portée exacte de la décomposition Finset

M.38 laissait entendre que l'identité `offline_zero_orbit_rest_tsum_decomposition`
serait « fausse pour un Finset arbitraire ». C'est imprécis :
`Summable.sum_add_tsum_subtype_compl` (Mathlib) est vraie pour **tout** `Finset`
d'une famille sommable — le fait que l'identité paraisse « ne pas être une
identité `ρ`-indépendante déguisée » ne vient pas d'une fausseté pour un autre
Finset, mais du fait que **le choix de `offlineZeroOrbitFinset` dépend réellement
de `ρ`**, si bien que changer `ρ` change QUEL Finset est retranché et donc change
la VALEUR des deux membres. Portée corrigée, enregistrée exactement :

```text
- le choix de offlineZeroOrbitFinset dépend réellement de ρ ;
- le membre fini et son complément changent lorsque ρ change ;
- mais l'identité de partition est une instance générique de la partition
  d'une somme absolument convergente par un Finset (vraie pour tout Finset) ;
- elle ne constitue pas à elle seule une séparation coercive propre à l'orbite.
```

### 3.2 Correctif §2.4 — portée exacte du canal `zeroChannel`

M.38 §2.4/2.5 employait la formule « 25-E réel livré » sans qualifier la portée.
Correction exacte, enregistrée :

```text
"concrete analytic hdecomp witness delivered;
propagation to the canonical arithmetic T channel remains open."
```

`zeroChannel` reste un témoin analytique concret et non tautologique-vide pour
`hdecomp` (§2.4 inchangé, toujours prouvé) ; ce qui est corrigé est uniquement le
vocabulaire de clôture — aucun pont vers l'objet arithmétique canonique `T`
(`Tmode`, Tours 19–22) n'a été établi par `zeroChannel` seul.

```text
OFFLINE_ZERO_CHANNEL_HDECOMP_PROVED = true
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T = false
OFFLINE_ZERO_ORBIT_PROPAGATES_TO_CANONICAL_T = false
ROUND25_CLOSED = false
```

### 3.3 Obligation A — fermeture réelle de la propagation Abel/Möbius (§2.2)

Fermée, inconditionnellement. Fichier : `OfflineZeroOrbitDecomposition.lean`.

**Construction.** `offlineOrbitPrimitivePart hzero x := x · Σ_{orbit} nontrivialZero
ResidueTerm x ρ'` et `offlineRestPrimitivePart hzero x := x · (fond déterministe +
reste tsum)` — les DEUX moitiés de `offline_zero_Pi_orbit_rest_decomposition`
multipliées par `x`, jamais une fonction arbitraire ni un reliquat défini par
soustraction. `offline_zero_primitive_orbit_rest_decomposition` établit
`smoothedZeroPrimitive x = orbitPart x + restPart x` (`x > 1`, algèbre pure).

Appliqué aux DEUX points `⌊t⌋₊` et `⌊t⌋₊+1` (tous deux `> 1` dès que `t ≥ 2`), ceci
décompose `psiRecoveredFromZeros t` lui-même
(`offline_zero_psi_recovered_orbit_rest_decomposition`), par différence finie —
aucune perte, aucun terme de bord.

**Le fait d'intégrabilité manquant, identifié par M.37/M.38, est maintenant
PROUVÉ** — `intervalIntegrable_kernel_mul_floor_comp` : toute fonction
`t ↦ K(t)·F(⌊t⌋₊)` avec `K` continue sur `[a,b]` et `F : ℕ → ℝ` arbitraire est
interval-intégrable sur `[a,b]` : `F(⌊t⌋₊)` ne prend qu'un nombre FINI de valeurs
sur `[a,b]` (`F '' Finset.Icc ⌊a⌋₊ ⌊b⌋₊`), donc est bornée ; elle est mesurable par
composition de `Nat.measurable_floor` avec `measurable_from_nat` (`ℕ` porte la
tribu discrète) ; une fonction mesurable bornée sur un ensemble de mesure finie
est intégrable (`IntegrableOn.of_bound`). Preuve Lean complète, aucune convergence
dominée invoquée sans être elle-même construite à la main à partir de ces briques
élémentaires — exactement le fait « absent de ce dépôt » identifié par M.37/M.38.

Ceci permet de transporter le découpage à travers l'intégrale d'Abel de
`PiMangoldtFromZeros` par `intervalIntegral.integral_congr` (congruence
ponctuelle, valable même sans intégrabilité préalable) puis
`intervalIntegral.integral_add` (additivité, utilisant l'intégrabilité ci-dessus
des DEUX morceaux) :

```lean
theorem offline_zero_weighted_count_orbit_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosWeightedCount x
      = offlineOrbitWeightedPart hzero x + offlineRestWeightedPart hzero x
```

Puis Möbius (§2.2, distributivité finie déjà établie en M.38 via
`zerosPrimeCountReal_orbit_rest_of_weighted_split`), instancié aux fonctions
CONCRÈTES ci-dessus (aucune fonction arbitraire ne survit dans l'énoncé
terminal) :

```lean
theorem offline_zero_prime_count_orbit_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosPrimeCountReal x
      = (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), (μ(m)/m) *
            offlineOrbitWeightedPart hzero (x ^ (1/m)))
        + (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), (μ(m)/m) *
            offlineRestWeightedPart hzero (x ^ (1/m)))
```

Flag :

```text
OFFLINE_ZERO_ORBIT_REST_MOEBIUS_PROPAGATION_PROVED = true
```

### 3.4 Obligation B — énergie quadratique positive de l'orbite complète

`{ρ, conj ρ}` isolé ENSEMBLE (jamais `ρ` seul avec `conj ρ` laissé dans le
« reste ») : `Re(conj ρ) = Re ρ` (`Complex.conj_re`), donc le mode conjugué croît
au MÊME taux exponentiel exact. Option retenue parmi (A)–(D) de M.10/M.39 §4.2 :
**(C), l'énergie quadratique** `‖mode ρ‖² + ‖mode(conj ρ)‖²` — jamais la somme
linéaire `mode ρ + mode(conj ρ)`, qui PEUT osciller et s'annuler ponctuellement
(non revendiqué ici).

`offlineZeroAmplitude_conj : offlineZeroAmplitude (conj ρ) = conj
(offlineZeroAmplitude ρ)` (homomorphisme d'anneau `conj`, `zetaZeroMultiplicity`
invariante par conjugaison) donne `‖offlineZeroAmplitude (conj ρ)‖ =
‖offlineZeroAmplitude ρ‖`. Avec `zeroMode_norm` (identité EXACTE, pas une
estimation) :

```lean
theorem offline_zero_orbit_energy_eq
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitEnergy ρ U
      = 2 * ‖offlineZeroAmplitude ρ‖ ^ 2 * Real.exp (2 * (ρ.re - 1 / 2) * U)

theorem offline_zero_orbit_energy_pos
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) (U : ℝ) :
    0 < offlineOrbitEnergy ρ U
```

taux exact `2·(Re ρ − 1/2)`, conforme à la demande M.39 §4.2 (« taux exact lié à
`2·(Re ρ − 1/2)` pour une énergie quadratique »). Pont vers Obligation A
(`offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero`, cas générique
`ρ.im ≠ 0`) : le mode d'orbite de cette section EST exactement la contribution
Finset-orbite rééchelonnée utilisée dans toute l'Obligation A — A et B isolent le
MÊME objet, pas deux objets différents. Flags :

```text
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED = true
OFFLINE_ZERO_ORBIT_POSITIVE_ENERGY_GROWTH_PROVED = true
```

### 3.5 Obligation C — pont vers un objet arithmétique canonique : diagnostic honnête

Aucun nouveau pont exact vers `Tmode`/`ψ`/un canal fenêtré canonique n'a été
construit cette session. Aucune tentative de preuve n'a été forcée à travers une
borne ou une hypothèse RH-équivalente déguisée. Diagnostic exact :

```text
SOURCE_OBJECT: zeroChannel / offlineOrbitEnergy (canal analytique, linéaire en la
  somme des zéros, exp(-U/2)·smoothedVonMangoldtSum(exp U))
TARGET_OBJECT: Tmode / psiRecoveredFromZeros (déjà ponté, cf. §3.3) / VTkernel
  (Tours 19-22, en aval de la position extraite p_n = posOfCount ...)
MISSING_MAP: aucune identité exacte connue transportant zeroChannel (linéaire en
  les zéros, amont) vers Tmode (fonction de p_n/g_n, aval de l'extraction non
  linéaire posOfCount := fun c n => sInf {m | c m = n+1})
NONLINEAR_OPERATION: l'extraction de position posOfCount est un inf d'ensemble de
  niveau — non linéaire, non représentable comme somme/intégrale sur les zéros
EXACT_REQUIRED_THEOREM: soit un lemme de perturbation d'inverse de fonction de
  comptage (position/gap sous perturbation additive de pi_Z, absent du dépôt,
  non trivialement RH mais non plus trivial — option (a) déjà rejetée en §2.5
  pour cette même raison) ; soit hWT direct sur zeroChannel (RH-équivalent, §2.5)
WHY_EXISTING_THEOREMS_DO_NOT_APPLY: `offline_zero_weighted_count_orbit_rest_
  decomposition` (§3.3) ponte jusqu'à zerosWeightedCount/zerosPrimeCountReal
  (comptage RÉEL, encore linéaire) mais PAS jusqu'à p_n/g_n/Tmode eux-mêmes —
  c'est exactement la même extraction non linéaire qui bloque depuis M.37 §5
```

Flags inchangés, honnêtement :

```text
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T = false
OFFLINE_ZERO_ORBIT_PROPAGATES_TO_CANONICAL_T = false
```

### 3.6 Obligation D — test des actifs Tours 19–22, matrice exacte

Signatures relues depuis les sources (aucune supposition) :

```text
ASSET: transformation_conditioned_increment_decomposition {n} (hn : 2 ≤ n)
INPUT_TYPE: n : ℕ (indice de gap), conclut sur Tmode(n+1) - Tmode n, p n
AVAILABLE_OBJECT: aucun — nécessite p n = position extraite, pas zeroChannel
SIGNATURE_MATCH: NON — en aval de posOfCount
WHAT_IT_PROVES: décomposition exacte de l'incrément T en innovation + cobord
WHAT_IT_DOES_NOT_PROVE: aucun rapport à un mode de zéro linéaire

ASSET: energy_kernel_class_partition {K} (a) (X) (N) (κ)
INPUT_TYPE: suite réelle a : ℕ → ℝ, cible VTkernel a X N (Tour 19)
AVAILABLE_OBJECT: aucun objet zeroChannel de ce type dans le dépôt
SIGNATURE_MATCH: NON directement — mais générique en `a`, donc RÉUTILISABLE si un
  jour `a` est instancié par les coefficients d'une expansion de zeroChannel
WHAT_IT_PROVES: partition exacte de VTkernel par n'importe quelle classification finie κ
WHAT_IT_DOES_NOT_PROVE: aucune borne, aucune non-annulation, aucune identité avec zeroChannel

ASSET: recentering_preserves_total_mode (m) (dB) (dO)
INPUT_TYPE: m : ℕ, S6/Tmode/Bmode/Omode (objets Tour 20/21, en aval de p_n/g_n)
AVAILABLE_OBJECT: aucun
SIGNATURE_MATCH: NON — en aval
WHAT_IT_PROVES: recentrage exact préservant Tmode
WHAT_IT_DOES_NOT_PROVE: rien sur zeroChannel

ASSET: contractive_energy_recurrence (E) (A) (G) (B) (C) (hyps)
INPUT_TYPE: suites réelles abstraites E,A,G : ℕ → ℝ — générique, PAS liée à p_n/g_n
AVAILABLE_OBJECT: aucune instance construite pour zeroChannel/offlineOrbitEnergy
SIGNATURE_MATCH: PARTIEL — générique, réutilisable en principe, aucune instance faite
WHAT_IT_PROVES: si E(n+1) ≤ 2A(n+1) + E(n)/2 et A ≤ C·G alors E ≤ (B+4C)·G
WHAT_IT_DOES_NOT_PROVE: ne fournit pas les hypothèses (hrec, hA) pour offlineOrbitEnergy —
  celles-ci ne sont pas établies ici et seraient de force comparable à hWT (§2.5)

ASSET: windowed_mode_scale_intertwining (w) (c) (v) (ρ) (A) (U) (a)
INPUT_TYPE: zeroMode ρ A directement (ι, Finset w, fenêtre c/v) — AMONT, comme zeroChannel
AVAILABLE_OBJECT: offlineOrbitMode/offlineOrbitEnergy sont bâtis sur zeroMode
SIGNATURE_MATCH: OUI, au niveau du type — seul des 7 actifs directement compatible
  avec un zeroMode nu (correction du M.37/M.38 : cet actif N'EST PAS en aval)
WHAT_IT_PROVES: valeur propre d'échelle EXACTE de tout appariement fenêtré de zeroMode
WHAT_IT_DOES_NOT_PROVE: aucune borne/non-annulation — c'est une identité de transport,
  pas une séparation coercive ; ne ferme pas LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL

ASSET: classed_path_sum_partition {a} {b} (ha) (hab)
INPUT_TYPE: a b : ℕ, conclut sur gnat n, p n, Tmode — en aval
AVAILABLE_OBJECT: aucun
SIGNATURE_MATCH: NON
WHAT_IT_PROVES: partition exacte par classe mod 6 de la variation de T
WHAT_IT_DOES_NOT_PROVE: rien sur zeroChannel

ASSET: zero_reconstructed_complete_metapattern_eq
INPUT_TYPE: aucun argument — énoncé universel sur zerosPrimePosition/zerosPrimeGap
AVAILABLE_OBJECT: aucun (zerosPrimePosition/zerosPrimeGap sont en aval de posOfCount)
SIGNATURE_MATCH: NON
WHAT_IT_PROVES: cohérence complète du méta-pattern mod 6 pour l'objet reconstruit
WHAT_IT_DOES_NOT_PROVE: rien sur zeroChannel/offlineOrbitEnergy
```

Correction exacte par rapport à M.37/M.38 : l'affirmation « tous en aval » était
approximative — `windowed_mode_scale_intertwining` (et, génériquement,
`contractive_energy_recurrence`, `energy_kernel_class_partition` avant
instanciation) ne présuppose PAS `Tmode`/`gnat`/`p` ; ils opèrent sur des types
abstraits ou directement sur `zeroMode`. Mais aucun des trois ne fournit, à lui
seul ou combiné, une borne ou une non-annulation sur `zeroChannel` /
`offlineOrbitEnergy` — la conclusion de fond de M.37/M.38 (aucune séparation
coercive disponible sans `LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL`, RH-forte)
reste inchangée.

### 3.7 Audit d'axiomes (sortie brute, `lake env lean OfflineZeroOrbitDecompositionAudit.lean`)

```text
'RhGap.intervalIntegrable_kernel_mul_floor_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_primitive_orbit_rest_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_psi_recovered_orbit_rest_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_weighted_count_orbit_rest_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_prime_count_orbit_rest_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offlineZeroAmplitude_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offlineZeroAmplitude_conj_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_orbit_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_orbit_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.8 État des portes après M.39

```text
ROUND25_CLOSED = false
OFFLINE_ZERO_ORBIT_REST_DECOMPOSITION_PI_PROVED = true
OFFLINE_ZERO_ORBIT_REST_MOEBIUS_PROPAGATION_PROVED = true    -- NOUVEAU, §3.3
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED = true            -- NOUVEAU, §3.4
OFFLINE_ZERO_ORBIT_POSITIVE_ENERGY_GROWTH_PROVED = true      -- NOUVEAU, §3.4
OFFLINE_ZERO_CHANNEL_HDECOMP_PROVED = true
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_ARITHMETIC_RESIDUAL = false  -- §3.5, diagnostic seul
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T = false                  -- §3.2/§3.5
OFFLINE_ZERO_ORBIT_PROPAGATES_TO_CANONICAL_T = false         -- §3.2/§3.5
OFFLINE_ZERO_CHANNEL_COERCIVE_SEPARATION_PROVED = false
LEMMA_ROUND25_ZERO_CHANNEL_SUBEXPONENTIAL_PROVED = false
ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN = false
TOUR22_HWT_CLOSED = false
ROUND26_UNCONDITIONAL_T_RIGIDITY_PROVED = false
T_SPECTRAL_RIGIDITY_PROVED = false
RIEMANN_HYPOTHESIS_PROVED = false
RH_FOUND = false
```

Le théorème terminal inconditionnel `offline_zero_incompatible_with_exact_prime_gap_
metapattern` reste NON prouvé. Le Tour 26 n'est PAS commencé. `rh_claimed = false`.

## 4. 2026-07-22 — M.40 : correctif de portée §3.4 (Obligation B), recherche de la
non-annulation réelle de `ζ` sur `(0,1)`, et test de séparation cohérente (Part IV)

### 4.1 Correctif §3.4 — portée exacte de `offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero`

M.39 §3.4 a affirmé `OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED = true` sans mentionner
que le théorème réellement compilé prend `him : ρ.im ≠ 0` comme hypothèse explicite,
réellement utilisée : `offlineZeroOrbitFinset_sum_of_im_ne_zero` a besoin de `ρ ≠
conj ρ` pour que le Finset `{⟨ρ,_⟩,⟨conj ρ,_⟩}` soit effectivement une PAIRE (sinon
`Finset.sum_pair` ne s'applique pas — le Finset dégénérerait en un singleton si
`ρ = conj ρ`, c'est-à-dire `ρ.im = 0`). Aucun théorème inconditionnel (sans `him`)
n'existe dans le dépôt pour ce pont. Rien n'est retiré (le théorème sous `him` reste
prouvé, compilé, inchangé) ; seule la lecture du flag est corrigée :

```text
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED = false  -- (corrigé, était affirmé true sans qualification)
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED_OF_IM_NE_ZERO = true  -- portée exacte, correcte
```

### 4.2 Recherche exhaustive de `NONTRIVIAL_ZETA_ZERO_IM_NE_ZERO_PROVED`

Objectif testé : `nontrivial_zeta_zero_im_ne_zero {ρ} (hzero : IsNontrivialZetaZero ρ) :
ρ.im ≠ 0`, inconditionnel, qui fermerait §4.1 pour de bon (via `isNontrivialZetaZero_
re_mem_Ioo` donnant `ρ.re ∈ (0,1)`, puis contraposée : si `ρ.im = 0` alors `ρ` est réel
dans `(0,1)`, et il faudrait `riemannZeta (ρ.re : ℂ) ≠ 0` pour ce cas réel).

Fichiers Mathlib inspectés en entier ou par recherche ciblée (grep exhaustif) :
`NumberTheory/LSeries/RiemannZeta.lean`, `NumberTheory/LSeries/Dirichlet.lean`,
`NumberTheory/LSeries/Nonvanishing.lean`, `NumberTheory/LSeries/ZetaZeros.lean`
(inexistant sous ce nom — vérifié), `NumberTheory/Harmonic/ZetaAsymp.lean`,
`NumberTheory/LSeries/Positivity.lean`, `NumberTheory/LSeries/HurwitzZeta*.lean`.

Résultat de la recherche :

1. **Aucune fonction êta de Dirichlet** (`dirichletEta`, `LSeries.eta`, ou équivalent)
   n'existe dans Mathlib (grep `eta\b` sur tout `NumberTheory/LSeries/` : aucune
   occurrence hors faux positifs `theta`/`beta`/`zeta`).
2. **`NumberTheory/Harmonic/ZetaAsymp.lean`** construit `termTSum`/`term` (intégrales
   d'Euler-Maclaurin) mais UNIQUEMENT pour établir le comportement de `ζ` près de
   `s = 1` (`termTSum_of_lt` exige `1 < s`, car la formule `termTSum s = 1/(s-1) −
   ζ(s)/s` n'est établie que là où `Σ 1/n^s` converge absolument, i.e. `s>1`) — ne
   s'étend pas directement à `0<s<1` sans le même argument de prolongement analytique
   qui bloque la piste êta.
3. **`NumberTheory/LSeries/Positivity.lean`** (théorème de type Landau/Vivanti-
   Pringsheim, `positive_of_differentiable_of_eqOn`) donne la positivité d'une
   fonction ENTIÈRE sur tout `ℝ` à partir d'une série de Dirichlet à coefficients
   POSITIFS qui coïncide avec elle sur un demi-plan. Ce mécanisme EST déjà utilisé
   dans `Nonvanishing.lean:125-215` (la structure privée `BadChar`) pour prouver
   `L(χ,1) ≠ 0` pour `χ` quadratique non trivial — c'est le seul mécanisme de
   non-annulation "hors du demi-plan `Re(s)≥1` trivial" déjà formalisé dans ce
   dépôt/Mathlib. **Vérification précise que cette technique ne se généralise PAS** à
   notre besoin : `BadChar.F := update (ζ · L(χ,·)) 1 (deriv L(χ,·) 1)` n'est entière
   QUE parce que le zéro hypothétique de `L(χ,·)` est supposé exactement `= 1`,
   annulant exactement le pôle de `ζ` au même point (`BadChar.F_differentiable`,
   `Nonvanishing.lean:164-188`, via la factorisation `G*H` avec `G := update ((s-1)·ζ)
   1 1` continue par `riemannZeta_residue_one`). Pour un zéro hypothétique réel
   `s₀ ∈ (0,1)`, `s₀ ≠ 1`, le pôle de `ζ` en `s=1` resterait ENTIER, non annulé ;
   `F(s) := ζ(s)/(s-s₀)` (ou toute variante analogue) resterait à pôle en `s=1`, donc
   PAS entière, et le théorème de Landau ne s'applique pas. Cette piste est donc
   REJETÉE, précisément (pas par hypothèse vague).
4. **Piste êta directe** (`η(s) := Σ(-1)^{n+1}/n^s`, convergente pour `s` réel `>0`
   par le critère de Leibniz — DÉJÀ un fait honnêtement disponible sans prolongement,
   puisque `1/n^s` est positive décroissante `→0` pour tout réel `s>0`) : `η(s) < ...`
   se déduit terme à terme par regroupement `(1-2^{-s}) + (3^{-s}-4^{-s}) + ... > 0`,
   argument RÉEL, élémentaire, sans analyse complexe. **Mais** relier CE `η` réel
   (série alternée directement convergente) à `riemannZeta` (continué via la zeta de
   Hurwitz, `hurwitzZetaEven`, dans Mathlib) sur `(0,1)` exige l'identité `(1-2^{1-s})
   ζ(s) = η(s)`, établie usuellement pour `Re(s)>1` par réarrangement de série
   absolument convergente (facile), PUIS étendue à `0<Re(s)<1` par un argument
   d'UNICITÉ DE PROLONGEMENT ANALYTIQUE (théorème d'identité) — ce qui exige de
   prouver l'holomorphie de `η` sur `Re(s)>0` (convergence localement uniforme d'une
   série de fonctions holomorphes, un théorème de Weierstrass standard mais dont
   l'instanciation précise ici — bornes uniformes sur les compacts de `Re(s)>0` pour
   la série alternée complexe — n'est pas immédiate à extraire de Mathlib en une
   étape) puis d'invoquer un théorème d'identité (`AnalyticOn.eqOn_of_preconnected_
   of_eventuallyEq` ou analogue). Estimation honnête : chantier de ~150-400 lignes de
   Lean, non trivial mais entièrement classique et mécanique — PAS de force RH.

**Verdict, précis et non forcé :**

```text
NONTRIVIAL_ZETA_ZERO_IM_NE_ZERO_PROVED = false
```

La version de repli suggérée par la mission,
`offline_nontrivial_zeta_zero_im_ne_zero (hoff : 1/2 < ρ.re) : ρ.im ≠ 0`, n'a pas été
tentée séparément : elle requiert exactement le même fait de non-annulation réelle sur
tout `(0,1)` (l'argument êta/Leibniz ne se simplifie pas en le restreignant à
`(1/2,1)`) — l'ajouter aurait été un habillage sans contenu nouveau, explicitement
évité ici conformément à la discipline anti-vacuité du mandat.

**Conséquence sur la Part III de la mission** (propagation de l'orbite dans
`offlineOrbitPrimitivePart`/`offlineOrbitPsiRecovered` sans `him`) : bloquée par ce
même fait, non tentée, conformément à la dépendance explicite du mandat (« only pursue
after Part I is settled »).

### 4.3 Part II — précision du pont "canal ↔ résidu arithmétique canonique"

Nouveau théorème, inconditionnel, **`ρ`-indépendant** (aucun binder inutilisé — aucune
hypothèse `hzero`/`ρ` n'est prise du tout, donc pas de violation de la discipline
anti-vacuité de type M.37) :

```lean
theorem zeroChannel_eq_rescaled_nontrivial_zero_part_of_smoothedVonMangoldtSum
    (U : ℝ) (hU : 0 < U) :
    zeroChannel U
      = (Real.exp (-U / 2) : ℂ) *
          (smoothedVonMangoldtSum (Real.exp U)
            - ((Real.exp U : ℂ) / 2
                + (-logDeriv riemannZeta 0)
                + logDeriv riemannZeta (-1) * (Real.exp U : ℂ)⁻¹
                + (∑' n : ℕ, trivialZeroResidueTerm (Real.exp U) n)))
```

Preuve : `smoothed_riemann_explicit_formula` (`ZetaSmoothedExplicitFormulaP4_6.lean:216`)
puis `ring` — DÉFINITIONNELLE (même statut honnête que `offline_zero_channel_
decomposition`, M.38/M.39 : le contenu réel est ce que cela précise, pas le calcul
algébrique lui-même). Précise EXACTEMENT le niveau auquel `zeroChannel` est déjà un
"résidu arithmétique lissé" — celui de `smoothedVonMangoldtSum` (déjà ponté plus loin,
jusqu'à `zerosWeightedCount`/`zerosPrimeCountReal`, par l'Obligation A de M.39 §3.3).
Recherche reconduite pour un pont supplémentaire vers `Tmode`/`VTkernel` (niveau
Obligation C) : aucune identité nouvelle trouvée, diagnostic M.39 §3.5 inchangé.

```text
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_ARITHMETIC_RESIDUAL = true   -- au niveau smoothedVonMangoldtSum
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T = false                    -- inchangé
OFFLINE_ZERO_ORBIT_PROPAGATES_TO_CANONICAL_T = false           -- inchangé
```

### 4.4 Part IV — test de séparation cohérente (décomposition d'énergie quadratique exacte)

Quatre nouvelles déclarations, cas générique `ρ.im ≠ 0`, `OfflineZeroOrbitDecomposition.lean` :

```lean
noncomputable def offlineRestMode {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) : ℂ

theorem offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    zeroChannel U = offlineOrbitMode ρ U + offlineRestMode hzero U

noncomputable def offlineZeroChannelCrossTerm {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (U : ℝ) : ℝ

theorem offline_zero_channel_norm_sq_decomposition_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    ‖zeroChannel U‖ ^ 2
      = ‖offlineOrbitMode ρ U‖ ^ 2 + ‖offlineRestMode hzero U‖ ^ 2
          + offlineZeroChannelCrossTerm hzero U

theorem offlineZeroChannelCrossTerm_abs_le
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    |offlineZeroChannelCrossTerm hzero U|
      ≤ 2 * (‖offlineOrbitMode ρ U‖ * ‖offlineRestMode hzero U‖)
```

`offlineRestMode` isole le tsum sur le complément du Finset orbite (STRICTEMENT hors de
l'orbite complète `{ρ, conj ρ}`, distinct de `zeroChannelRemainder ρ` qui mélange le
mode propre de `conj ρ`). L'identité de séparation est prouvée en combinant §4.1 (le
pont mode↔Finset sous `him`) avec `offline_zero_orbit_rest_tsum_decomposition`
(M.37/M.38). La décomposition d'énergie quadratique utilise `Complex.normSq_add`
(Mathlib, `Data/Complex/Basic.lean:577`) et `Complex.sq_norm` (`Analysis/Complex/
Norm.lean:150`) — c'est une identité EXACTE, pas une estimation ; le terme croisé
`offlineZeroChannelCrossTerm` apparaît nu, sans signe ni borne affirmés. La borne de
Cauchy–Schwarz `offlineZeroChannelCrossTerm_abs_le` (via `Complex.abs_re_le_norm`,
`Analysis/Complex/Norm.lean:38`) est disponible mais REPORTE seulement le problème sur
`‖offlineRestMode hzero U‖`, dont aucune borne n'est connue — exactement
`LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL` (M.38 §2.5), RH-équivalent.

**Diagnostic exact du test de séparation cohérente (mission Part VI) :**

```text
BLOCKER_A (no canonical bridge)      : NE S'APPLIQUE PAS à ce niveau — le pont
  offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero est exact.
BLOCKER_B (cross terms uncontrolled) : S'APPLIQUE — offlineZeroChannelCrossTerm n'a ni
  signe ni borne connus, et la borne triviale disponible (Cauchy-Schwarz) ne fait que
  reporter le problème sur ‖offlineRestMode‖, non borné.
BLOCKER_C (no positive domination)   : conséquence de B, pas une obstruction distincte.
BLOCKER_D (no unconditional bound)   : conséquence de B (même lemme manquant), pas une
  obstruction distincte.
```

```text
OFFLINE_ZERO_CHANNEL_COERCIVE_SEPARATION_PROVED = false   -- inchangé, M.38/M.39
```

### 4.5 Audit d'axiomes (sortie brute, `lake env lean OfflineZeroOrbitDecompositionAudit.lean`
via `lake build RhGapCriterion`)

```text
'RhGap.zeroChannel_eq_rescaled_nontrivial_zero_part_of_smoothedVonMangoldtSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offline_zero_channel_norm_sq_decomposition_of_im_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhGap.offlineZeroChannelCrossTerm_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.6 État des portes après M.40

```text
ROUND25_CLOSED = false
NONTRIVIAL_ZETA_ZERO_IM_NE_ZERO_PROVED = false
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED = false
OFFLINE_ZERO_ORBIT_MODE_EXACTLY_IDENTIFIED_OF_IM_NE_ZERO = true
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_ARITHMETIC_RESIDUAL = true   -- smoothedVonMangoldtSum level only
OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T = false
OFFLINE_ZERO_ORBIT_PROPAGATES_TO_CANONICAL_T = false
OFFLINE_ZERO_CHANNEL_COERCIVE_SEPARATION_PROVED = false
LEMMA_ROUND25_ZERO_CHANNEL_SUBEXPONENTIAL_PROVED = false
ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN = false
TOUR22_HWT_CLOSED = false
ROUND26_UNCONDITIONAL_T_RIGIDITY_PROVED = false
T_SPECTRAL_RIGIDITY_PROVED = false
RIEMANN_HYPOTHESIS_PROVED = false
RH_FOUND = false
```

Le théorème terminal inconditionnel `offline_zero_incompatible_with_exact_prime_gap_
metapattern` reste NON prouvé. Le Tour 26 n'est PAS commencé. `rh_claimed = false`.
