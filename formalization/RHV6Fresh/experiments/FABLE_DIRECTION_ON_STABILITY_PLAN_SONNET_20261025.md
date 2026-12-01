# Direction Fable — stabilité du régime ON engagé, théorèmes causaux, plan Sonnet (2026-10-25)

Base : `main` après avance rapide sur `422e7732`. Build de référence réexécuté : `lake build RHV6Fresh` 1 min 28, EXIT=1,
une seule erreur, `Terminal/DemonstrationChain.lean:854` (`authentic_engaged_cascade_forbids_insertion`, but `False`).
Fable dirige et contrôle ; Sonnet livre. Chaque livraison Sonnet est recompilée par Fable avant intégration.

## 1. Audit d'entrée (ce qui est vrai au départ, vérifié par lecture et compilation)

| Objet | État exact |
|---|---|
| Chaîne unique `DemonstrationChain.lean` | 1 théorème ouvert, `:854`, but `False` sous : première rupture (membre canonique `n` sous un demi, historique ON), pas sortant GELÉ (`hFrozen : δ₁ = δ₀`), contacts, miroir, reconstruction exacte (`imposed_contribution_eq`, `localSynchronization`). Aucun fait du contexte n'en contredit un autre. |
| Nature du but | Quantifié sur tous les passages, ⟺ RH (`horizontalExclusion_iff_riemannHypothesis`, `mirror_domination_premise_iff_riemannHypothesis`). Toute « réduction » compilée depuis le 2026-10-15 est une réécriture exacte, jamais un affaiblissement. |
| Stabilité ON compilée | depuis un membre ON atteint en montant : le pas suivant monte (`engaged_regime_kept`), la cascade continue à tout indice (`engaged_cascade_continues`), miroir annulé (`mirror_fixed_iff_onLine`), arrivée `β ≤ 1/2` (`passage_entry_radial_le_half`). |
| Perturbation OFF compilée | première rupture = arrivée basse ; pas sortant de même hauteur, décalages constants (`low_arrival_freezes_cascade`) ; membre suivant = miroir ou `β ≤ 1/2` (`second_zero_mirror_or_le_half`) ; fibre finie ; déficit de comptage `≥ 2` ; hauteur `> 28`. |
| TDD du 24 octobre (Astra, hors build) | `TDD_GrammarWeightedG4`, `TDD_GrammarPotentialStability`, `TDD_GrammarAnalyticSeparation`, `TDD_AstraDivisorMass`, `TDD_AstraPrimeWeights` : compilés seuls (`lake env lean`), axiomes standard, aucun n'est dans le build ni ne touche la position radiale ; T1/T2/Y1/X1/Z1/Z3 sont des preuves sur papier, non Lean. |
| Fait inconditionnel inexploité | `ZetaZeroFree` (rhv3_lean, port PNT+) : `ζ(σ + it) ≠ 0` pour `|t| > 3`, `σ ∈ [1 − A/log⁹|t|, 1)`. Jamais importé par la chaîne ni par aucun module de position radiale. |
| Données 2 001 052 zéros | hors dépôt (35 MB, SHA-256 publié) et absentes de cette machine ; aucune expérience de ce plan ne les exige. |

## 2. Ce que « progresser » signifie ici, sans tricher

Le but `:854` est RH. Le fermer, c'est démontrer RH ; aucune combinaison d'identités déjà compilées ne le fait (audit §82, §93,
§116). La progression exigée se mesure donc sur trois registres, tous vérifiables par le compilateur :

1. **Théorèmes causaux nouveaux, inconditionnels, compilés** sur la stabilité du régime ON et sur ce qu'une perturbation OFF
   doit satisfaire (bande radiale rétrécie, structure de sortie de fibre, rigidité finie, bornes grammaticales).
2. **Réduction du contexte à ce qu'il consomme** et **sharpening** de l'énoncé ouvert : chaque fait ajouté au contexte de `:854`
   doit être une CONTRAINTE (inégalité stricte sur la rupture), jamais une identité vraie pour toute position radiale.
3. **Tentatives de fermeture réelles**, chacune laissant un but Lean exact, consigné, jamais déguisé.

Interdits maintenus : `sorry`, `admit`, axiome, prémisse nommée, fabrication de zéros, « vrai dans le témoin donc sans
contrainte », présentation d'une caractérisation comme dérivation.

## 3. Livraisons Sonnet (vague 1, en parallèle) et contrôle Fable

| # | Module | Contenu exigé | Critère PASS | Contrôle |
|---|---|---|---|---|
| S1 | `Terminal/ZeroFreeRegionBand.lean` | `ZetaZeroFree` appliqué aux vrais zéros : `A/log⁹T < β < 1 − A/log⁹T` pour `T > 3` ; bande du membre bas et de son miroir ; marge `> 0`, `→ 1/2`. | 6 théorèmes, axiomes standard | LIVRÉ, recompilé par Fable (5 s). |
| S2 | `Terminal/GrammarWeightedG4.lean`, `Terminal/FiniteRadialRigidity.lean` | G4 : variation exacte d'une suite unimodale, borne `|Σ a_i w_i| ≤ w_r`, unimodalité de `log t·(X − t)`. Z1 : somme exponentielle finie bornée ⟹ exposants `≤ 0` (moyenne quadratique). | théorèmes compilés, buts restants exacts | en cours |
| S3 | `Terminal/OnRegimeStabilityPackage.lean` | `engaged_on_regime_stability` (composition), NOUVEAUX : `fiber_top_member_high`, `fiber_exit_from_high`, `off_disturbance_profile`, `cascade_resumes_after_fiber`. | compilé, axiomes standard, sans `sorryAx` | en cours |
| S4 | `Terminal/GrammarDwellDecomposition.lean` + `experiments/E371_ArchetypeB_Anatomy/` | Identité exacte `N11 − N55 = (N1• − N5•) − (N15 − N51)` : l'Archétype B EST l'équirépartition mod 6 à une unité près ; anatomie numérique à trois horizons avec témoin à transition fixée. | théorèmes compilés ; script exécuté, chiffres de référence reproduits ou écart expliqué | en cours |

## 4. Vague 2 (Fable, après intégration) : campagne de tentatives sur `:854`

Sondes HORS build dans `experiments/E372_ClosureAttempts_ZeroFreeBand/`, chacune copie le contexte exact de `:854` et tente une
fermeture distincte ; chaque sonde se termine par le but Lean résiduel copié mot pour mot :

- P1 bande + gel : `low_member_band_of_height` sur la rupture et son miroir, `hFrozen`, `second_zero_mirror_or_le_half`.
- P2 sortie de fibre + comptage : `fiber_exit_from_high`, `low_member_deficit_ge_two`, parité `upperCount_mod_two`.
- P3 rigidité finie : Z1 appliqué à la somme finie (rupture + miroir + membres ON de l'historique) avec la borne linéaire acquise
  `smoothedRemainder_linear_growth` (exposant 1) : montre exactement pourquoi l'exposant 1 ne suffit pas (`α ≤ 1/2`, pas `≤ 0`).
- P4 G4 + blocs : `grammar_cross_difference ≤ X log X` composé avec `remainder_growth_of_blocks` : quel exposant il donne (1 + 1).
- P5 synchronisation + bande : `localSynchronization` et la bande : le signal de la rupture a une amplitude `x^{β−1/2}` avec
  `β − 1/2 ∈ (−1/2 + A/log⁹T, 0)` ; confrontation à `imposed_contribution_eq`.

Verdict attendu et honnête : chaque sonde laisse un but ; le plus faible but survivant est consigné dans l'analyse du statut.
Toute sonde qui FERME sans hypothèse ajoutée est immédiatement intégrée dans la chaîne.

## 5. Intégration, statut, livraison

1. Import des nouveaux modules dans `RHV6Fresh.lean` ; `lake build RHV6Fresh` ; vérification `sorryAx` absent de tous les
   nouveaux théorèmes ; une seule erreur attendue, `:854` (ligne déplacée si des faits sont composés).
2. Dans `:854`, composer UNIQUEMENT les contraintes nouvelles (bande ; profil de la perturbation) ; ne composer aucune identité.
3. `scripts/status.sh --build` ; réécriture de `main_build_state.md` et de `main_build_error_analysis.md` ; audit §136 ;
   CLAUDE.md : puce du jour ; commit et push `main` (le build reste rouge : c'est la livraison).

## 6. Vague 3 (Sonnet, si la vague 1 est verte) : formalisation des preuves papier d'Astra

- T2 : `Σ_p Σ_{k≥2} log p · p^{−kz}` holomorphe sur `Re z > 1/2` (domination normale) — module `Terminal/PrimePowerCorrection.lean`.
- Z3 : identité de Mellin `∫₁^∞ E(X) X^{−z−2} dX = (−ζ'/ζ)(z)/(z(z+1)) − 1/(2(z−1))`, `Re z > 1` — vérifier d'abord ce que
  `Terminal/ArithmeticReading.lean` et rhv3_lean (`ZetaSmoothedUnsmoothingP5`) contiennent déjà.
- T1 : holomorphie du canal orienté `D₁₅ − D₅₁` sur `Re z > 0` par Abel (convergence localement uniforme) — le plus lourd.
Aucun de ces trois n'exclut un zéro ; ils ferment des obligations analytiques déclarées « sur papier » le 24 octobre.

## 7. Ce que ce plan ne promet pas

Il ne promet pas la fermeture de `:854`. Il promet des théorèmes nouveaux compilés, des tentatives consignées avec leurs buts
exacts, et un contexte plus serré. Le premier lemme arithmétique indépendant manquant reste : une borne du reste des premiers
d'exposant `< 1 − β_l` lue sur les poids `Λ(n)` (forme de von Koch locale), fausse dans `ζ(s−δ)ζ(s+δ)`.
