# Tour 10DI / Round 26-EC — SOCKET TEST : les pièces branchées dans la prise terminale

```text
MODULE   = formalization/rh_gap_criterion/RhGapCriterion/Round26ECTerminalSocketClassification.lean
FULL_BUILD = Build completed successfully (8913 jobs)   (8912 avant : EC est dans le graphe racine)
SORRY = 0   ADMIT = 0   NOUVEL AXIOME = 0
AXIOMES = [propext, Classical.choice, Quot.sound] sur toute la chaîne certifiée
RIEMANN_HYPOTHESIS_PROVED = false
```

Aucun théorème existant modifié. Un seul module ajouté. La prise
`TrueZeroRightHalfPlane → RiemannHypothesis` (Round26EB) est intacte.

---

## 1. Ce que le test a décidé

### §2 du module — TEST PRIORITAIRE : le budget LOCAL

```lean
theorem logDerivResidueBelowOne_iff_zeta_ne_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    LogDerivResidueBelowOne ρ ↔ riemannZeta ρ ≠ 0
```

**COMPILÉ**, dans les deux sens, sans aucune hypothèse nouvelle. La réciproque n'a demandé
aucun lemme Mathlib manquant : `analyticAt_logDeriv_riemannZeta` existait déjà dans le
dépôt (`ZetaPerronResidueInterface.lean:255`), et donne continuité puis annulation du
résidu échelonné à la limite, donc passage sous `1/2`.

Conséquence : **ponctuellement, le seuil de résidu ne porte rien de plus que « ρ n'est pas
un zéro »**. L'objet identifié au Tour 10DH reste le bon CARRIER de provenance, mais son
contenu logique local est nul — toute la force est dans la quantification globale.

### Gain non prévu — le fait de bande n'est plus une prémisse

```lean
theorem re_pos_of_nontrivial_zeta_zero {ρ : ℂ}
    (hzero : riemannZeta ρ = 0) (htriv : ¬ IsTrivialZetaZero ρ) : 0 < ρ.re
theorem nontrivialZeroInStrip_holds : NontrivialZeroInStrip
```

`Round26DY` isolait `NontrivialZeroInStrip` comme fait classique SUPPOSÉ, pour ne pas le
dissimuler. Il est maintenant **prouvé** depuis `riemannZeta_one_sub`,
`riemannZeta_ne_zero_of_one_le_re`, `Complex.Gamma_ne_zero`, `Complex.cos_eq_zero_iff` et
`riemannZeta_zero`. D'où :

```lean
theorem riemannHypothesis_of_budget_unconditionalStrip
    (B : PrimeChannelRegularityBudget) : RiemannHypothesis
```

La liste des prémisses ouvertes du squelette TDD passe donc de deux à **une**.

### §3–§4 — TEST GLOBAL et TEST DE LA PRISE

```lean
def NoRightZetaZero : Prop := ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → riemannZeta ρ ≠ 0

theorem primeChannelRegularityBudget_iff_noRightZetaZero :
    PrimeChannelRegularityBudget ↔ NoRightZetaZero            -- COMPILÉ
theorem noRightZetaZero_iff_riemannHypothesis :
    NoRightZetaZero ↔ RiemannHypothesis                        -- COMPILÉ, les deux sens
theorem primeChannelRegularityBudget_iff_riemannHypothesis :
    PrimeChannelRegularityBudget ↔ RiemannHypothesis           -- COMPILÉ
```

**Réponse formelle à la question A/B/C/D : c'est A.** `PrimeChannelRegularityBudget` est
exactement une réécriture du demi-plan droit sans zéro, donc exactement RH. Ni plus fort,
ni plus faible.

### §5 — Relation avec le faux objet TDD, en vrai `↔`

```lean
theorem trueZeroRightHalfPlane_iff_noRightZetaZero :
    TrueZeroRightHalfPlane ↔ NoRightZetaZero                   -- COMPILÉ, par réflexion
theorem trueZeroRightHalfPlane_iff_riemannHypothesis :
    TrueZeroRightHalfPlane ↔ RiemannHypothesis                 -- COMPILÉ
```

`EB` oriente la cible en `true zero → 1/2 ≤ Re ρ`, le budget exclut le côté
`Re ρ > 1/2` : `reflectConjZero` identifie les deux orientations. Ce n'est plus une phrase.

---

## 2. TABLEAU DES PIÈCES — uniquement relations déjà compilées

| pièce | FORWARD_TO_TERMINAL_SOCKET | REVERSE_FROM_TERMINAL_SOCKET | IFF_COMPILED | COUNTERMODEL_COMPILED | CLASSIFICATION |
|---|---|---|---|---|---|
| `LoopPowerBoundedAt` / `TrueZeroLoopPowerBounded` | oui — `trueZeroLoopPowerBounded_forces_rh` | oui — `trueZeroLoopPowerBounded_of_rh` | **oui** — `trueZeroLoopPowerBounded_canonicalBlock_iff_riemannHypothesis` | — | `EXACT_REFORMULATION` |
| `TowerTransportBounded` | oui — `boundedTransport_forces_critical_line` | oui — `towerTransportBounded_iff_critical` (←) | **oui** — `trueZeroTowerTransportBounded_iff_riemannHypothesis` | — | `EXACT_REFORMULATION` |
| `PrimeChannelEnergyBounded` | oui — `primeChannelEnergyBounded_imp_critical` | oui — `primeChannelEnergyBounded_iff_critical` (←) | **oui** — `trueZeroPrimeChannelEnergyBounded_iff_riemannHypothesis` | — | `EXACT_REFORMULATION` |
| `LogDerivResidueBelowOne` (local) | oui — `residueBelowOne_forces_ne_zero` | oui — `logDerivResidueBelowOne_of_ne_zero` | **oui** — `logDerivResidueBelowOne_iff_zeta_ne_zero` | oui — `residueThreshold_strictly_weaker` (contre `LogDerivBoundedNear`) | `EXACT_REFORMULATION` |
| `PrimeChannelRegularityBudget` (global) | oui — `riemannHypothesis_of_budget_unconditionalStrip` | oui — `primeChannelRegularityBudget_iff_noRightZetaZero` (←) ∘ `noRightZetaZero_of_riemannHypothesis` | **oui** — `primeChannelRegularityBudget_iff_riemannHypothesis` | — | `EXACT_REFORMULATION` |
| `ChebyshevExponentFamily` | **non** — `budgetFamily_of_chebyshevFamily` consomme le pont OUVERT `ChebyshevExponentGivesLogDerivBound θ` | **non** — rien ne dérive la famille depuis RH dans le dépôt | **non** | — | `UNKNOWN` |
| `primeGrammarChannel` analyticité | oui — `analytic_primeGrammarChannel_impossible_at_right_zero` (Round26CU) | oui — `analyticAt_primeGrammarChannelContinuation_of_ne_zero` (nouveau) | **oui** — `primeGrammarChannelAnalyticRightOfHalf_iff_riemannHypothesis` | — | `EXACT_REFORMULATION` |

Rappel de discipline respecté : `ChebyshevExponentFamily` n'est PAS annoncée RH-équivalente,
puisque `IFF_COMPILED = false`. `ChebyshevErrorExponent (1/2)` n'est réintroduite nulle part.

---

## 3. SORTIE

```text
LOCAL_RESIDUE_IFF_NONZERO                = true   (logDerivResidueBelowOne_iff_zeta_ne_zero)
GLOBAL_BUDGET_IFF_ZERO_FREE_RIGHT_HALF_PLANE = true
                                                  (primeChannelRegularityBudget_iff_noRightZetaZero)
ZERO_FREE_RIGHT_HALF_PLANE_IFF_RH        = true   (noRightZetaZero_iff_riemannHypothesis)
BUDGET_IFF_RH                            = true   (primeChannelRegularityBudget_iff_riemannHypothesis)
```

```text
TDD_LOOP_CLASSIFICATION                     = EXACT_REFORMULATION
TOWER_BOUND_CLASSIFICATION                  = EXACT_REFORMULATION
ENERGY_CLASSIFICATION                       = EXACT_REFORMULATION
RESIDUE_CLASSIFICATION                      = EXACT_REFORMULATION
BUDGET_CLASSIFICATION                       = EXACT_REFORMULATION
CHEBYSHEV_FAMILY_CLASSIFICATION             = UNKNOWN
GRAMMAR_CHANNEL_ANALYTICITY_CLASSIFICATION  = EXACT_REFORMULATION
```

```text
SEMANTIC_TERMINAL_SOCKET =
  toute pièce du programme qui affirme quelque chose sur tous les vrais zéros à la fois
  redit exactement qu'il n'y a aucun zéro à droite de la ligne critique, si bien que la
  seule chose qui reste à trouver n'est plus une formulation mais une raison.
```

```text
WHICH_CANDIDATE_ACTUALLY_FITS_SOCKET =
  toutes sauf la famille de Chebyshev : boucle, tour, énergie, résidu, budget et
  analyticité du canal grammatical sont branchées avec un ↔ compilé vers RH.

WHICH_CANDIDATE_IS_ONLY_A_REFORMULATION =
  toutes ces six-là, sans exception — y compris le budget de régularité du canal premier
  et l'objet identifié au Tour 10DH pris ponctuellement.

WHICH_CANDIDATE_STILL_HAS_INDEPENDENT_PROVENANCE_CONTENT =
  ChebyshevExponentFamily seule : c'est le seul énoncé du corpus qui ne mentionne ni zéro,
  ni hauteur, ni partie réelle, et pour lequel AUCUNE des deux implications avec RH n'est
  compilée. Son statut est UNKNOWN, pas RH-équivalent.
```

---

## 4. Ce que ce tour NE dit pas

- Il ne prouve RH ni ne s'en approche : tous les `↔` sont des identifications d'énoncés.
- Il ne réhabilite aucune question close A–I du Tour 10DH.
- Il n'ouvre aucun programme mathématique : la seule preuve réellement nouvelle est le fait
  de bande, explicitement classé « classique, pas le verrou » par `Round26DY` lui-même.
- `BEST_PROVENANCE_MECHANISM` reste `UNKNOWN` (Tour 10DH, E6).

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
