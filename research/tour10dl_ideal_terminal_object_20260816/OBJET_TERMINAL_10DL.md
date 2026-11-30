# Tour 10DL / Round 26-EF — L'objet terminal idéal : construit, comparé, compilé, mesuré

Module : `formalization/rh_gap_criterion/RhGapCriterion/Round26EFIdealTerminalObject.lean`
(`RhGapCriterion.lean:295`, `lake build RhGapCriterion` OK).

Toutes les interdictions de tour étaient levées. L'objet a été construit, la fermeture
compile, et le résultat est mesuré plutôt qu'affirmé.

Preuves brutes :

* `CERTIFICATION_LEAN_10DL.txt` — `MODULE_EXIT=0`, `GLOBAL_EXIT=0`, aucun error/warning
  imputé au module, 8 `#check`, 4 `#print axioms` tous
  `[propext, Classical.choice, Quot.sound]`, 0 `axiom`, aucune occurrence de `sorry` /
  `admit` en position de tactique.
* `TEST_DECISIF_10DL.txt` — la sonde rejouable qui décide si RH est prouvée.

---

## Verdict

```text
IDEAL_OBJECT_CONSTRUCTED       = true
COMPARED_TO_CHEBYSHEV_FAMILY   = true   (équivalence compilée)
CLOSURE_COMPILES               = true   (une seule prémisse)
IDEAL_OBJECT_INHABITED         = false
RIEMANN_HYPOTHESIS_PROVED      = false
```

---

## 1. L'objet construit

```lean
def IdealTerminalObject : Prop :=
  (∀ θ : ℝ, 1 / 2 < θ → ChebyshevErrorExponent θ) ∧
  (∀ θ : ℝ, 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ)
```

Il satisfait les sept contraintes projetées au tour précédent, chacune imposée par un no-go
compilé et non choisie :

| contrainte | satisfaite par |
|---|---|
| C1 majoration | `ChebyshevErrorExponent θ` est une majoration de `|ψ(x) − x|` |
| C2 uniforme | quantifiée sur tout `x ≥ 1` et toute la famille `θ > 1/2` |
| C3 non radialement aveugle | le pont produit `LogDerivBoundedRightOf θ`, qui lit `ρ.re` |
| C4 non grammaticale | aucun `sigma`, aucun `cross` |
| C5 non scalaire-réécrivable | ne se réduit pas à `‖z‖ = 1` par réécriture |
| C6 purement premier | aucun terme de type `ℂ`, aucun zéro, aucune hauteur |
| C7 pas une identité | le second conjoint est ce qui l'empêche d'être vide |

---

## 2. Comparaison avec `ChebyshevExponentFamily` — compilée

```lean
idealTerminalObject_iff :
  IdealTerminalObject ↔ (ChebyshevExponentFamily ∧ ∀ θ, 1/2 < θ → ChebyshevExponentGivesLogDerivBound θ)

idealTerminalObject_imp_chebyshevExponentFamily : IdealTerminalObject → ChebyshevExponentFamily
idealTerminalObject_of_family_and_bridge : ChebyshevExponentFamily → pont → IdealTerminalObject
```

**Résultat de la comparaison.** L'objet idéal EST `ChebyshevExponentFamily` plus le pont,
ni plus ni moins. La projection à sept contraintes n'a donc pas produit un objet nouveau :
elle a produit la preuve qu'aucun objet nouveau n'était disponible dans le corpus. C'est un
résultat de comparaison, pas un échec de construction.

---

## 3. La fermeture, complète

```lean
riemannHypothesis_of_idealTerminalObject (h : IdealTerminalObject) : RiemannHypothesis
```

Une seule prémisse. Le fait de bande est déchargé par `Round26EC.nontrivialZeroInStrip_holds`,
la réflexion par l'équation fonctionnelle, l'amplification `|d| ≤ ε ∀ ε > 0` par
`defect_le_all_pos_eq_zero`. Toute la chaîne aval est celle de `Round26DZ`.

---

## 4. LA MESURE — pourquoi « ça ferme » n'est pas « c'est prouvé »

Une fermeture compilée existait déjà en `Round26DZ.riemannHypothesis_of_chebyshevFamily`.
Compiler `A → RH` ne prouve rien tant que `A` n'est pas habité : c'est la discipline TDD du
projet (`CLAUDE.md`, étape 4 — « REAL OBJECT REPLACES FALSE INTERFACE »).

Le seul critère valide est l'existence d'un théorème dont l'ÉNONCÉ est `RiemannHypothesis`,
sans hypothèse. La sonde `TEST_DECISIF_10DL.txt` le teste et donne :

```text
error: don't know how to synthesize placeholder for argument `left`
  case source ⊢ ∀ (θ : ℝ), 1 / 2 < θ → ChebyshevErrorExponent θ
error: don't know how to synthesize placeholder for argument `right`
  case bridge ⊢ ∀ (θ : ℝ), 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ
```

* `?source` est `ψ(x) − x = O(x^{1/2+ε})` — la forme classique de RH elle-même.
* `?bridge` est le maillon dont `Round26DV` a compilé le majorant intégrable
  (`chebyshevError_mellin_majorant`, E1a) et isolé les deux pièces manquantes : E1b
  l'identité de Mellin `−ζ'/ζ(s) = s/(s−1) + s·M_E(s)` sur `Re s > 1`, E1c le prolongement
  analytique avec unicité.

Balayage du dépôt : `grep -rnE "^theorem [A-Za-z_0-9']+ *: *RiemannHypothesis"` → AUCUN.
Les 21 théorèmes qui concluent `RiemannHypothesis` prennent tous au moins une hypothèse.

### Précaution d'audit

La documentation §4 du module contenait initialement un pseudo-code commençant par
`theorem unconditional_rh : RiemannHypothesis :=`. Placé dans un commentaire, il était
inoffensif pour Lean mais aurait été capté par un `grep` d'audit et pris pour une preuve
inconditionnelle. Il a été réécrit sans le mot-clé `theorem`, avec un avertissement
explicite et la sortie d'erreur réelle en regard. Le balayage ci-dessus est donc propre.

---

## 5. Objets écartés au cours de ce tour, avec preuve

* **`TowerGrammarIsometry`** — n'existe pas. Zéro occurrence dans l'arbre ; `git log --all
  -S"TowerGrammarIsometry"` vide, donc il n'a jamais existé dans aucune branche ni aucun
  commit supprimé.
* **Isométries partielles de 10CZ** — existent, et portent bien sur le transport et non sur
  `sigma`. Mais `Round26DT.scalar_partialIsometry_iff` compile leur collapse : pour TOUTE
  `τ` avec `τ τᴴ τ = τ`, dans TOUT type d'indices, `z • τ` est une isométrie partielle ssi
  `‖z‖ = 1`. Le rang 1, la norme d'opérateur, les idempotents et la loi de composition
  n'interviennent pas dans la preuve. `scalarBlock_partialIsometry_iff_critical` donne le
  détecteur explicite `↔ ρ.re = 1/2`. Le tour 10DJ ferme la dernière échappatoire : le
  carrier construit depuis le vrai zéro est de type `ℕ → ℂ`, donc scalaire par TYPE.
* **`LEMMA-T-SPECTRAL-RIGIDITY`** — existe depuis juillet (`Basic.lean`,
  `CompleteStateCirculation`, `PrimeZeroIntertwining`, `OfflineZeroIncompatibility`). C'est
  bien la forme ADDITIVE/logarithmique (`E_{T,w}(U) ≤ C_ε e^{εU}`, sous-exponentialité en
  `U = log x`) de ce que `LoopPowerBoundedAt` dit multiplicativement — pas un cousin plus
  fort : les deux se réduisent à `d ≤ 0`. Le dépôt l'annote lui-même partout « NON prouvée,
  de force RH via le Théorème E », et il est consommé comme hypothèse dans
  `Round26AL.critical_line_of_channel_and_rest_subexponential`.
