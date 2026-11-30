# Tour 10DC — Quatre hypothèses pour le pont manquant, et le verrou unique

Modules : `Round26DWResidueThresholdBridge.lean` (5 théorèmes) ·
`Round26DXSingleLockThreeFormulations.lean` (5 théorèmes).
0 sorry, 0 admit, aucun axiome nouveau, `FULL_BUILD` exit 0.

---

## 0. L'état scientifique, vérifié par théorème

```text
algèbre grammaticale première :  ‖τ‖ = 1,  τ τ* τ = τ
        ⇓
UNE SOUDURE TRUE-ZERO MANQUE          ← l'unique flèche non démontrée
        ⇓
A = z·τ,  |z| = r^(−d)
        ⇓
A A* A = r^(−2d) · A                  ← compilé : smul_mul_conjTranspose_mul (DT)
        ⇓
préservation de la rigidité ⇒ r^(−2d) = 1 ⇒ d = 0 ⇒ Re ρ = 1/2
                                      ← compilé : scalar_partialIsometry_iff (DT)
```

Toute la cascade sous la soudure est compilée. Seule la soudure manque.

## 0.bis — Les trois formulations sont UN SEUL verrou (prouvé, pas affirmé)

```lean
single_lock_three_formulations (hτ : τ ≠ 0) (hpi : τ * τᴴ * τ = τ) (hMN : M < N) (ρ : ℂ) :
    (A A* A = A)  ↔  (PrimeChannelEnergyBounded ρ
                       ∧ TowerTransportBounded (fun n => twistedTowerCharacter n ρ))
```

Les deux réciproques manquantes ont été fournies :

```lean
primeChannelEnergyBounded_iff_critical : PrimeChannelEnergyBounded ρ ↔ ρ.re = 1/2
towerTransportBounded_iff_critical     : TowerTransportBounded (Q ρ)  ↔ ρ.re = 1/2
```

**Conséquence de méthode.** La flèche `ζ(ρ)=0 ⟹ [l'une des trois formes]` EST RH en ce
point — ce n'est pas un lemme intermédiaire. Ce n'est pas disqualifiant (§17 : une
conclusion équivalente à `Re ρ = 1/2` peut être obtenue depuis `ζ(ρ)=0`, contre-modèle
compilé). La seule question légitime est la **PROVENANCE**.

Les hypothèses ci-dessous sont donc des candidats de provenance pour **l'unique flèche**,
et non des routes concurrentes.

---

## P3 — SEUIL DE RÉSIDU (compilé — gain immédiat sur la cible)

**Ce qui change.** `LogDerivBoundedNear` demandait `‖−ζ'/ζ‖ ≤ C` en tout point d'un
voisinage épointé. C'est plus que nécessaire, car la limite

```text
(w − ρ)·(−ζ'/ζ)(w)  →  −m(ρ),      m(ρ) ∈ ℕ,  m(ρ) ≥ 1
```

porte un ENTIER. Il suffit de franchir le seuil `1` :

```lean
def LogDerivResidueBelowOne (ρ : ℂ) : Prop :=
  ∃ c < 1, ∀ᶠ w in 𝓝[≠] ρ, ‖(w - ρ) * (-logDeriv riemannZeta w)‖ ≤ c

residueBelowOne_forces_ne_zero (h : LogDerivResidueBelowOne ρ) : riemannZeta ρ ≠ 0
```

C'est l'amplification d'intégralité **A2** (Tour 10DA-R), transportée du compteur `W` vers
la multiplicité `m`.

**Et c'est STRICTEMENT plus faible**, par contre-modèle compilé
(`residueThreshold_strictly_weaker`) : `g(w) = 1/(2w)` a un résidu échelonné constant égal
à `1/2 < 1` tout en n'étant bornée sur aucun voisinage épointé de `0`.

```text
LogDerivBoundedNear ρ  ⇒  LogDerivResidueBelowOne ρ  ⇒  riemannZeta ρ ≠ 0
      (10DB)                  (10DC, plus faible)
```

**Statut : ACQUIS.** La cible du programme est désormais le seuil, pas la borne. Tout
travail sur P1/P2/P4 reste valable (`boundedRightOf_imp_residueBelowOneRightOf`).

---

## P1 — MELLIN / ABEL + THÉORÈME D'IDENTITÉ

**Énoncé.**

```lean
def P1_MellinIdentity : Prop :=
  ∀ s : ℂ, 1 < s.re → -logDeriv riemannZeta s = s / (s - 1) + s * mellinChebyshevError s
```

**Décomposition en trois sous-lemmes.**

```text
P1a  identité de Mellin sur Re s > 1, par sommation d'Abel depuis
     -logDeriv riemannZeta s = LSeries ↗Λ s              ← PRODUIT EULÉRIEN
P1b  convergence absolue de M_E pour Re s > θ            ← majorant DÉJÀ COMPILÉ
     (chebyshevError_mellin_majorant : ‖E(x)x^(−s−1)‖ ≤ C x^(θ−σ−1))
P1c  théorème d'identité : les deux membres coïncident sur Re s > 1 (ouvert connexe),
     donc partout où les deux sont définis dans Re s > θ
     ⇒ −ζ'/ζ n'a pas d'autre pôle que s = 1 dans Re s > θ
```

**Actifs du dépôt.** `ZetaLogDerivVonMangoldt:49` (la moitié eulérienne, compilée),
`Mellin.lean`, `ChebyshevThetaAbelBridge.lean`, `PerronPort/EulerMaclaurin.lean`.

**Provenance.** Produit eulérien. **Difficulté.** MEDIUM-HIGH, mais entièrement standard.
**Risque.** P1c exige la connexité et la méromorphie sur le demi-plan — c'est le point
technique réel, pas P1a.

---

## P2 — PERRON SUR UN RECTANGLE FINI

**Énoncé.**

```lean
def P2_PerronRectangleContradiction (θ : ℝ) : Prop :=
  ChebyshevErrorExponent θ → ∀ ρ, riemannZeta ρ = 0 → ρ ≠ 1 → ρ.re ≤ θ
```

**Idée.** Ne pas prolonger. Sur un rectangle borné contenant `ρ` et évitant `s = 1`, la
formule de Perron confronte deux tailles :

```text
résidu en ρ            :  −m·x^ρ/ρ        de taille x^(Re ρ)
majoration de l'erreur :  O(x^θ)
Re ρ > θ  ⇒  contradiction pour x grand.
```

**Actifs du dépôt.** `PerronPort/PerronFormula.lean`, `PerronPort/Rectangle.lean`,
`PerronPort/ResidueCalcOnRectangles.lean`, `ZetaPerronFiniteRectangle`,
`ZetaPerronResidueInterface`, `ZetaPerronAdmissibleHeights`,
`smoothed_riemann_explicit_formula` (10CX, inconditionnelle, hypothèse unique `1 < x`).

**Provenance.** Calcul de résidus. **Avantage décisif sur P1** : évite le prolongement
analytique global — tout se passe en région bornée, ce pour quoi `PerronPort` a été porté.
**Difficulté.** MEDIUM-HIGH ; l'infrastructure existe déjà.
**Risque.** Le contrôle des côtés horizontaux du rectangle exige des hauteurs admissibles —
`ZetaPerronAdmissibleHeights` et `ZetaQuantitativeGoodHeightsP4_4b` sont là pour ça.

---

## P4 — POSITIVITÉ DU CANAL COMBINÉ ζ · L(·,χ₃)

**Le fait de positivité.** Les coefficients de Dirichlet du canal combiné du dépôt sont

```text
−logDeriv (ζ · L(·,χ₃))(s) = Σ_n Λ(n)·(1 + χ₃(n))·n^(−s),      χ₃(n) ∈ {0, ±1}
⇒  coefficients  Λ(n)·(1 + χ₃(n))  ≥  0      TOUJOURS.
```

**Énoncé.**

```lean
def P4_CombinedChannelPositivity (θ : ℝ) : Prop := LogDerivResidueBelowOneRightOf θ
```

**Ce qui la distingue.** Elle **ne consomme PAS l'exposant de Chebyshev** : elle viserait
directement le seuil de résidu P3. C'est le mécanisme classique des régions sans zéro
(l'inégalité `3 + 4cos + cos2 ≥ 0`), et il est **graduable** : il produit des résultats
inconditionnels partiels avant toute clôture.

**Actifs du dépôt.** `Round26DMCombinedChannelDirichlet`,
`Round26DKCombinedChannelNoCancellation` (`meromorphicOrderAt_combinedChannel_eq_neg_one`),
`Round26DLChi3CharacterBridge`, `ZetaRealAxisNonvanishing`.

**Provenance.** Positivité arithmétique — la seule des quatre qui soit intrinsèquement
première. **Difficulté.** HIGH pour `θ = 1/2` ; LOW-MEDIUM pour une région `θ < 1`.

**Avertissement exact, à ne pas perdre.** La forme naïve de Landau ne s'applique PAS ici :
le théorème de Landau exige des coefficients `≥ 0`, or retrancher le pôle `1/(s−1)` donne
les coefficients `Λ(n)(1+χ₃(n)) − 1`, qui ne sont plus signés. C'est l'obstruction
classique, et elle n'est pas levée par la découverte du canal combiné. P4 doit donc passer
par l'inégalité trigonométrique, pas par Landau.

---

## Comparatif

| | provenance | consomme Chebyshev | évite le prolongement | graduable | difficulté | actifs dépôt |
|---|---|---|---|---|---|---|
| **P3** | intégralité de `m` | — | — | — | **ACQUIS** | compilé |
| **P1** | produit eulérien | oui | non | oui | MEDIUM-HIGH | forts |
| **P2** | résidus / Perron | oui | **oui** | oui | MEDIUM-HIGH | **très forts** |
| **P4** | positivité arithmétique | **non** | oui | **oui** | HIGH (θ=1/2) | moyens |

---

## Recommandation

```text
1. P3   ACQUIS — la cible est désormais le seuil de résidu, pas la borne.
2. P2   à tenter en premier : c'est la seule qui évite le prolongement analytique global,
        et PerronPort a été porté exactement pour cela.
3. P1   filet de sécurité : entièrement standard, aucun risque conceptuel, coût en travail.
4. P4   la plus intéressante scientifiquement (provenance première, aucune dépendance à
        Chebyshev, résultats partiels inconditionnels) et la plus difficile à pousser
        jusqu'à θ = 1/2. À explorer pour des régions θ < 1 d'abord.
```

## État

```text
SINGLE_LOCK_THREE_FORMULATIONS_PROVED = true
TRUE_ZERO_WELD                        = OUVERT — unique flèche restante
P3_RESIDUE_THRESHOLD                  = ACQUIS (strictement plus faible, contre-modèle compilé)
P1_MELLIN / P2_PERRON / P4_POSITIVITY = OUVERTS, nommés, prouvés nulle part
DW_COMPILES / DX_COMPILES             = true
FULL_BUILD                            = true   exit 0, 0 error, 0 sorryAx
INDEPENDENT_D_CONSTRAINT_FOUND        = false
RIEMANN_HYPOTHESIS_PROVED             = false
```
