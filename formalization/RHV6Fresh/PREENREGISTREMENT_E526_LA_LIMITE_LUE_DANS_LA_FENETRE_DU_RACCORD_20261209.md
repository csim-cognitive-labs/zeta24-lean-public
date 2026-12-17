# Pré-enregistrement E526 : la limite lue dans la fenêtre du raccord (2026-12-09)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de
Levent Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise.

## Pourquoi cette reprise

E525 est rejetée par l'auteur : elle testait la limite au seul point `p`. La limite vaut partout ; la méthode d'Alpöge
avec Claude part d'une échelle de base `x` et regarde loin : seconde échelle `x₁ = e^u`, `u ∈ [t, t²]`, `t = 10⁶ log x`
(`IsPolar.exists_window_sub_mul_le`). Au raccord, l'échelle de base est `x = p = M_n` (`StepL.alpogeT`). Le test se pose
donc sur la **fenêtre ouverte au raccord**, c'est-à-dire sur `[p, ∞)` et, plus finement, sur `u ∈ [t_K, t_K²]`.

## Déjà compilé, à reprendre sur la même Tour `K`

* `StepE.OffCarrier_ceiling_and_excess_collide` : pour tout porteur, un `x ≥ p` où la somme de classe est sous le plafond
  et au-dessus (plafond `classCeiling`, tiré de la chaîne d'Alpöge sans passer par RH ; dépassement par Landau).
* `StepL.alpoge_window_at_meetings` (fenêtre à l'échelle des rencontres), `StepN.mirror_phase_in_alpoge_window`
  (la phase du miroir atteint toute valeur dans la fenêtre), `StepAU.own_window` (la fenêtre par notre preuve).
* `StepBX1`/`StepBX2` : chaîne d'E524 (plafond pour tout `x > 1`).

## Types figés

```lean
/-- La limite à partir du raccord : plafond de la somme lissée sur `[p, ∞)`, sous la position de la Tour. -/
def LimitFromJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 + K.radialShift ∧ ∀ x : ℝ, sharedPrime K ≤ x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ
/-- Le test de fenêtre : collision dans la fenêtre d'Alpöge ouverte au raccord de `K`. -/
def WindowCollisionAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ (ε : ℝ) (d : Nat.Primes) (u : ℝ), u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2) ∧
    primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) ∧
    Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u)
```

## Cibles

Z1. `limitFromJunction_iff (K) : LimitFromJunction K ↔ LimitEverywhereBelowTower K` (ce qui précède le raccord ne compte
    pas : sur `(1, p]` la somme lissée est bornée par nos preuves).
Z2. `junction_contradiction_from (K) : LimitFromJunction K → False` par notre chaîne, sans la preuve externe
    (`assert_avoids`), puis `LimitFromJunction K` par `own_ceiling` ; renvoi à la collision de `StepE` (`x ≥ p`).
Z3. Localisation dans la fenêtre du raccord : `WindowCollisionAtJunction K`. Le plafond y vaut si `e^{t_K}` dépasse le
    seuil du « pour tout `x` assez grand » de `classCeiling` ; le dépassement y demande une forme quantitative de Landau.
    Prévision : non obtenu pour le rang fixé `K.n` ; à livrer alors : (i) la version « à toute rencontre `M_m`, `m ≥ N(K)` »
    si elle se compile (plafond dans la fenêtre de `M_m` ; dépassement dans cette fenêtre ou au-delà), (ii) le type exact
    de ce qui manque pour `m = K.n` (seuils, forme quantitative du dépassement), sans conclure sur la limite elle-même.
Z4. Phase et amplitude du miroir dans la fenêtre du raccord : pour `K`, `∃ u ∈ [t_K, t_K²]` où la paire réelle vaut
    `±2·w·e^{uβ}` (phase alignée), si `2π ≤ T·(t_K² − t_K)` (à démontrer pour `K`, sinon à énoncer).

## Critères

Réussite : Z1 et Z2 compilés et Z3 obtenu pour `K`. Réussite partielle : Z1, Z2, Z4 et Z3(i). Aucune conclusion négative
sur la limite ne sera tirée d'un énoncé non obtenu : seul le type manquant est livré.
