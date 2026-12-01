/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.InvariantTransport

/-!
# Round 17 terminal — invariabilité canonique et translation effective premiers–zéros

Le changement de périmètre est uniquement la restriction d'un objet global fixe.
Un premier, sa position, son écart, sa relation, sa famille, son pattern et sa
contribution au canal T ne sont jamais transformés.

Le pont premiers–zéros conserve la même identité sous restriction. La clôture
terminale utilise ensuite directement l'action exacte d'échelle sur un mode de
zéro, déjà formalisée dans `Basic.lean` :

`|λ_ρ(a)| = exp(a (Re ρ - 1/2))`.

Aucun contre-exemple générique sans rapport avec le canal arithmétique–spectral
n'est conservé dans ce module terminal.
-/

namespace RhGap

/-- Une donnée canonique complète attachée à une position première. -/
structure CanonicalPrimeDatum17 where
  position : ℕ
  prime : ℕ
  nextPrime : ℕ
  gap : ℕ
  source : PrimeState16
  target : PrimeState16
  relation : PrimeRelation16
  familyCode : ℕ
  tIncrement : ℝ

/-- Toutes les coordonnées d'une position déjà connue sont strictement identiques
    dans une observation plus grande du même objet global. -/
theorem canonical_prime_datum_immutable17
    (global : ℕ → CanonicalPrimeDatum17)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M global (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N global i := by
  rfl

/-- La position d'un premier est immuable sous extension du périmètre. -/
theorem prime_position_immutable17
    (global : ℕ → CanonicalPrimeDatum17)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    (CanonicalRestriction16 M global (restrictionEmbedding16 h i)).position =
      (CanonicalRestriction16 N global i).position := by
  rfl

/-- La relation parmi les quatre relations primitives est immuable. -/
theorem prime_relation_immutable17
    (global : ℕ → CanonicalPrimeDatum17)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    (CanonicalRestriction16 M global (restrictionEmbedding16 h i)).relation =
      (CanonicalRestriction16 N global i).relation := by
  rfl

/-- La famille est immuable sous extension. -/
theorem prime_family_immutable17
    (global : ℕ → CanonicalPrimeDatum17)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    (CanonicalRestriction16 M global (restrictionEmbedding16 h i)).familyCode =
      (CanonicalRestriction16 N global i).familyCode := by
  rfl

/-- L'incrément canonique de T attaché à la position est immuable. -/
theorem T_increment_immutable17
    (global : ℕ → CanonicalPrimeDatum17)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    (CanonicalRestriction16 M global (restrictionEmbedding16 h i)).tIncrement =
      (CanonicalRestriction16 N global i).tIncrement := by
  rfl

/-- Un pont global premiers–zéros déjà établi conserve exactement la même égalité
    sur chaque périmètre restreint. -/
theorem prime_zero_bridge_restriction17
    (primeSide zeroSide : ℕ → ℝ)
    (hbridge : ∀ n, primeSide n = zeroSide n)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M primeSide (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N zeroSide i := by
  exact hbridge i.1

/-- Forme directe sans nouvelle quantité : si l'invariance transportée fournit
    le module spectral `≤ 1` à une échelle positive, la réduction Round 9 déjà
    prouvée et la symétrie fonctionnelle ferment la ligne critique. -/
theorem translated_scale_invariance_closes_RH17
    (Z : Set ℂ) (a : ℝ) (ha : 0 < a)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z)
    (hinv : ∀ ρ ∈ Z, Real.exp (a * (ρ.re - 1 / 2)) ≤ 1) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  RH_from_density_order_scale_rigidity Z a ha hsym hinv

end RhGap

#print axioms RhGap.canonical_prime_datum_immutable17
#print axioms RhGap.prime_position_immutable17
#print axioms RhGap.prime_relation_immutable17
#print axioms RhGap.prime_family_immutable17
#print axioms RhGap.T_increment_immutable17
#print axioms RhGap.prime_zero_bridge_restriction17
#print axioms RhGap.translated_scale_invariance_closes_RH17
