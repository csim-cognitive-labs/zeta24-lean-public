/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26APFullRigidCoupledGrammar
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar

/-!
# CoupledRigidGrammar — rigidité maîtresse du système zéro-premier

Ce module fixe la colonne vertébrale formelle de la stratégie active.

La découverte structurante du programme n'est pas seulement que les zéros permettent de
recalculer les premiers. C'est l'égalité D'OBJETS COMPLETS

    M^Z = M

et son extension universelle : toute construction déterministe portée par le comptage, les
positions et les gaps reconstruits coïncide avec la même construction sur l'histoire première.

Cette égalité est une rigidité globale : elle force simultanément positions, gaps, transitions,
patterns, familles, bords, ordres, densités, occurrences et méta-patterns du côté reconstruit.
Elle est ici injectée DANS le type actif, en même temps que :

* l'encodage de la source complète des vrais zéros vers CE MÊME bloc ;
* la détermination inverse universelle premiers -> source exacte des zéros ;
* le faisceau complet des rigidités combinatoires, d'ordre, de densité, d'occurrences et de
  méta-pattern porté par `FullRigidCoupledZeroPrimeGrammar`.

Ainsi trois vues qui étaient auparavant dispersées dans plusieurs modules ne peuvent plus
varier indépendamment :

  source complète des zéros
       -> encodeZeroGrammar
       = M^Z
       = M rigide
       -> détermine exactement la source des zéros.

Aucune nouvelle hypothèse de recherche n'est introduite. L'instance canonique est construite
exclusivement avec des théorèmes déjà présents dans le dépôt.
-/

noncomputable section

open Complex Finset BigOperators

namespace RhGap

/-- **Organisme grammatical actif maximal.** `full` porte toutes les rigidités 10AO/10AP ;
les trois champs suivants injectent explicitement les égalités bidirectionnelles qui font de
`M^Z = M` une rigidité intrinsèque plutôt qu'un théorème extérieur. -/
structure CoupledRigidGrammar (T : ℝ) (n K : ℕ) where
  full : FullRigidCoupledZeroPrimeGrammar T n K

  /-- **Rigidité maîtresse M^Z = M.** Le bloc complet reconstruit depuis les zéros EST le
  bloc premier du même organisme. Toutes les projections du bloc sont donc simultanément
  fixées par une seule égalité de structure. -/
  reconstructed_block_eq_prime :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K
      = full.core.prime.block

  /-- La vue issue directement de la source complète des vrais zéros et la vue reconstruite
  `M^Z` sont elles aussi LE MÊME objet. Il n'existe donc pas deux pipelines zéro->premier
  pouvant diverger silencieusement. -/
  zero_source_encoding_eq_reconstructed_block :
    encodeZeroGrammar canonicalZetaZeroSource n K
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K

  /-- **Rigidité inverse premiers -> zéros.** Toute continuation déterminée par le produit
  d'Euler des premiers possède exactement la source canonique de zéros, membres ET
  multiplicités. Cette loi est universelle en `F` et ne contient aucune hypothèse RH. -/
  prime_history_determines_zero_source :
    ∀ (F : ℂ → ℂ), IsPrimeDeterminedZetaContinuation F →
      primeDeterminedZeroSource F = canonicalZetaZeroSource

/-- Construction canonique du système maximal. Toutes les obligations sont déchargées par
les théorèmes universels déjà compilés ; aucun champ n'est postulé. -/
def canonicalCoupledRigidGrammar
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n) : CoupledRigidGrammar T n K where
  full := canonicalFullRigidCoupledZeroPrimeGrammar T n K hn

  reconstructed_block_eq_prime := by
    have h := zero_completeGrammarBlock_eq_prime_completeGrammarBlock n K
    simpa [canonicalFullRigidCoupledZeroPrimeGrammar,
      canonicalRigidCoupledZeroPrimeGrammar, canonicalRigidPrimeGrammarBlock] using h

  zero_source_encoding_eq_reconstructed_block := by
    calc
      encodeZeroGrammar canonicalZetaZeroSource n K
          = completeGrammarBlockOf piCount p gnat n K :=
        encodeZeroGrammar_canonical_eq_prime_grammar n K
      _ = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K :=
        (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n K).symm

  prime_history_determines_zero_source := by
    intro F hF
    exact primeDeterminedZeroSource_eq_canonical F hF

/-- `M^Z = M` directement extractible de tout organisme grammatical actif. -/
theorem CoupledRigidGrammar.MZ_eq_M
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K
      = G.full.core.prime.block :=
  G.reconstructed_block_eq_prime

/-- L'encodeur de la source complète et `M^Z` sont la même vue. -/
theorem CoupledRigidGrammar.zero_source_encoding_eq_MZ
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K) :
    encodeZeroGrammar canonicalZetaZeroSource n K
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K :=
  G.zero_source_encoding_eq_reconstructed_block

/-- Composition compacte : la source complète des zéros encode directement le bloc premier
rigide du même organisme, mais cette fois la preuve passe explicitement par `M^Z`. -/
theorem CoupledRigidGrammar.zero_source_encoding_eq_M
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K) :
    encodeZeroGrammar canonicalZetaZeroSource n K = G.full.core.prime.block := by
  rw [G.zero_source_encoding_eq_reconstructed_block, G.reconstructed_block_eq_prime]

/-- Toute fonction déterministe du triplet `(count, position, gap)` est rigidement identique
sur `M^Z` et `M`. Cette conséquence est intrinsèque au même organisme. -/
theorem CoupledRigidGrammar.any_count_position_gap_object_eq
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K)
    {α : Type} (H : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) :
    H zerosPrimeCount zerosPrimePosition zerosPrimeGap = H piCount p gnat :=
  G.full.universal_count_position_gap_transport H

/-- La détermination inverse premiers->source complète des zéros est elle aussi directement
extractible de l'organisme. -/
theorem CoupledRigidGrammar.primes_determine_zero_source
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K)
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    primeDeterminedZeroSource F = canonicalZetaZeroSource :=
  G.prime_history_determines_zero_source F hF

/-- Sous hypothèse hors ligne, le MÊME organisme porte simultanément le gap nul de hauteur,
`M^Z=M`, le faisceau complet des rigidités premières et la détermination inverse des zéros.
Ce théorème expose l'état exact avant la contradiction finale ; il n'affirme pas encore RH. -/
theorem CoupledRigidGrammar.offline_snapshot
    {T : ℝ} {n K : ℕ} (G : CoupledRigidGrammar T n K)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    (∃ g ∈ G.full.core.zeroGaps, g = 0) ∧
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n K
      = G.full.core.prime.block) :=
  ⟨G.full.offline_forces_zero_gap hoff, G.reconstructed_block_eq_prime⟩

#print axioms RhGap.canonicalCoupledRigidGrammar
#print axioms RhGap.CoupledRigidGrammar.MZ_eq_M
#print axioms RhGap.CoupledRigidGrammar.zero_source_encoding_eq_M
#print axioms RhGap.CoupledRigidGrammar.any_count_position_gap_object_eq
#print axioms RhGap.CoupledRigidGrammar.primes_determine_zero_source
#print axioms RhGap.CoupledRigidGrammar.offline_snapshot

end RhGap
