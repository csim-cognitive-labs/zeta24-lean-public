/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ScaleRigidity

/-!
# Round 16 corrigé — relations immuables et restriction canonique

Les quatre objets `τ₁₁`, `τ₁₅`, `τ₅₁`, `τ₅₅` ne sont pas des actions qui
transforment un nombre premier ou un état arithmétique. Ils étiquettent la
relation fixe entre deux nombres premiers consécutifs selon leurs résidus
modulo 6.

Le changement de périmètre est une restriction/extension d'un unique objet
canonique global. Toute donnée déjà présente — position, premier, écart,
relation, famille et contribution à T — reste identique.
-/

namespace RhGap

/-- Les deux états premiers au-delà des cas initiaux. -/
inductive PrimeState16 where
  | one
  | five
  deriving DecidableEq, Repr, Fintype

/-- Les quatre relations primitives exhaustives. Ce sont des étiquettes, pas
    des transformations d'un état. -/
inductive PrimeRelation16 where
  | r11
  | r15
  | r51
  | r55
  deriving DecidableEq, Repr, Fintype

/-- État source de la relation. -/
def PrimeRelation16.source : PrimeRelation16 → PrimeState16
  | .r11 => .one
  | .r15 => .one
  | .r51 => .five
  | .r55 => .five

/-- État cible de la relation. -/
def PrimeRelation16.target : PrimeRelation16 → PrimeState16
  | .r11 => .one
  | .r15 => .five
  | .r51 => .one
  | .r55 => .five

/-- Toute paire d'états possède exactement une étiquette relationnelle. -/
theorem four_relations_complete16 (s t : PrimeState16) :
    ∃! τ : PrimeRelation16, τ.source = s ∧ τ.target = t := by
  cases s <;> cases t
  · refine ⟨.r11, by simp [PrimeRelation16.source, PrimeRelation16.target], ?_⟩
    intro τ h
    cases τ <;> simp [PrimeRelation16.source, PrimeRelation16.target] at h ⊢
  · refine ⟨.r15, by simp [PrimeRelation16.source, PrimeRelation16.target], ?_⟩
    intro τ h
    cases τ <;> simp [PrimeRelation16.source, PrimeRelation16.target] at h ⊢
  · refine ⟨.r51, by simp [PrimeRelation16.source, PrimeRelation16.target], ?_⟩
    intro τ h
    cases τ <;> simp [PrimeRelation16.source, PrimeRelation16.target] at h ⊢
  · refine ⟨.r55, by simp [PrimeRelation16.source, PrimeRelation16.target], ?_⟩
    intro τ h
    cases τ <;> simp [PrimeRelation16.source, PrimeRelation16.target] at h ⊢

/-- Restriction aux `N` premières positions d'un objet canonique global. -/
def CanonicalRestriction16 {α : Type} (N : ℕ) (f : ℕ → α) : Fin N → α :=
  fun i => f i.1

/-- Inclusion canonique d'une petite restriction dans une plus grande. -/
def restrictionEmbedding16 {N M : ℕ} (h : N ≤ M) : Fin N → Fin M :=
  fun i => ⟨i.1, lt_of_lt_of_le i.2 h⟩

/-- Une position déjà présente conserve exactement la même valeur sous toute
    extension de périmètre. -/
theorem canonical_restriction_compatibility16
    {α : Type} (f : ℕ → α) {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M f (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N f i := by
  rfl

/-- Toute composante déterminée position par position (relation, famille,
    pattern local, incrément T) commute avec la restriction. -/
theorem mapped_restriction_compatibility16
    {α β : Type} (f : ℕ → α) (g : α → β)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M (fun n => g (f n)) (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N (fun n => g (f n)) i := by
  rfl

/-- Canal cumulatif canonique déterminé par les incréments fixes. -/
def CanonicalCumulative16 (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range N).sum a

/-- À une position donnée, T est une valeur unique du même canal cumulatif ;
    l'observer dans un périmètre plus grand ne la modifie pas. -/
theorem canonical_T_position_immutable16
    (a : ℕ → ℝ) {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M (CanonicalCumulative16 a)
        (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N (CanonicalCumulative16 a) i := by
  rfl

/-- Une égalité globale entre deux représentations est conservée par toute
    restriction. C'est le transport correct d'un pont premiers–zéros fixe. -/
theorem equality_transports_to_restrictions16
    {α : Type} (primeSide zeroSide : ℕ → α)
    (hbridge : ∀ n, primeSide n = zeroSide n)
    {N M : ℕ} (h : N ≤ M) (i : Fin N) :
    CanonicalRestriction16 M primeSide (restrictionEmbedding16 h i) =
      CanonicalRestriction16 N zeroSide i := by
  exact hbridge i.1

/-- L'extension ne transforme pas les objets déjà connus : elle ajoute seulement
    des positions nouvelles. -/
theorem extension_is_identity_on_known_positions16
    {α : Type} (global : ℕ → α) {N M : ℕ} (h : N ≤ M) :
    ∀ i : Fin N,
      CanonicalRestriction16 M global (restrictionEmbedding16 h i) =
        CanonicalRestriction16 N global i := by
  intro i
  rfl

end RhGap

#print axioms RhGap.four_relations_complete16
#print axioms RhGap.canonical_restriction_compatibility16
#print axioms RhGap.mapped_restriction_compatibility16
#print axioms RhGap.canonical_T_position_immutable16
#print axioms RhGap.equality_transports_to_restrictions16
#print axioms RhGap.extension_is_identity_on_known_positions16
