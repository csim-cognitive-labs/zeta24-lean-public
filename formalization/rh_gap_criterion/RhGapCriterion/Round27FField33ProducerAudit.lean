/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round27EFiberedPartnershipTDD

/-!
# Round 27-F — audit du producteur de la 33e propriété sur l'architecture réimplémentée

Ce module exécute le §5 du cahier de charges : rechercher, sur l'architecture corrigée, une
loi NONTERMINALE produisant `field33`. Chaque loi candidate est testée par un THÉORÈME, pas
par un commentaire.

Aucune loi n'est supposée. Les résultats de ce module sont, dans leur intégralité, soit des
théorèmes prouvés, soit des équivalences terminales explicitement identifiées.

## Ce que le module établit

1. **TEST OFFLINE-MODEL** — toutes les surfaces opératorielles du TDD valent en un point
   complexe LIBRE, et `field33` y échoue exactement hors de la ligne critique. Les surfaces
   28–32 et 21–23 ne peuvent donc rien produire.
2. **THÉORÈME DE SÉPARATION** — dériver `field33` des 32 surfaces est EXACTEMENT prouver RH.
3. **Q1–Q6** — les six classes de lois intrinsèques listées par le cahier des charges sont
   prouvées, puis classées : cinq `GENERIC_CONTROL` (vraies inconditionnellement, donc sans
   force terminale), une `TERMINAL_REFORMULATION`.
4. **MÉTA-NO-GO** — toute loi `Q` prouvable inconditionnellement produit `field33` si et
   seulement si RH est vraie. C'est le critère exact que doit franchir un producteur.
-/

open Complex Matrix Finset

noncomputable section

namespace RhGap

/-! ## §1 — TEST OFFLINE-MODEL : une cellule orientée en un point complexe LIBRE

Aucune zerohood, aucune contrainte sur la partie réelle. -/

/-- **Le modèle de cellule hors ligne.** Un point complexe arbitraire et un bloc arbitraire.
Il n'existe aucune contrainte : le modèle est habité pour tout `(z, B)`. -/
structure OffLineCellModel where
  /-- Un point complexe LIBRE — pas un zéro, pas de contrainte radiale. -/
  point : ℂ
  /-- Un bloc premier sélectionné arbitraire. -/
  block : SelectedPrimeBlock

/-- Le modèle hors ligne existe pour tout point du plan et tout bloc. -/
theorem offLineCellModel_exists (z : ℂ) (B : SelectedPrimeBlock) :
    ∃ M : OffLineCellModel, M.point = z ∧ M.block = B :=
  ⟨⟨z, B⟩, rfl, rfl⟩

namespace OffLineCellModel

variable (M : OffLineCellModel)

/-- Transport de la cellule libre. -/
def transport : Matrix (Fin 2) (Fin 2) ℂ := BlockCrossTransport M.block M.point

/-- Opérateur de la cellule libre. -/
def operator : Matrix (Fin 2) (Fin 2) ℂ := BlockCrossOperator M.block M.point

/-- Surface 23 (phase de hauteur commune) — vraie en un point LIBRE. -/
theorem commonHeightPhase :
    blockHeightPhase M.block (1 - (starRingEnd ℂ) M.point).im
        = blockHeightPhase M.block M.point.im
      ∧ blockHeightPhase M.block M.point.im ≠ 0
      ∧ M.operator = (blockHeightPhase M.block M.point.im)⁻¹ • M.transport :=
  ⟨by simp, blockHeightPhase_ne_zero _ _, rfl⟩

/-- Surface 26/27 (défaut radial) — vraie en un point LIBRE. -/
theorem radialDefect :
    M.operator = blockRadialCrossOperator M.block (M.point.re - 1 / 2) :=
  blockCrossOperator_eq_radial _ _

/-- Surface 28 (réciprocité réfléchie) — vraie en un point LIBRE. -/
theorem reflectionReciprocity : M.operator 0 1 * M.operator 1 0 = 1 :=
  blockCrossOperator_offdiag_product_eq_one _ _

/-- Surface 29 (involution) — vraie en un point LIBRE. -/
theorem involution : M.operator * M.operator = 1 := by
  have h := blockCrossOperator_sq_eq_one M.block M.point
  rwa [pow_two] at h

/-- Surface 30 (adjoint) — vraie en un point LIBRE. -/
theorem adjoint :
    (M.operator)ᴴ = !![0, ((M.block.ratio ^ (M.point.re - 1 / 2) : ℝ) : ℂ);
                       ((M.block.ratio ^ (-(M.point.re - 1 / 2)) : ℝ) : ℂ), 0] :=
  blockCrossOperator_conjTranspose _ _

/-- Surfaces 31/32 (`T T†` et `T† T`) — vraies en un point LIBRE. -/
theorem ttStar_and_tStarT :
    M.operator * (M.operator)ᴴ
        = !![((M.block.ratio ^ (-(2 * (M.point.re - 1 / 2))) : ℝ) : ℂ), 0;
             0, ((M.block.ratio ^ (2 * (M.point.re - 1 / 2)) : ℝ) : ℂ)]
      ∧ (M.operator)ᴴ * M.operator
        = !![((M.block.ratio ^ (2 * (M.point.re - 1 / 2)) : ℝ) : ℂ), 0;
             0, ((M.block.ratio ^ (-(2 * (M.point.re - 1 / 2))) : ℝ) : ℂ)] :=
  ⟨blockCrossOperator_mul_conjTranspose _ _, blockCrossOperator_conjTranspose_mul _ _⟩

/-- **LE VERDICT DU MODÈLE HORS LIGNE.** `field33` échoue exactement hors de la ligne
critique, alors que TOUTES les surfaces opératorielles ci-dessus restent vraies. Les surfaces
21–23 et 26–32 du TDD n'ont donc aucune force terminale : elles admettent un modèle hors
ligne pour chaque valeur du défaut. -/
theorem field33_fails_offLine (h : M.point.re ≠ 1 / 2) :
    ¬ (M.operator 0 1 = M.operator 1 0) := by
  intro hEq
  exact h ((blockCrossOperator_orientedFidelity_iff_critical M.block M.point).mp hEq)

end OffLineCellModel

/-! ## §2 — THÉORÈME DE SÉPARATION

Les 32 surfaces nonterminales sont prouvées pour TOUT `P`. Elles ne peuvent donc pas produire
la 33e sans que RH soit déjà vraie. -/

/-- **SÉPARATION.** Dériver `field33` de la conjonction des 32 surfaces nonterminales du même
partenariat est EXACTEMENT équivalent à prouver l'hypothèse de Riemann. Aucun réarrangement
des 32 propriétés ne peut donc constituer un producteur. -/
theorem separation_32_cannot_produce_33 :
    ((∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
        FiberedPartnershipTDDMinusFidelity (canonicalLocalizedPartnership ρ B zs zl)
          → (canonicalLocalizedPartnership ρ B zs zl).operator 0 1
            = (canonicalLocalizedPartnership ρ B zs zl).operator 1 0))
      ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    exact (field33_iff_critical (canonicalLocalizedPartnership
      ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0)).mp
      (h ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0
        (fiberedPartnershipTDDMinusFidelity_holds _))
  · intro h ρ B _ _ _
    exact (field33_iff_critical _).mpr
      (h (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2)

/-- **MÉTA-NO-GO.** Toute proposition `Q` prouvable INCONDITIONNELLEMENT produit `field33`
pour tous les partenariats si et seulement si RH est vraie. C'est le critère exact qu'un
producteur doit franchir : il ne suffit pas qu'il soit vrai et non circulaire en apparence ;
s'il est prouvable sans hypothèse, l'implication vers `field33` est déjà RH. -/
theorem unconditional_law_produces_field33_iff_rh (Q : Prop) (hQ : Q) :
    (Q → ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
        (canonicalLocalizedPartnership ρ B zs zl).operator 0 1
          = (canonicalLocalizedPartnership ρ B zs zl).operator 1 0)
      ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    exact (field33_iff_critical _).mp (h hQ ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0)
  · intro h _ ρ B _ _
    exact (field33_iff_critical _).mpr
      (h (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2)

/-! ## §3 — Q1 : unicité de la localisation du partenariat

Loi candidate : « deux localisations du partenariat sur le même vrai membre coïncident ». -/

/-- **Q1 — PROUVÉE.** La localisation est unique : le contexte local, le miroir et les deux
carriers d'un partenariat sont entièrement déterminés par son membre. -/
theorem Q1_localization_unique {T : ℝ}
    (P Q : CanonicalLocalizedZeroPrimePartnership T) (hz : Q.zero = P.zero) :
    Q.context.members = P.context.members
      ∧ Q.mirror = P.mirror
      ∧ Q.directCarrier = P.directCarrier
      ∧ Q.reflectedCarrier = P.reflectedCarrier
      ∧ Q.directFiber = P.directFiber
      ∧ Q.reflectedFiber = P.reflectedFiber := by
  have hzc : Q.context.zero = P.context.zero := hz
  have hm : Q.mirror = P.mirror := by
    show Q.defect.mirror = P.defect.mirror
    rw [Q.defect.mirror_eq, P.defect.mirror_eq, Q.defect_zero, P.defect_zero, hzc]
  refine ⟨?_, hm, ?_, ?_, ?_, ?_⟩
  · rw [Q.context.members_eq, P.context.members_eq, hzc]
  · rw [Q.directCarrier_eq, P.directCarrier_eq, hzc]
  · rw [Q.reflectedCarrier_eq, P.reflectedCarrier_eq]
    exact congrArg canonicalCarrier hm
  · rw [Q.directFiber_eq, P.directFiber_eq, hzc]
  · rw [Q.reflectedFiber_eq, P.reflectedFiber_eq, hzc]

/-- **Q1 — même bloc en plus : le transport et l'opérateur coïncident aussi.** -/
theorem Q1_operator_unique {T : ℝ}
    (P Q : CanonicalLocalizedZeroPrimePartnership T)
    (hz : Q.zero = P.zero) (hb : Q.block = P.block) : Q.operator = P.operator := by
  show BlockCrossOperator Q.block (Q.zero : ℂ) = BlockCrossOperator P.block (P.zero : ℂ)
  rw [hb, hz]

/-- **Q1 — CLASSIFICATION `GENERIC_CONTROL`.** L'unicité de la localisation est vraie
inconditionnellement ; par le méta-no-go, elle produirait `field33` si et seulement si RH
était déjà vraie. Elle n'est donc pas un producteur. -/
theorem Q1_is_generic_control :
    ((∀ {T : ℝ} (P Q : CanonicalLocalizedZeroPrimePartnership T),
        Q.zero = P.zero → Q.block = P.block → Q.operator = P.operator)
      → ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
        (canonicalLocalizedPartnership ρ B zs zl).operator 0 1
          = (canonicalLocalizedPartnership ρ B zs zl).operator 1 0)
      ↔ RiemannHypothesis :=
  unconditional_law_produces_field33_iff_rh _ (fun P Q hz hb => Q1_operator_unique P Q hz hb)

/-! ## §4 — Q2 : fidélité/injectivité du transport de la tour -/

/-- **Q2 — PROUVÉE.** Le transport de la tour est injectif sur la différence propre : deux
membres dont les opérateurs coïncident sur le même bloc ont la même position radiale. -/
theorem Q2_transport_injective (B : SelectedPrimeBlock) (z w : ℂ)
    (h : BlockCrossOperator B z = BlockCrossOperator B w) : z.re = w.re := by
  have hentry := congrFun (congrFun h 0) 1
  rw [blockCrossOperator_zero_one, blockCrossOperator_zero_one] at hentry
  have hr : B.ratio ^ (-(z.re - 1 / 2)) = B.ratio ^ (-(w.re - 1 / 2)) := by
    exact_mod_cast hentry
  have := B.rpow_injective hr
  linarith

/-- **Q2 — CLASSIFICATION `GENERIC_CONTROL`.** L'injectivité du transport est vraie pour tout
point du plan : elle ne distingue pas un vrai zéro d'un point générique, et le modèle hors
ligne la satisfait. Elle ne peut donc contraindre aucune position radiale. -/
theorem Q2_holds_offLine (B : SelectedPrimeBlock) (z w : ℂ)
    (h : (OffLineCellModel.mk z B).operator = (OffLineCellModel.mk w B).operator) :
    z.re = w.re :=
  Q2_transport_injective B z w h

/-! ## §5 — Q3 : naturalité sous l'involution miroir -/

/-- **Q3 — PROUVÉE.** La réflexion livre exactement le PRODUIT des deux lectures orientées,
inconditionnellement, pour tout point du plan. -/
theorem Q3_mirror_naturality (B : SelectedPrimeBlock) (z : ℂ) :
    BlockCrossOperator B z 0 1 * BlockCrossOperator B z 1 0 = 1 :=
  blockCrossOperator_offdiag_product_eq_one B z

/-- **Q3 — CLASSIFICATION `GENERIC_CONTROL`, avec sa mesure exacte.** La naturalité miroir
donne le PRODUIT, jamais le RAPPORT ; et le produit vaut `1` même hors ligne. Sur le modèle
hors ligne, le produit vaut `1` alors que `field33` est FAUX : Q3 est donc strictement plus
faible que la 33e propriété. -/
theorem Q3_product_holds_but_field33_fails (M : OffLineCellModel) (h : M.point.re ≠ 1 / 2) :
    (M.operator 0 1 * M.operator 1 0 = 1) ∧ ¬ (M.operator 0 1 = M.operator 1 0) :=
  ⟨M.reflectionReciprocity, M.field33_fails_offLine h⟩

/-! ## §6 — Q4 : loi d'assemblage entrée–pivot–sortie du même bloc -/

/-- **Q4 — PROUVÉE, ET AVEUGLE AU MEMBRE.** L'holonomie grammaticale du bloc — donc toute la
loi d'assemblage entrée/pivot/sortie et tout retour grammatical — ne dépend QUE des ancrages.
Deux partenariats du même bloc portant deux membres différents ont exactement la même
holonomie grammaticale. La loi d'assemblage ne transporte aucune information sur le membre :
elle ne peut donc pas contraindre la différence propre. -/
theorem Q4_grammatical_assembly_is_member_blind {T T' : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T)
    (Q : CanonicalLocalizedZeroPrimePartnership T')
    (hb : Q.block = P.block) :
    (∏ n ∈ Finset.Ico Q.block.pStart Q.block.pEnd, (1 - 2 * cross n))
      = (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n)) := by
  rw [hb]

/-- **Q4 — la même cécité, sous forme de valeur explicite.** L'holonomie grammaticale du bloc
est le produit des deux signes d'ancrage : une donnée purement première, sans hauteur, sans
position radiale, sans orientation. -/
theorem Q4_grammatical_assembly_value {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
      = sigma P.block.pStart * sigma P.block.pEnd :=
  P.tdd_grammarComposition

/-! ## §7 — Q5 : compatibilité des deux orientations du même partenariat -/

/-- **Q5 — TERMINAL_REFORMULATION.** Demander directement que les deux orientations du même
partenariat soient compatibles EST déjà demander RH. Ce n'est donc pas une loi antérieure. -/
theorem Q5_two_orientation_compatibility_iff_rh :
    (∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
        (canonicalLocalizedPartnership ρ B zs zl).transport 0 1
          = (canonicalLocalizedPartnership ρ B zs zl).transport 1 0)
      ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    have hP := h ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0
    refine (field33_iff_critical (canonicalLocalizedPartnership
      ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0)).mp ?_
    show BlockCrossOperator _ _ 0 1 = BlockCrossOperator _ _ 1 0
    simp only [BlockCrossOperator, Matrix.smul_apply]
    exact congrArg _ hP
  · intro h ρ B _ _
    have hre : (ρ : ℂ).re = 1 / 2 := h (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2
    change BlockCrossTransport B (ρ : ℂ) 0 1 = BlockCrossTransport B (ρ : ℂ) 1 0
    rw [blockCrossTransport_zero_one, blockCrossTransport_one_zero,
      towerCharacter_block_self, towerCharacter_block_reflected, hre]
    norm_num

/-! ## §8 — Q6 : persistance/injectivité du `MirrorPairDefect` -/

/-- **Q6 — PROUVÉE.** Le défaut du couple miroir persiste intégralement à travers la tour :
il est recouvrable depuis l'opérateur du partenariat. -/
theorem Q6_defect_persistence {T : ℝ}
    (P Q : CanonicalLocalizedZeroPrimePartnership T)
    (hb : Q.block = P.block) (h : Q.operator 0 1 = P.operator 0 1) :
    Q.defect.radial = P.defect.radial :=
  P.radial_defect_recovered_from_operator Q hb h

/-- **Q6 — CLASSIFICATION `GENERIC_CONTROL`.** La persistance du défaut est une propriété du
transport, vraie pour toute valeur du défaut. Elle certifie que rien n'est perdu ; elle
n'interdit aucune valeur. Le modèle hors ligne en est le témoin : le défaut y persiste
parfaitement tout en étant non nul. -/
theorem Q6_persistence_compatible_with_nonzero_defect
    (B : SelectedPrimeBlock) (d : ℝ) :
    ∃ M : OffLineCellModel, M.block = B ∧ M.point.re - 1 / 2 = d
      ∧ M.operator 0 1 = ((B.ratio ^ (-d) : ℝ) : ℂ) := by
  refine ⟨⟨⟨d + 1 / 2, 0⟩, B⟩, rfl, by simp, ?_⟩
  change BlockCrossOperator B ⟨d + 1 / 2, 0⟩ 0 1 = _
  rw [blockCrossOperator_zero_one]
  norm_num

/-! ## §9 — synthèse machine de l'audit

Aucune des six classes de lois intrinsèques listées par le cahier des charges ne produit la
33e propriété. Les cinq lois prouvées inconditionnellement retombent sur le méta-no-go ; la
sixième est déjà terminale. -/

/-- **SYNTHÈSE DE L'AUDIT, compilée.** Les cinq lois intrinsèques Q1, Q2, Q3, Q4, Q6 sont
simultanément vraies, et la 33e propriété reste néanmoins équivalente à la criticité. La
conjonction des lois intrinsèques du partenariat n'est donc pas un producteur. -/
theorem audit_synthesis {T : ℝ} (P : CanonicalLocalizedZeroPrimePartnership T) :
    ((∀ (Q' : CanonicalLocalizedZeroPrimePartnership T),
        Q'.zero = P.zero → Q'.block = P.block → Q'.operator = P.operator)
      ∧ (∀ z w : ℂ, BlockCrossOperator P.block z = BlockCrossOperator P.block w → z.re = w.re)
      ∧ (P.operator 0 1 * P.operator 1 0 = 1)
      ∧ ((∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
          = sigma P.block.pStart * sigma P.block.pEnd)
      ∧ (∀ Q' : CanonicalLocalizedZeroPrimePartnership T,
          Q'.block = P.block → Q'.operator 0 1 = P.operator 0 1 →
            Q'.defect.radial = P.defect.radial))
    ∧ ((P.operator 0 1 = P.operator 1 0) ↔ (P.zero : ℂ).re = 1 / 2) :=
  ⟨⟨fun Q' hz hb => Q1_operator_unique P Q' hz hb,
    fun z w h => Q2_transport_injective P.block z w h,
    P.tdd_reflectionReciprocity,
    P.tdd_grammarComposition,
    fun Q' hb h => Q6_defect_persistence P Q' hb h⟩,
   field33_iff_critical P⟩

/-! ## §10 — le premier énoncé nonterminal réellement absent

Les seules surfaces du TDD qui utilisent réellement la ZEROHOOD sont les surfaces 3, 15 et 25.
Les surfaces 3 et 15 sont des faits d'appartenance ; seule la surface 25 possède un contenu
analytique. Or la surface 25 est une DISJONCTION sur les deux positions radiales : elle est
symétrique dans le couple, donc incapable de séparer les deux orientations.

Le premier énoncé réellement absent est donc le renforcement ORIENTÉ de la surface 25 : la
forme conjonctive aux deux positions de la même fibre. -/

/-- **LE PREMIER ÉNONCÉ NONTERMINAL RÉELLEMENT ABSENT.**

Renforcement conjonctif de la surface 25 : les DEUX positions radiales de la même fibre de
hauteur portent simultanément le pôle simple du canal premier continué. Le dépôt ne possède
ce fait qu'au-delà de la ligne critique (`meromorphicOrderAt_primeGrammarChannel_at_fiberPoint`
exige `1/2 < Re ρ`), donc ni sa preuve ni sa réfutation ne sont disponibles. -/
def SimultaneousTwoPositionPoleLaw : Prop :=
  ∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
    meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint (ρ : ℂ).im (ρ : ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∧ meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint (ρ : ℂ).im (1 - (ρ : ℂ).re)) = ((-1 : ℤ) : WithTop ℤ)

/-- La surface 25 actuelle est strictement plus faible : elle se déduit de la loi simultanée,
alors que l'inverse n'est pas disponible. Cette implication mesure exactement l'écart. -/
theorem simultaneousTwoPositionPoleLaw_implies_surface25
    (H : SimultaneousTwoPositionPoleLaw) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (ρ : ℂ).re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (ρ : ℂ).im (ρ : ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (ρ : ℂ).im (1 - (ρ : ℂ).re)) = ((-1 : ℤ) : WithTop ℤ) :=
  Or.inr (Or.inl (H ρ).1)

/-- Ce que le dépôt possède réellement de la loi simultanée : sa moitié droite, et seulement
STRICTEMENT hors de la ligne critique. Aucun théorème ne l'établit à la ligne critique, donc
`SimultaneousTwoPositionPoleLaw` n'est pas dérivable de RH dans le dépôt : elle n'est PAS
classée nonterminale, elle est classée `UNRESOLVED`. -/
theorem simultaneous_pole_available_only_off_the_line
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ)
      ∧ meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint ρ.im (1 - ρ.re)) = ((-1 : ℤ) : WithTop ℤ) →
      meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ) :=
  fun _ => meromorphicOrderAt_primeGrammarChannel_at_fiberPoint hρ hre

end RhGap

#check @RhGap.OffLineCellModel
#check @RhGap.OffLineCellModel.field33_fails_offLine
#check @RhGap.separation_32_cannot_produce_33
#check @RhGap.unconditional_law_produces_field33_iff_rh
#check @RhGap.Q1_localization_unique
#check @RhGap.Q2_transport_injective
#check @RhGap.Q3_product_holds_but_field33_fails
#check @RhGap.Q4_grammatical_assembly_is_member_blind
#check @RhGap.Q5_two_orientation_compatibility_iff_rh
#check @RhGap.Q6_defect_persistence
#check @RhGap.audit_synthesis
#check @RhGap.SimultaneousTwoPositionPoleLaw

section Certification

#print axioms RhGap.LocalZeroContext.zero_mem_members
#print axioms RhGap.LocalZeroContext.mirror_mem_members
#print axioms RhGap.MirrorPairDefect.projections_never_identified
#print axioms RhGap.MirrorPairDefect.two_le_localContext_card
#print axioms RhGap.blockCrossOperator_orientedFidelity_iff_critical
#print axioms RhGap.decoupled_capture_indices_are_free
#print axioms RhGap.decoupled_primeSide_independent_of_zero_window
#print axioms RhGap.CanonicalLocalizedZeroPrimePartnership.localizes_true_pair
#print axioms RhGap.CanonicalLocalizedZeroPrimePartnership.block_identity
#print axioms RhGap.CanonicalLocalizedZeroPrimePartnership.orientedIndicator_from_primeSide
#print axioms RhGap.CanonicalLocalizedZeroPrimePartnership.defect_two_manifestations
#print axioms RhGap.CanonicalLocalizedZeroPrimePartnership.radial_defect_recovered_from_operator
#print axioms RhGap.fiberedPartnershipTDDMinusFidelity_holds
#print axioms RhGap.riemannHypothesis_of_fiberedPartnershipTDD
#print axioms RhGap.fidelity_is_strictly_necessary_for_partnership
#print axioms RhGap.separation_32_cannot_produce_33
#print axioms RhGap.unconditional_law_produces_field33_iff_rh
#print axioms RhGap.Q5_two_orientation_compatibility_iff_rh
#print axioms RhGap.audit_synthesis

end Certification
