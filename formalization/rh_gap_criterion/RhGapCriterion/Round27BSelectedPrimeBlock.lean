/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EXCanonicalTrueZeroCarrier

/-!
# Round 27-B — le bloc premier sélectionné, ses deux ancrages, et la tour généralisée

Ce module implémente les §§45–52 de la stratégie sémantique et répare le **défaut D** de
l'audit.

## Défaut réparé (audit D)

`FiberedCanonicalZeroPrimePartnership T n k` était générique en `n,k`, mais TOUS ses théorèmes
de carrier utilisaient `toBlockHolonomy 2 4`, c'est-à-dire le bloc fixe `[2,4)`. Un type
générique dont les théorèmes utilisent silencieusement `2,4` est interdit.

L'audit laissait deux issues valides. La première — prouver qu'une loi de sélection associe
`[2,4)` à tout couple zéro — n'existe pas : aucun mécanisme du dépôt ne distingue ce bloc.
Ce module retient donc la **seconde** : les ancrages deviennent des DONNÉES du bloc
sélectionné, et toute la tour, tout le transport et tout l'opérateur sont généralisés à ce
bloc. Le §47 est ainsi implémenté littéralement : « la tour est attachée à deux points réels
de l'histoire première ; les deux branches doivent utiliser exactement les mêmes points. »

## Le résultat structurel de ce module

`blockCrossOperator_orientedFidelity_iff_critical` établit que, pour **tout** bloc admissible,
l'égalité des deux lectures orientées équivaut à `Re ρ = 1/2`. Le choix du bloc est donc
mathématiquement immatériel pour le verrou : ce n'est pas une lacune de la preuve, c'est un
théorème. Cela ferme le défaut D sans inventer une loi de sélection qui n'existe pas.

Aucun champ terminal, aucune hypothèse `Re ρ = 1/2`, aucune normalisation choisie : la phase
de hauteur retirée est celle que les DEUX branches partagent, ce qui est un théorème (§52).
-/

open Real Complex Matrix Finset

noncomputable section

namespace RhGap

/-! ## §1 — le bloc premier sélectionné et ses deux ancrages (§47, §48) -/

/-- **Le bloc premier sélectionné.** Deux ancrages réels de l'histoire première : le rang de
départ `pStart` et la longueur `pLen`. La contrainte `2 ≤ pStart` est celle de la grammaire
première (`prime_mod6_state`), et `0 < pLen` garantit un bloc non dégénéré. -/
structure SelectedPrimeBlock where
  /-- Le premier point d'ancrage : rang de départ dans l'histoire première. -/
  pStart : ℕ
  /-- La longueur du bloc transporté. -/
  pLen : ℕ
  /-- La grammaire première n'est définie qu'à partir du rang `2`. -/
  start_ge_two : 2 ≤ pStart
  /-- Un bloc réel possède au moins une arête. -/
  len_pos : 0 < pLen

namespace SelectedPrimeBlock

variable (B : SelectedPrimeBlock)

/-- Le second point d'ancrage. -/
def pEnd : ℕ := B.pStart + B.pLen

theorem start_lt_end : B.pStart < B.pEnd := by
  have h := B.len_pos
  unfold pEnd; omega

theorem end_ge_two : 2 ≤ B.pEnd := le_trans B.start_ge_two B.start_lt_end.le

/-- Le rapport d'échelle du bloc : le quotient des deux premiers d'ancrage. C'est la seule
donnée numérique que le transport de tour retient du bloc. -/
def ratio : ℝ := (p B.pEnd : ℝ) / (p B.pStart : ℝ)

theorem ratio_pos : 0 < B.ratio :=
  div_pos (p_pos_real _) (p_pos_real _)

/-- **Le rapport d'un bloc réel est strictement plus grand que `1`.** C'est ce qui rend la
lecture radiale du bloc injective, donc capable de porter la différence propre. -/
theorem one_lt_ratio : 1 < B.ratio := by
  have h : (p B.pStart : ℝ) < (p B.pEnd : ℝ) := by
    exact_mod_cast p_strictMono B.start_lt_end
  rw [ratio, lt_div_iff₀ (p_pos_real _), one_mul]
  exact h

theorem log_ratio_pos : 0 < Real.log B.ratio := Real.log_pos B.one_lt_ratio

theorem rpow_pos (x : ℝ) : 0 < B.ratio ^ x := Real.rpow_pos_of_pos B.ratio_pos x

/-- **Injectivité radiale du bloc.** `d ↦ ratio ^ d` est injective pour tout bloc réel : le
bloc TRANSPORTE la différence propre au lieu de la détruire. -/
theorem rpow_injective : Function.Injective (fun x : ℝ => B.ratio ^ x) := by
  intro x y hxy
  simp only at hxy
  have := Real.rpow_natCast
  have hlog : x * Real.log B.ratio = y * Real.log B.ratio := by
    have hx := Real.log_rpow B.ratio_pos x
    have hy := Real.log_rpow B.ratio_pos y
    rw [← hx, ← hy, hxy]
  exact mul_right_cancel₀ (ne_of_gt B.log_ratio_pos) hlog

end SelectedPrimeBlock

/-- Le bloc terminal historiquement utilisé, `[2,4)`. Il n'est plus câblé dans les
théorèmes : c'est une INSTANCE parmi d'autres. -/
def terminalPrimeBlock : SelectedPrimeBlock where
  pStart := 2
  pLen := 2
  start_ge_two := le_refl 2
  len_pos := by norm_num

@[simp] theorem terminalPrimeBlock_pEnd : terminalPrimeBlock.pEnd = 4 := rfl

theorem terminalPrimeBlock_ratio : terminalPrimeBlock.ratio = crossBlockRatio := rfl

/-! ## §2 — phase de hauteur, transport et opérateur du bloc sélectionné -/

/-- La phase de hauteur du bloc sélectionné. Elle ne dépend que de la hauteur et du bloc,
donc elle est COMMUNE aux deux branches du couple miroir (§52). -/
def blockHeightPhase (B : SelectedPrimeBlock) (γ : ℝ) : ℂ :=
  Complex.exp (-(γ * Real.log B.ratio) * Complex.I)

theorem blockHeightPhase_ne_zero (B : SelectedPrimeBlock) (γ : ℝ) :
    blockHeightPhase B γ ≠ 0 := Complex.exp_ne_zero _

theorem blockHeightPhase_terminal (γ : ℝ) :
    blockHeightPhase terminalPrimeBlock γ = crossHeightPhase γ := rfl

/-- **Le transport cross du bloc sélectionné.** Une direction transporte `ρ`, l'autre son
réfléchi `ρ⋆ = 1 − conj ρ`, sur LES MÊMES deux ancrages. -/
def BlockCrossTransport (B : SelectedPrimeBlock) (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, towerCharacter B.ratio ρ;
     towerCharacter B.ratio (1 - (starRingEnd ℂ) ρ), 0]

@[simp] theorem blockCrossTransport_zero_one (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossTransport B ρ 0 1 = towerCharacter B.ratio ρ := by
  simp [BlockCrossTransport]

@[simp] theorem blockCrossTransport_one_zero (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossTransport B ρ 1 0 = towerCharacter B.ratio (1 - (starRingEnd ℂ) ρ) := by
  simp [BlockCrossTransport]

theorem blockCrossTransport_terminal (ρ : ℂ) :
    BlockCrossTransport terminalPrimeBlock ρ = TrueZeroReflectedCrossTransport ρ := rfl

/-- **L'opérateur du bloc sélectionné**, débarrassé de la phase de hauteur commune. -/
def BlockCrossOperator (B : SelectedPrimeBlock) (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (blockHeightPhase B ρ.im)⁻¹ • BlockCrossTransport B ρ

theorem blockCrossOperator_terminal (ρ : ℂ) :
    BlockCrossOperator terminalPrimeBlock ρ = TrueZeroReflectedCrossOperator ρ := rfl

/-- La forme radiale du bloc sélectionné. -/
def blockRadialCrossOperator (B : SelectedPrimeBlock) (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((B.ratio ^ (-d) : ℝ) : ℂ); ((B.ratio ^ d : ℝ) : ℂ), 0]

/-! ### Les deux lectures orientées du même bloc -/

theorem towerCharacter_block_self (B : SelectedPrimeBlock) (ρ : ℂ) :
    towerCharacter B.ratio ρ
      = ((B.ratio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ) * blockHeightPhase B ρ.im := by
  rw [towerCharacter_eq_modulus_mul_phase B.ratio_pos, blockHeightPhase]

theorem towerCharacter_block_reflected (B : SelectedPrimeBlock) (ρ : ℂ) :
    towerCharacter B.ratio (1 - (starRingEnd ℂ) ρ)
      = ((B.ratio ^ (ρ.re - 1 / 2) : ℝ) : ℂ) * blockHeightPhase B ρ.im := by
  rw [towerCharacter_eq_modulus_mul_phase B.ratio_pos, blockHeightPhase]
  congr 2
  · congr 1
    rw [show (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re by simp]
    ring
  · rw [show (1 - (starRingEnd ℂ) ρ).im = ρ.im by simp]

/-- **LA FORME RADIALE DU BLOC SÉLECTIONNÉ, comme THÉORÈME.**

Pour tout bloc admissible, une fois retirée la phase de hauteur que les DEUX branches
partagent, il ne reste que la différence propre `d = Re ρ − 1/2`, lue dans les deux sens. -/
theorem blockCrossOperator_eq_radial (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossOperator B ρ = blockRadialCrossOperator B (ρ.re - 1 / 2) := by
  have hphase : blockHeightPhase B ρ.im ≠ 0 := blockHeightPhase_ne_zero B ρ.im
  rw [BlockCrossOperator, BlockCrossTransport, towerCharacter_block_self,
    towerCharacter_block_reflected, blockRadialCrossOperator]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply] <;>
    field_simp

@[simp] theorem blockCrossOperator_zero_one (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossOperator B ρ 0 1 = ((B.ratio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ) := by
  rw [blockCrossOperator_eq_radial, blockRadialCrossOperator]; simp

@[simp] theorem blockCrossOperator_one_zero (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossOperator B ρ 1 0 = ((B.ratio ^ (ρ.re - 1 / 2) : ℝ) : ℂ) := by
  rw [blockCrossOperator_eq_radial, blockRadialCrossOperator]; simp

/-! ## §3 — LE THÉORÈME D'INDÉPENDANCE DE BLOC

C'est la clôture mathématique du défaut D. Elle remplace la loi de sélection inexistante par
un fait : le verrou ne dépend d'aucun choix de bloc. -/

/-- **La fidélité orientée d'un bloc quelconque équivaut à la criticité.**

Pour TOUT bloc admissible `B`, les deux lectures orientées du même couple coïncident si et
seulement si `Re ρ = 1/2`. Le bloc `[2,4)` n'a donc aucun privilège : le verrou est le même
sur tout bloc. C'est simultanément :

* la réparation du défaut D (plus aucun `2,4` silencieux) ;
* la preuve que la 33e propriété est bien la MÊME propriété quel que soit le bloc sélectionné
  par le partenariat ;
* un contrôle négatif : chercher un bloc « meilleur » ne peut rien produire. -/
theorem blockCrossOperator_orientedFidelity_iff_critical
    (B : SelectedPrimeBlock) (ρ : ℂ) :
    (BlockCrossOperator B ρ 0 1 = BlockCrossOperator B ρ 1 0) ↔ ρ.re = 1 / 2 := by
  rw [blockCrossOperator_zero_one, blockCrossOperator_one_zero]
  constructor
  · intro h
    have hr : B.ratio ^ (-(ρ.re - 1 / 2)) = B.ratio ^ (ρ.re - 1 / 2) := by
      exact_mod_cast h
    have hd : -(ρ.re - 1 / 2) = ρ.re - 1 / 2 := B.rpow_injective hr
    linarith
  · intro h
    rw [h]; norm_num

/-- Conséquence : la fidélité orientée sur un bloc quelconque est équivalente à la fidélité
orientée sur le bloc terminal historique. Aucune information n'est perdue ni gagnée en
changeant de bloc. -/
theorem blockFidelity_iff_terminalFidelity (B : SelectedPrimeBlock) (ρ : ℂ) :
    (BlockCrossOperator B ρ 0 1 = BlockCrossOperator B ρ 1 0)
      ↔ (TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0) := by
  rw [blockCrossOperator_orientedFidelity_iff_critical,
    ← blockCrossOperator_terminal,
    blockCrossOperator_orientedFidelity_iff_critical]

/-! ## §4 — les holonomies du carrier sur le bloc SÉLECTIONNÉ

Aucun indice n'est câblé : les ancrages viennent du bloc. -/

/-- **L'holonomie du carrier sur les deux ancrages du bloc sélectionné EST l'entrée `(0,1)`
du transport de ce bloc.** -/
theorem canonicalCarrier_blockHolonomy_eq_transport_zero_one
    (B : SelectedPrimeBlock) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toBlockHolonomy B.pStart B.pEnd
      = BlockCrossTransport B (ρ : ℂ) 0 1 := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ B.start_lt_end.le,
    ← towerCharacter_div (p_pos_real _) (p_pos_real _), BlockCrossTransport]
  simp [SelectedPrimeBlock.ratio]

/-- **L'holonomie du carrier RÉFLÉCHI sur LES MÊMES deux ancrages EST l'entrée `(1,0)`.**
Les deux branches utilisent exactement les mêmes points (§47). -/
theorem canonicalCarrier_reflected_blockHolonomy_eq_transport_one_zero
    (B : SelectedPrimeBlock) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy B.pStart B.pEnd
      = BlockCrossTransport B (ρ : ℂ) 1 0 := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio _ B.start_lt_end.le,
    ← towerCharacter_div (p_pos_real _) (p_pos_real _), BlockCrossTransport]
  simp [SelectedPrimeBlock.ratio]

/-- **Reconstruction complète du transport du bloc sélectionné depuis les deux holonomies du
même couple.** Aucune donnée externe. -/
theorem blockCrossTransport_eq_carrier_holonomies
    (B : SelectedPrimeBlock) (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    BlockCrossTransport B (ρ : ℂ)
      = !![0, (canonicalCarrier ρ).toBlockHolonomy B.pStart B.pEnd;
           (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy B.pStart B.pEnd, 0] := by
  rw [canonicalCarrier_blockHolonomy_eq_transport_zero_one,
    canonicalCarrier_reflected_blockHolonomy_eq_transport_one_zero, BlockCrossTransport]
  norm_num [Matrix.etaExpand_eq]

/-! ## §5 — algèbre du bloc sélectionné : involution, adjoint, produits `T T†` et `T† T`

Ces identités généralisent au bloc sélectionné les identités du bloc historique `[2,4)`.
Elles sont vraies pour TOUT défaut réel : aucune ne ferme quoi que ce soit. -/

theorem SelectedPrimeBlock.rpow_neg_mul_self (B : SelectedPrimeBlock) (d : ℝ) :
    B.ratio ^ (-d) * B.ratio ^ d = 1 := by
  rw [← Real.rpow_add B.ratio_pos, neg_add_cancel, Real.rpow_zero]

@[simp] theorem blockRadialCrossOperator_apply_zero_one (B : SelectedPrimeBlock) (d : ℝ) :
    blockRadialCrossOperator B d 0 1 = ((B.ratio ^ (-d) : ℝ) : ℂ) := by
  simp [blockRadialCrossOperator]

@[simp] theorem blockRadialCrossOperator_apply_one_zero (B : SelectedPrimeBlock) (d : ℝ) :
    blockRadialCrossOperator B d 1 0 = ((B.ratio ^ d : ℝ) : ℂ) := by
  simp [blockRadialCrossOperator]

/-- Involution du bloc sélectionné, pour TOUT défaut : elle ne distingue rien. -/
theorem blockRadialCrossOperator_sq_eq_one (B : SelectedPrimeBlock) (d : ℝ) :
    (blockRadialCrossOperator B d) ^ 2 = 1 := by
  have hprod : B.ratio ^ (-d) * B.ratio ^ d = 1 := B.rpow_neg_mul_self d
  have hprod' : B.ratio ^ d * B.ratio ^ (-d) = 1 := by rw [mul_comm]; exact hprod
  rw [blockRadialCrossOperator, pow_two, Matrix.mul_fin_two]
  rw [show ((B.ratio ^ (-d) : ℝ) : ℂ) * ((B.ratio ^ d : ℝ) : ℂ) = 1 by
    rw [← Complex.ofReal_mul, hprod]; norm_num]
  rw [show ((B.ratio ^ d : ℝ) : ℂ) * ((B.ratio ^ (-d) : ℝ) : ℂ) = 1 by
    rw [← Complex.ofReal_mul, hprod']; norm_num]
  norm_num
  exact Matrix.one_fin_two.symm

/-- L'adjoint exact du bloc sélectionné. -/
theorem blockRadialCrossOperator_conjTranspose (B : SelectedPrimeBlock) (d : ℝ) :
    (blockRadialCrossOperator B d)ᴴ
      = !![0, ((B.ratio ^ d : ℝ) : ℂ); ((B.ratio ^ (-d) : ℝ) : ℂ), 0] := by
  rw [blockRadialCrossOperator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `T T† = diag(ratio^(-2d), ratio^(2d))`. -/
theorem blockRadialCrossOperator_mul_conjTranspose (B : SelectedPrimeBlock) (d : ℝ) :
    blockRadialCrossOperator B d * (blockRadialCrossOperator B d)ᴴ
      = !![((B.ratio ^ (-(2 * d)) : ℝ) : ℂ), 0;
           0, ((B.ratio ^ (2 * d) : ℝ) : ℂ)] := by
  have h1 : B.ratio ^ (-d) * B.ratio ^ (-d) = B.ratio ^ (-(2 * d)) := by
    rw [← Real.rpow_add B.ratio_pos]; ring_nf
  have h2 : B.ratio ^ d * B.ratio ^ d = B.ratio ^ (2 * d) := by
    rw [← Real.rpow_add B.ratio_pos]; ring_nf
  rw [blockRadialCrossOperator_conjTranspose, blockRadialCrossOperator, Matrix.mul_fin_two]
  norm_num
  constructor
  · rw [← Complex.ofReal_mul, h1]
  · rw [← Complex.ofReal_mul, h2]

/-- `T† T = diag(ratio^(2d), ratio^(-2d))` — l'ordre est INVERSÉ. -/
theorem blockRadialCrossOperator_conjTranspose_mul (B : SelectedPrimeBlock) (d : ℝ) :
    (blockRadialCrossOperator B d)ᴴ * blockRadialCrossOperator B d
      = !![((B.ratio ^ (2 * d) : ℝ) : ℂ), 0;
           0, ((B.ratio ^ (-(2 * d)) : ℝ) : ℂ)] := by
  have h1 : B.ratio ^ d * B.ratio ^ d = B.ratio ^ (2 * d) := by
    rw [← Real.rpow_add B.ratio_pos]; ring_nf
  have h2 : B.ratio ^ (-d) * B.ratio ^ (-d) = B.ratio ^ (-(2 * d)) := by
    rw [← Real.rpow_add B.ratio_pos]; ring_nf
  rw [blockRadialCrossOperator_conjTranspose, blockRadialCrossOperator, Matrix.mul_fin_two]
  norm_num
  constructor
  · rw [← Complex.ofReal_mul, h1]
  · rw [← Complex.ofReal_mul, h2]

/-- **Réciprocité réfléchie du bloc sélectionné.** La réflexion livre inconditionnellement le
PRODUIT des deux lectures orientées ; c'est le RAPPORT qui reste ouvert. -/
theorem blockCrossOperator_offdiag_product_eq_one (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossOperator B ρ 0 1 * BlockCrossOperator B ρ 1 0 = 1 := by
  rw [blockCrossOperator_zero_one, blockCrossOperator_one_zero, ← Complex.ofReal_mul,
    B.rpow_neg_mul_self]
  norm_num

/-- Involution de l'opérateur du bloc sélectionné, pour TOUT `ρ`. -/
theorem blockCrossOperator_sq_eq_one (B : SelectedPrimeBlock) (ρ : ℂ) :
    (BlockCrossOperator B ρ) ^ 2 = 1 := by
  rw [blockCrossOperator_eq_radial]
  exact blockRadialCrossOperator_sq_eq_one B _

theorem blockCrossOperator_conjTranspose (B : SelectedPrimeBlock) (ρ : ℂ) :
    (BlockCrossOperator B ρ)ᴴ
      = !![0, ((B.ratio ^ (ρ.re - 1 / 2) : ℝ) : ℂ);
           ((B.ratio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ), 0] := by
  rw [blockCrossOperator_eq_radial]
  exact blockRadialCrossOperator_conjTranspose B _

theorem blockCrossOperator_mul_conjTranspose (B : SelectedPrimeBlock) (ρ : ℂ) :
    BlockCrossOperator B ρ * (BlockCrossOperator B ρ)ᴴ
      = !![((B.ratio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ), 0;
           0, ((B.ratio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ)] := by
  rw [blockCrossOperator_eq_radial]
  exact blockRadialCrossOperator_mul_conjTranspose B _

theorem blockCrossOperator_conjTranspose_mul (B : SelectedPrimeBlock) (ρ : ℂ) :
    (BlockCrossOperator B ρ)ᴴ * BlockCrossOperator B ρ
      = !![((B.ratio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ), 0;
           0, ((B.ratio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ)] := by
  rw [blockCrossOperator_eq_radial]
  exact blockRadialCrossOperator_conjTranspose_mul B _

end RhGap

#check @RhGap.SelectedPrimeBlock
#check @RhGap.SelectedPrimeBlock.one_lt_ratio
#check @RhGap.blockCrossOperator_eq_radial
#check @RhGap.blockCrossOperator_orientedFidelity_iff_critical
#check @RhGap.canonicalCarrier_blockHolonomy_eq_transport_zero_one
#check @RhGap.blockCrossTransport_eq_carrier_holonomies
