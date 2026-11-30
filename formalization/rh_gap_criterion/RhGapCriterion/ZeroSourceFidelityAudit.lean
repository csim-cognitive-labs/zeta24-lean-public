/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Tour 10AI — Audit de fidélité du porteur zéro → premiers

Ce module ne crée aucun porteur, aucune grammaire et aucune structure. Il contient
uniquement des théorèmes qui MESURENT la fidélité de la chaîne déjà compilée

```text
ZeroSource → sourceZeroChannel → … → encodeZeroGrammar
```

conformément à l'obligation `RIGIDITY_PRESERVATION_CONTRACT` de
`docs/RH_STRATEGIE_SEMANTIQUE.md` §7.

## Résultat principal

`ZeroSource` est une structure à deux champs bruts

```text
member : ℂ → Prop
mult   : ℂ → ℕ
```

et son TYPE n'impose AUCUNE condition de bonne formation : en particulier il
n'impose pas `member ρ → 0 < mult ρ`. Rien n'interdit donc à une source de
déclarer membre un point de multiplicité nulle.

On démontre ici que cette liberté suffit à faire perdre l'injectivité DÈS LA
PREMIÈRE FLÈCHE : deux sources distinctes — l'une obtenue de l'autre en adjoignant
un point de multiplicité nulle — ont le MÊME `sourceZeroChannel`, donc le même
`ψ` reconstruit, le même comptage premier, les mêmes positions, les mêmes écarts
et le même `CompleteGrammarBlock`.

La perte est donc localisée exactement, et elle n'est PAS de nature analytique :
elle vient de l'absence de normalisation membre/multiplicité dans le type. C'est
une information de conception, pas une obstruction mathématique — mais elle
interdit formellement d'énoncer `Function.Injective sourceZeroChannel` sur
`ZeroSource` tout entier.

`rh_claimed = false`. Aucun de ces théorèmes ne parle de la ligne critique.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — Le témoin de noyau

On adjoint à une source un point `w` de multiplicité nulle. Le terme de résidu
correspondant est nul, donc la somme du canal est inchangée ; mais le prédicat
d'appartenance, lui, a changé. -/

/-- Le terme de résidu d'un point de multiplicité nulle est nul. -/
theorem sourceZeroResidueTerm_eq_zero_of_mult_eq_zero
    (S : ZeroSource) (x : ℝ) {w : ℂ} (hw : S.mult w = 0) :
    sourceZeroResidueTerm S x w = 0 := by
  unfold sourceZeroResidueTerm
  rw [hw]
  simp

/-- **Le canal ne voit pas l'adjonction d'un point de multiplicité nulle.**
Pour toute source `S` et tout `w` de multiplicité nulle, la source obtenue en
déclarant `w` membre a exactement le même canal, en tout point `x`. -/
theorem sourceZeroChannel_adjoin_null_member
    (S : ZeroSource) {w : ℂ} (hw : S.mult w = 0) (x : ℝ) :
    sourceZeroChannel ⟨fun ρ => S.member ρ ∨ ρ = w, S.mult⟩ x
      = sourceZeroChannel S x := by
  classical
  have hzero : sourceZeroResidueTerm S x w = 0 :=
    sourceZeroResidueTerm_eq_zero_of_mult_eq_zero S x hw
  change (∑' ρ : ({ρ : ℂ | S.member ρ ∨ ρ = w} : Set ℂ), sourceZeroResidueTerm S x (ρ : ℂ))
      = ∑' ρ : ({ρ : ℂ | S.member ρ} : Set ℂ), sourceZeroResidueTerm S x (ρ : ℂ)
  rw [tsum_subtype {ρ : ℂ | S.member ρ ∨ ρ = w} (sourceZeroResidueTerm S x),
    tsum_subtype {ρ : ℂ | S.member ρ} (sourceZeroResidueTerm S x)]
  refine tsum_congr fun ρ => ?_
  by_cases hmem : S.member ρ
  · simp [hmem]
  · by_cases hρw : ρ = w
    · subst hρw
      simp [hmem, hzero]
    · simp [hmem, hρw]

/-- Les deux sources sont bel et bien DISTINCTES dès que `w` n'était pas déjà
membre : leurs champs `member` diffèrent en `w`. -/
theorem adjoin_null_member_ne
    (S : ZeroSource) {w : ℂ} (hw : ¬ S.member w) :
    (⟨fun ρ => S.member ρ ∨ ρ = w, S.mult⟩ : ZeroSource) ≠ S := by
  intro hEq
  have hmem : (S.member w ∨ w = w) = S.member w := congrFun (congrArg ZeroSource.member hEq) w
  exact hw (hmem ▸ Or.inr rfl)

/-! ## §2 — Propagation à toute la chaîne

Tout ce qui est en aval du canal hérite de la collision, par le certificat de
factorisation déjà compilé `encodeZeroGrammar_congr_of_channel_eq`. -/

/-- **La grammaire encodée ne voit pas non plus l'adjonction.** -/
theorem encodeZeroGrammar_adjoin_null_member
    (S : ZeroSource) {w : ℂ} (hw : S.mult w = 0) (n k : ℕ) :
    encodeZeroGrammar ⟨fun ρ => S.member ρ ∨ ρ = w, S.mult⟩ n k
      = encodeZeroGrammar S n k :=
  encodeZeroGrammar_congr_of_channel_eq
    (fun x => sourceZeroChannel_adjoin_null_member S hw x) n k

/-- **Non-injectivité du canal sur `ZeroSource`.** Il existe deux sources
distinctes de même canal. L'énoncé `Function.Injective sourceZeroChannel` est donc
FAUX sur le type entier : toute fidélité devra être énoncée sur une classe
admissible restreinte. -/
theorem sourceZeroChannel_not_injective :
    ¬ Function.Injective sourceZeroChannel := by
  intro hinj
  have hw : canonicalZetaZeroSource.mult 1 = 0 := by
    change canonicalZeroMultiplicity 1 = 0
    unfold canonicalZeroMultiplicity
    exact if_neg (fun h => h.2.2 rfl)
  have hnotmem : ¬ canonicalZetaZeroSource.member 1 := fun h => h.2.2 rfl
  exact adjoin_null_member_ne canonicalZetaZeroSource hnotmem
    (hinj (funext (fun x => sourceZeroChannel_adjoin_null_member canonicalZetaZeroSource hw x)))

/-- **Non-injectivité de l'encodeur complet**, pour toute fenêtre `(n,k)`. -/
theorem encodeZeroGrammar_not_injective (n k : ℕ) :
    ¬ Function.Injective (fun S : ZeroSource => encodeZeroGrammar S n k) := by
  intro hinj
  have hw : canonicalZetaZeroSource.mult 1 = 0 := by
    change canonicalZeroMultiplicity 1 = 0
    unfold canonicalZeroMultiplicity
    exact if_neg (fun h => h.2.2 rfl)
  have hnotmem : ¬ canonicalZetaZeroSource.member 1 := fun h => h.2.2 rfl
  exact adjoin_null_member_ne canonicalZetaZeroSource hnotmem
    (hinj (encodeZeroGrammar_adjoin_null_member canonicalZetaZeroSource hw n k))

/-! ## §3 — La normalisation manquante, énoncée comme Prop sur le type existant

Conformément à `CLAUDE.md` §14, on n'introduit AUCUNE nouvelle structure : la
condition manquante est une simple `Prop` sur `ZeroSource`. Elle ne mentionne ni
`ρ.re = 1/2`, ni RH, ni `zeroMemberState`, ni aucun équivalent terminal. -/

/-- Source normalisée : être membre, c'est exactement avoir une multiplicité
strictement positive. C'est la condition de bonne formation absente du type. -/
def IsNormalizedZeroSource (S : ZeroSource) : Prop :=
  ∀ ρ : ℂ, S.member ρ ↔ 0 < S.mult ρ

/-- La source canonique est normalisée : sa multiplicité est nulle hors des zéros
non triviaux par construction, et strictement positive sur eux parce que `ζ` est
analytique en un zéro et n'y est pas identiquement nulle. -/
theorem isNormalizedZeroSource_canonical :
    IsNormalizedZeroSource canonicalZetaZeroSource := by
  intro ρ
  constructor
  · intro hmem
    change 0 < canonicalZeroMultiplicity ρ
    unfold canonicalZeroMultiplicity
    rw [if_pos (show IsNontrivialZetaZero ρ from hmem)]
    exact zetaZeroMultiplicity_pos hmem.1
  · intro hpos
    by_contra hmem
    have : canonicalZeroMultiplicity ρ = 0 := if_neg hmem
    exact absurd this (Nat.pos_iff_ne_zero.mp hpos)

/-- **Une source normalisée est entièrement déterminée par sa multiplicité.**
Sous normalisation, le champ `member` est redondant : `Z_FULL` se réduit à la
fonction `mult : ℂ → ℕ`. C'est la simplification que la classe admissible achète,
et elle élimine exactement le noyau exhibé en §1. -/
theorem normalized_eq_of_mult_eq {S S' : ZeroSource}
    (hS : IsNormalizedZeroSource S) (hS' : IsNormalizedZeroSource S')
    (hmult : S.mult = S'.mult) : S = S' := by
  obtain ⟨mem, mul⟩ := S
  obtain ⟨mem', mul'⟩ := S'
  cases hmult
  simp only [ZeroSource.mk.injEq, and_true]
  funext ρ
  exact propext ((hS ρ).trans (hS' ρ).symm)

/-- Le témoin de §1 n'est jamais normalisé : la normalisation exclut bien la
collision exhibée, elle ne la contourne pas par hasard. -/
theorem adjoin_null_member_not_normalized
    (S : ZeroSource) {w : ℂ} (hw : S.mult w = 0) :
    ¬ IsNormalizedZeroSource ⟨fun ρ => S.member ρ ∨ ρ = w, S.mult⟩ := by
  intro hnorm
  have := (hnorm w).mp (Or.inr rfl)
  rw [hw] at this
  exact absurd this (lt_irrefl 0)

/-! ## §4 — La perte complémentaire : le porteur brut de constellation ignore la
multiplicité

`CLAUDE.md` §12 propose de réutiliser les champs bruts de la constellation
(`members`, `heights`, `multiplicities`, `symmetries`, `gaps`, `memberOrder`, …)
comme matière première d'un porteur fidèle.

Les théorèmes suivants montrent que la vue de constellation générique déjà
compilée ne peut PAS jouer ce rôle telle quelle : elle est construite à partir de
`zeroHeightSet`, qui ne lit que le champ `member`. Elle est donc UNIVERSELLEMENT
indépendante du champ `mult`, sans aucune hypothèse et y compris sur la classe
normalisée.

Conjugué au §1, cela donne le diagnostic exact de la phase :

```text
sourceZeroChannel      lit  mult,   aveugle aux membres de multiplicité nulle
zeroConstellationWindow lit member, aveugle à TOUTE la multiplicité
```

Aucun des deux porteurs existants ne transporte donc `Z_FULL` en entier. -/

/-- L'ensemble des zéros de hauteur bornée ne lit que le champ `member`. -/
theorem zeroHeightSet_ignores_mult (S : ZeroSource) (g : ℂ → ℕ) (T : ℝ) :
    zeroHeightSet ⟨S.member, g⟩ T = zeroHeightSet S T := rfl

/-- La vue ordonnée générique ne lit que le champ `member`. -/
theorem zeroOrderedMembers_ignores_mult (S : ZeroSource) (g : ℂ → ℕ) (T : ℝ) :
    zeroOrderedMembers ⟨S.member, g⟩ T = zeroOrderedMembers S T := rfl

/-- **La fenêtre de constellation est universellement aveugle à la multiplicité.**
Pour toute source `S` et toute fonction de multiplicité `g`, remplacer `S.mult`
par `g` ne change strictement rien à la fenêtre. -/
theorem zeroConstellationWindow_blind_to_multiplicity
    (S : ZeroSource) (g : ℂ → ℕ) (T : ℝ) (n k : ℕ) :
    zeroConstellationWindow ⟨S.member, g⟩ T n k = zeroConstellationWindow S T n k := rfl

/-- Les hauteurs de la fenêtre sont elles aussi aveugles à la multiplicité. -/
theorem zeroConstellationWindowHeights_blind_to_multiplicity
    (S : ZeroSource) (g : ℂ → ℕ) (T : ℝ) (n k : ℕ) :
    zeroConstellationWindowHeights ⟨S.member, g⟩ T n k
      = zeroConstellationWindowHeights S T n k := rfl

/-- Les écarts de la fenêtre sont aveugles à la multiplicité. -/
theorem zeroConstellationWindowGaps_blind_to_multiplicity
    (S : ZeroSource) (g : ℂ → ℕ) (T : ℝ) (n k : ℕ) :
    zeroConstellationWindowGaps ⟨S.member, g⟩ T n k
      = zeroConstellationWindowGaps S T n k := rfl

/-- Le comptage des zéros par hauteur est aveugle à la multiplicité : il compte des
POINTS, jamais des zéros avec multiplicité. -/
theorem zeroCountUpTo_blind_to_multiplicity (S : ZeroSource) (g : ℂ → ℕ) (t : ℝ) :
    zeroCountUpTo ⟨S.member, g⟩ t = zeroCountUpTo S t := rfl

/-- **La cécité de §4 survit à la normalisation.** Doubler la multiplicité d'une
source normalisée redonne une source normalisée, de même constellation. La classe
admissible du §3 ne répare donc PAS le porteur de constellation ; elle ne répare
que le canal. -/
theorem isNormalizedZeroSource_double_mult {S : ZeroSource}
    (hS : IsNormalizedZeroSource S) :
    IsNormalizedZeroSource ⟨S.member, fun ρ => 2 * S.mult ρ⟩ := by
  intro ρ
  constructor
  · intro hmem
    have h : 0 < S.mult ρ := (hS ρ).mp hmem
    change 0 < 2 * S.mult ρ
    omega
  · intro hpos
    have h : 0 < 2 * S.mult ρ := hpos
    exact (hS ρ).mpr (by omega)

end RhGap

end
