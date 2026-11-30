/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round27ALocalZeroContext

/-!
# Round 27-C — partenariat global et capture à indices découplés

Ce module implémente les §§37–42 de la stratégie sémantique et répare les **défauts B et C**
de l'audit.

## Défaut réparé (audit B) — découplage de rang

`ZeroPrimeGrammarCapture (n k)` utilisait le MÊME couple d'indices `(n,k)` pour la fenêtre de
zéros (`zeroConstellationGrammarBlockOf source height n k`) et pour le bloc premier
(`CompleteGrammarBlock n k`). Le §38 l'interdit explicitement : « Le partenariat n'est pas une
assignation d'un membre zéro à un membre premier. Il n'est pas fondé sur l'égalité des rangs. »

`DecoupledZeroPrimeCapture` porte QUATRE indices indépendants : `zeroStart`, `zeroLength`,
`primeStart`, `primeLength`. Aucune égalité entre eux n'est définitionnelle.
`decoupled_capture_indices_are_free` est le certificat machine du découplage : les quatre
indices peuvent être choisis arbitrairement et indépendamment.

## Défaut réparé (audit C) — trois niveaux séparés

L'audit reprochait de confondre reconstruction globale et sélection locale. Ce module sépare
explicitement, comme trois types/faits distincts :

* `GlobalZeroPrimePartnership` — GLOBAL_ZERO_PRIME_PARTNERSHIP : la source complète des zéros
  détermine l'histoire première complète (`M^Z = M`), SANS aucun appariement de rang ;
* `LocalZeroContext` (Round 27-A) — LOCAL_ZERO_CONTEXT : la fibre de hauteur du vrai couple ;
* `DecoupledZeroPrimeCapture` — le support commun des deux, à indices découplés ;
* la sélection du bloc partenaire (`SelectedPrimeBlock`, Round 27-B) reste une donnée
  explicite, jamais un indice réutilisé.

`encodeZeroGrammar` consomme la source GLOBALE : ce module l'énonce comme un théorème
(`decoupled_primeSide_independent_of_zero_window`) au lieu de laisser croire l'inverse.
-/

open Finset

noncomputable section

namespace RhGap

/-! ## §1 — le partenariat global (§§37–41) -/

/-- **Le partenariat global entre les deux histoires.** Aucun appariement de rang, aucune
fenêtre : seulement la source complète des zéros. -/
structure GlobalZeroPrimePartnership where
  /-- La source complète des zéros. -/
  source : ZeroSource
  /-- C'est la source canonique réelle. -/
  source_eq : source = canonicalZetaZeroSource

/-- L'unique partenariat global canonique. -/
def canonicalGlobalPartnership : GlobalZeroPrimePartnership where
  source := canonicalZetaZeroSource
  source_eq := rfl

namespace GlobalZeroPrimePartnership

variable (G : GlobalZeroPrimePartnership)

/-- **Reconstruction (§39).** L'histoire première reconstruite depuis la source complète des
zéros EST l'histoire première canonique, pour TOUTE fenêtre première. -/
theorem reconstructs_prime_history (n k : ℕ) :
    encodeZeroGrammar G.source n k = completeGrammarBlockOf piCount p gnat n k := by
  rw [G.source_eq]; exact encodeZeroGrammar_canonical_eq_prime_grammar n k

/-- **`M^Z = M` (§40).** La reconstruction coïncide avec le bloc premier obtenu par le canal
des zéros. -/
theorem MZ_eq_M (n k : ℕ) :
    encodeZeroGrammar G.source n k
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k := by
  rw [G.source_eq]; exact capture_compatible_with_MZ_eq_M n k

/-- **Le partenariat global passe entièrement par le canal des zéros (§39).** Deux sources
dont les canaux coïncident produisent la même histoire première : la reconstruction ne peut
pas contenir d'information première cachée. -/
theorem factors_through_zero_channel {S' : ZeroSource}
    (h : ∀ x : ℝ, sourceZeroChannel G.source x = sourceZeroChannel S' x) (n k : ℕ) :
    encodeZeroGrammar G.source n k = encodeZeroGrammar S' n k :=
  encodeZeroGrammar_congr_of_channel_eq h n k

end GlobalZeroPrimePartnership

/-! ## §2 — la capture à indices découplés (§38, §42) -/

/-- **La capture zéro↔premier à indices DÉCOUPLÉS.**

Quatre indices indépendants. Le §38 interdit toute égalité définitionnelle entre les indices
de la fenêtre zéro et ceux du bloc premier : ici, aucune n'existe. Toute relation éventuelle
devra être un THÉORÈME issu d'un mécanisme réel de partenariat. -/
structure DecoupledZeroPrimeCapture where
  /-- La source des zéros capturée. -/
  source : ZeroSource
  /-- La borne de hauteur de la constellation capturée. -/
  height : ℝ
  /-- Rang de départ de la fenêtre ZÉRO. -/
  zeroStart : ℕ
  /-- Longueur de la fenêtre ZÉRO. -/
  zeroLength : ℕ
  /-- Rang de départ du bloc PREMIER — indépendant de `zeroStart`. -/
  primeStart : ℕ
  /-- Longueur du bloc PREMIER — indépendante de `zeroLength`. -/
  primeLength : ℕ
  /-- Le côté zéros : la grammaire de constellation de la fenêtre zéro. -/
  zeroSide : ZeroConstellationGrammarBlock
  /-- Le côté premier : le bloc produit par l'encodeur sur la fenêtre PREMIÈRE. -/
  primeSide : CompleteGrammarBlock primeStart primeLength
  /-- Le côté zéros EST la grammaire de la fenêtre zéro de la source. -/
  zeroSide_eq : zeroSide = zeroConstellationGrammarBlockOf source height zeroStart zeroLength
  /-- Le côté premier EST l'encodage de la source sur la fenêtre première. -/
  primeSide_eq : primeSide = encodeZeroGrammar source primeStart primeLength

/-- La capture canonique à indices découplés. -/
def canonicalDecoupledCapture (T : ℝ) (zs zl ps pl : ℕ) : DecoupledZeroPrimeCapture where
  source := canonicalZetaZeroSource
  height := T
  zeroStart := zs
  zeroLength := zl
  primeStart := ps
  primeLength := pl
  zeroSide := zeroConstellationGrammarBlockOf canonicalZetaZeroSource T zs zl
  primeSide := encodeZeroGrammar canonicalZetaZeroSource ps pl
  zeroSide_eq := rfl
  primeSide_eq := rfl

/-! ### TEST RANK-DECOUPLING (obligatoire, §7 du cahier des charges) -/

/-- **TEST RANK-DECOUPLING — certificat machine.** Les quatre indices de la capture sont
libres et indépendants : pour tout quadruplet, une capture canonique existe avec exactement
ces indices. Aucun théorème ne les relie, donc aucune correspondance de rang zéro ↔ rang
premier n'est cachée dans le type. -/
theorem decoupled_capture_indices_are_free (T : ℝ) (zs zl ps pl : ℕ) :
    ∃ C : DecoupledZeroPrimeCapture,
      C.source = canonicalZetaZeroSource ∧ C.height = T ∧
      C.zeroStart = zs ∧ C.zeroLength = zl ∧ C.primeStart = ps ∧ C.primeLength = pl :=
  ⟨canonicalDecoupledCapture T zs zl ps pl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **TEST RANK-DECOUPLING, seconde forme (audit C).** Le côté premier ne dépend PAS de la
fenêtre zéro : deux captures qui ne diffèrent que par leur fenêtre zéro portent exactement le
même bloc premier. C'est la traduction exacte du fait que `encodeZeroGrammar` consomme la
source GLOBALE via `sourceZeroChannel`, et non la fenêtre locale. -/
theorem decoupled_primeSide_independent_of_zero_window
    (T : ℝ) (zs₁ zl₁ zs₂ zl₂ ps pl : ℕ) :
    (canonicalDecoupledCapture T zs₁ zl₁ ps pl).primeSide
      = (canonicalDecoupledCapture T zs₂ zl₂ ps pl).primeSide := rfl

/-- Réciproquement, le côté zéro ne dépend pas de la fenêtre première. Les deux côtés de la
capture sont donc, au niveau du type, deux données SÉPARÉES du même partenariat global. -/
theorem decoupled_zeroSide_independent_of_prime_window
    (T : ℝ) (zs zl ps₁ pl₁ ps₂ pl₂ : ℕ) :
    (canonicalDecoupledCapture T zs zl ps₁ pl₁).zeroSide
      = (canonicalDecoupledCapture T zs zl ps₂ pl₂).zeroSide := rfl

namespace DecoupledZeroPrimeCapture

variable (C : DecoupledZeroPrimeCapture)

/-- Le côté premier de la capture canonique EST l'histoire première canonique. -/
theorem primeSide_eq_M (h : C.source = canonicalZetaZeroSource) :
    C.primeSide = completeGrammarBlockOf piCount p gnat C.primeStart C.primeLength := by
  rw [C.primeSide_eq, h]
  exact encodeZeroGrammar_canonical_eq_prime_grammar _ _

/-- Le côté premier est aussi le bloc reconstruit `M^Z`. -/
theorem primeSide_eq_MZ (h : C.source = canonicalZetaZeroSource) :
    C.primeSide
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
          C.primeStart C.primeLength := by
  rw [C.primeSide_eq, h]
  exact capture_compatible_with_MZ_eq_M _ _

/-- Les positions du côté premier sont exactement les positions de l'histoire première aux
rangs du BLOC PREMIER — jamais aux rangs de la fenêtre zéro. -/
theorem primeSide_positions (h : C.source = canonicalZetaZeroSource) (i : Fin C.primeLength) :
    C.primeSide.positions i = p (C.primeStart + i.1) := by
  rw [C.primeSide_eq_M h]; rfl

/-- Les transitions du côté premier sont les transitions grammaticales du bloc premier. -/
theorem primeSide_transitions (h : C.source = canonicalZetaZeroSource)
    (i : Fin C.primeLength) :
    C.primeSide.transitions i
      = transformOf (p (C.primeStart + i.1) % 6) (p (C.primeStart + i.1 + 1) % 6) := by
  rw [C.primeSide_eq_M h]; rfl

/-- L'entrée du bloc premier est l'état grammatical du premier ancrage. -/
theorem primeSide_entry (h : C.source = canonicalZetaZeroSource) :
    C.primeSide.entry = p C.primeStart % 6 := by
  rw [C.primeSide_eq_M h]; rfl

/-- La sortie du bloc premier est l'état grammatical du second ancrage. -/
theorem primeSide_exit (h : C.source = canonicalZetaZeroSource) :
    C.primeSide.exitState = p (C.primeStart + C.primeLength) % 6 := by
  rw [C.primeSide_eq_M h]; rfl

/-- Les membres du côté zéro sont ceux de la fenêtre ZÉRO. -/
theorem zeroSide_members :
    C.zeroSide.members
      = zeroConstellationWindow C.source C.height C.zeroStart C.zeroLength := by
  rw [C.zeroSide_eq]; rfl

end DecoupledZeroPrimeCapture

end RhGap

#check @RhGap.GlobalZeroPrimePartnership
#check @RhGap.GlobalZeroPrimePartnership.reconstructs_prime_history
#check @RhGap.DecoupledZeroPrimeCapture
#check @RhGap.decoupled_capture_indices_are_free
#check @RhGap.decoupled_primeSide_independent_of_zero_window
