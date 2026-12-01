/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar

/-!
# Tour 10T — application du théorème universel aux fenêtres de cinq et cent membres

Ce module ne calcule aucune hauteur et ne contient AUCUNE constante décimale. Il
applique le théorème universel du Tour 10T
(`prime_determined_zero_complete_grammar_eq_canonical`) aux deux fenêtres utilisées
par l'expérience inverse : les cinq premiers membres et les cent premiers membres de
la constellation ordonnée.

## La distinction que ce module matérialise

```text
détermination mathématique :
  l'histoire des nombres premiers fixe une unique constellation de zéros et une
  unique grammaire complète — c'est ce que prouve ce module, exactement, sans
  aucune valeur numérique ;

calcul numérique :
  un algorithme fini approxime effectivement les premières hauteurs — c'est
  l'expérience `research/tour10t_prime_to_zero_recovery_20260806/`, qui produit
  les décimales.
```

Les deux ne doivent jamais être présentés l'un pour l'autre. Le théorème est une
DÉTERMINATION EXACTE, qui peut être non calculable au sens de Lean ; l'expérience
est un contrôle fini, qui produit des approximations mesurées.

Le sens exact des énoncés ci-dessous est : les cinq (respectivement cent) premières
entrées de la constellation obtenue depuis une continuation déterminée par les
nombres premiers sont EXACTEMENT les cinq (respectivement cent) premières entrées
canoniques, lorsque ces fenêtres existent — si la constellation bornée par `T` a
moins de membres, les deux côtés sont la même liste plus courte, et l'égalité reste
vraie. Aucun énoncé ne prétend certifier les approximations décimales du manifeste
comme des égalités complexes exactes : le dépôt ne contient pas une telle
certification. `rh_claimed = false`.
-/

noncomputable section

namespace RhGap

/-! ## §1 — La fenêtre des cinq premiers membres -/

/-- **Les cinq premiers membres sont déterminés par les nombres premiers.** Les cinq
premières valeurs complexes de la constellation ordonnée obtenue depuis une
continuation déterminée par l'histoire des nombres premiers sont exactement les cinq
premières valeurs complexes canoniques. Universel en `T`. -/
theorem prime_determined_first_five_zero_members_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationWindow (primeDeterminedZeroSource F) T 0 5
      = zeroConstellationWindow canonicalZetaZeroSource T 0 5 :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationWindow S T 0 5)

/-- Les cinq premières hauteurs sont déterminées par les nombres premiers. -/
theorem prime_determined_first_five_zero_heights_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationWindowHeights (primeDeterminedZeroSource F) T 0 5
      = zeroConstellationWindowHeights canonicalZetaZeroSource T 0 5 :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationWindowHeights S T 0 5)

/-- **La grammaire complète des cinq premiers membres est déterminée par les nombres
premiers.** C'est l'objet complet — membres, hauteurs, multiplicités, symétries,
écarts, transitions, pattern, famille, entrée, sortie, ordres et comptage global —
et non une projection. -/
theorem prime_determined_first_five_zero_grammar_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T 0 5
      = zeroConstellationGrammarBlockOf canonicalZetaZeroSource T 0 5 :=
  prime_determined_zero_complete_grammar_eq_canonical F hF T 0 5

/-! ## §2 — La fenêtre des cent premiers membres -/

/-- **Les cent premiers membres sont déterminés par les nombres premiers.** -/
theorem prime_determined_first_hundred_zero_members_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationWindow (primeDeterminedZeroSource F) T 0 100
      = zeroConstellationWindow canonicalZetaZeroSource T 0 100 :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationWindow S T 0 100)

/-- Les cent premières hauteurs sont déterminées par les nombres premiers. -/
theorem prime_determined_first_hundred_zero_heights_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationWindowHeights (primeDeterminedZeroSource F) T 0 100
      = zeroConstellationWindowHeights canonicalZetaZeroSource T 0 100 :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationWindowHeights S T 0 100)

/-- **La grammaire complète des cent premiers membres est déterminée par les nombres
premiers.** -/
theorem prime_determined_first_hundred_zero_grammar_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T 0 100
      = zeroConstellationGrammarBlockOf canonicalZetaZeroSource T 0 100 :=
  prime_determined_zero_complete_grammar_eq_canonical F hF T 0 100

/-! ## §3 — Portée : la longueur de la fenêtre n'est pas une hypothèse

Les deux longueurs `5` et `100` n'apparaissent que dans ces corollaires étiquetés.
Le théorème universel ne les connaît pas : il est vrai pour toute longueur finie.
Ce théorème le rend explicite, afin qu'aucune taille expérimentale finie ne soit
jamais lue comme une constante universelle. -/

/-- La détermination vaut pour TOUTE longueur de fenêtre, pas seulement `5` et
`100`. Les deux corollaires précédents sont des instances de celui-ci. -/
theorem prime_determined_zero_window_eq_canonical_any_length
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    zeroConstellationWindow (primeDeterminedZeroSource F) T n k
      = zeroConstellationWindow canonicalZetaZeroSource T n k :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationWindow S T n k)

/-- Les corollaires à cinq membres sont bien des instances du théorème universel :
vérification explicite, pour que la fenêtre expérimentale ne soit jamais lue comme
une hypothèse. -/
theorem prime_determined_first_five_is_an_instance
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    prime_determined_first_five_zero_members_eq_canonical F hF T
      = prime_determined_zero_window_eq_canonical_any_length F hF T 0 5 := rfl

/-- Les corollaires à cent membres sont eux aussi des instances du théorème
universel. -/
theorem prime_determined_first_hundred_is_an_instance
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    prime_determined_first_hundred_zero_members_eq_canonical F hF T
      = prime_determined_zero_window_eq_canonical_any_length F hF T 0 100 := rfl

end RhGap
