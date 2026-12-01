# Frontière M : succession et orientation effective

HEAD de départ : `e6c21354086969dc6d83cf31ecdcba9f2ba9758b`.
Contrat conservé : membre vrai → occurrence M9 → sélection déterministe → contacts.
Aucun changement des maîtres, du sélecteur ou de la définition de Tour.

## Première implication proposée non établie

```lean
∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  RHV3Lean.rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2 →
  RHV3Lean.PZeroMembersConsecutive z.1 (RHV3Lean.zUpperMirrorZero z).1 →
  RHV5Fresh.contactLogDisplacement (RHV5Fresh.authenticStateFromZero z)
    (RHV5Fresh.authenticStateFromZero (RHV3Lean.zUpperMirrorZero z)) < 0
```

Ce type est vérifié par `#check`, sans déclaration de théorème ni axiome.
`FIRST_UNPROVED_ARROW = M` : orientation à étage fixé → recul des contacts
authentiques sélectionnés séparément. Cela ne constitue pas une preuve
d'indérivabilité logique ; aucune preuve de cette implication n'est fournie
par les résultats inspectés.

`MirrorOrientation.thm_sameHeight_later_behind` (dans le namespace RHV5Fresh)
compare les deux Tours au même entier. `authentic_mirror_displacement_exact`
donne, pour les contacts sélectionnés, le déplacement

`Δeffectif = Δphase + (selectedAddress(z*) - selectedAddress(z)) * π/T`.

La négativité de Δphase ne suffit pas à signer cette somme. Le nouveau lemme
`authentic_mirror_retreat_iff_corrected_phase` expose exactement cette obligation.
Aucun entier commun n'est imposé, aucune adresse externe n'est introduite.

## La succession première n'est pas une exclusion de cellule

Les théorèmes compilés `authentic_occurrence_successor` et
`authentic_passage_positive` imposent le successeur premier strict. Ils ne disent
pas que celui-ci dépasse le contact droit du premier membre.

Le nouveau théorème `authentic_retreat_localizes_both_occurrences` prouve :

`consécutivité ∧ Cplus(w) ≤ Cplus(z)` implique
`Cminus(z) ≤ p(z) < p(w) < Cplus(z)`.

Ainsi, même un recul effectif établi ne terminerait pas cette proposition de
preuve par une simple comparaison d'ordre. Il faudrait aussi exclure la
présence des deux occurrences dans la cellule initiale. Le lemme
`authentic_retreat_excludes_successor_beyond_cell` explicite l'incompatibilité
avec une telle exclusion ; il ne la postule pas comme loi acquise.
Ces lemmes conditionnels sont des diagnostics de portée, pas un terminal RH.
Ils n'affirment pas l'existence d'une paire OFF ni d'un contre-exemple à RH.

## Consécutivité et réduction OFF

`thm_M1_offPair_defect_succ` extrait depuis OFF deux vrais membres consécutifs
à même hauteur. Sa conclusion n'identifie pas nécessairement ces membres au
couple miroir initial. La symétrie seule ne prouve donc pas la consécutivité
de ce couple précis. Une fermeture universelle devrait traiter le passage
extrait, ou démontrer l'identification supplémentaire.

## Vérification

- Nouveau module : `RHV5Fresh/Diagnostics/AuthenticOrientationScope.lean`.
- Build ciblé : PASS, 3836 jobs.
- `lake build` RHV5 complet : PASS, 4054 jobs.
- Audit transitif étendu : 65778 constantes, liste interdite vide.
- Axiomes : uniquement `propext`, `Classical.choice`, `Quot.sound`.
- Aucune dépendance inverse de l'occurrence vers les contacts sélectionnés.
- Scan lexical RHV5 hors commentaires et chaînes : sorry=0, admit=0, axiom=0.
- Aucun nouveau théorème RH inconditionnel ; aucun sélecteur modifié.

`RH_FOUND = FALSE`.

Action mathématique minimale : établir le signe du déplacement effectif
sur le vrai passage pertinent, avec ses sélections séparées, sans importer
le signe d'une comparaison à étage fixé. Ne pas ajouter cet énoncé comme prémisse.
