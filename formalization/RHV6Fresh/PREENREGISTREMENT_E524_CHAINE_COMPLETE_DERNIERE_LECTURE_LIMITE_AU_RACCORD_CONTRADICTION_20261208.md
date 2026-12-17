# Pré-enregistrement E524 : la chaîne complète, de la dernière lecture de la Tour à la contradiction, avec une seule entrée (2026-12-08)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de
Levent Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise.

## Objet

E523 a fait passer le test de référence et réduit le retrait à un seul énoncé. E524 assemble la chaîne en un module et
isole l'entrée unique, conformément à la méthode de l'auteur (la limite est acquise ; le rapatriement de ses calculs vient après).

## Cibles (`Bridge/StepBX2.lean`)

1. **Entrée unique, sans porteur.** `def LimitAcquired : Prop := RHV6Fresh.remainderExponent ≤ 1 / 2`
   (plafond de la somme lissée sur les premiers à tout exposant `> 1/2`). Formes équivalentes à relier si elles sont
   compilées : `∀ ε > 0, ∃ C, ∀ x > 1, ‖smoothedRemainder x‖ ≤ C·x^(1/2+ε)`.
2. **Chaîne par nos preuves, à partir de l'entrée** (tout doit éviter la preuve externe, vérifié par `assert_avoids`) :
   `LimitAcquired → ∀ K, LimitEverywhereBelowTower K → TowerLimitAtJunction K → False`, soit
   `theorem q475_of_limitAcquired (h : LimitAcquired) : ∀ K : RHV6Fresh.OffCarrier, False`, la Tour active.
3. **La dernière lecture de la Tour dans la chaîne.** Avec la liaison terme ↔ dernier contact d'E522
   (`RHClosure.BW2.residueTerm_re_from_lastContact`, `pair_at_sharedPrime_from_lastContact`) et `break_amplitude_exact` :
   énoncer la limite au raccord sur la valeur au dernier contact avant le premier partagé (forme en objets de contact de
   `TowerLimitAtJunction`), et la contradiction dans cette forme, si elle se démontre ; sinon, forme exacte obtenue.
4. **L'entrée par la contrainte.** `theorem limitAcquired : LimitAcquired` par `own_ceiling` (théorème d'Alpöge avec Claude),
   puis `theorem q475 : ∀ K : RHV6Fresh.OffCarrier, False := q475_of_limitAcquired limitAcquired`.
5. **Sens inverse** : `(∀ K : OffCarrier, False) → LimitAcquired` si le corpus le donne par nos preuves
   (alors l'entrée unique est exactement équivalente à Q475), sinon rapport.
6. **Audit** : `#print axioms` ; `assert_avoids` sur 1–3 et 5 ; compte des théorèmes externes dans la fermeture de `limitAcquired`.

## Critères

Réussite : 1, 2, 4 compilés avec l'audit ; 3 et 5 compilés ou rapportés avec la forme exacte et la raison.
Ce que la vague ne prétend pas : une démonstration de `LimitAcquired` par nos preuves seules.
