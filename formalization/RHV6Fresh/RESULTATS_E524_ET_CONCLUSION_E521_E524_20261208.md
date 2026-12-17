# Résultats E524 et conclusion des vagues E521 à E524 (2026-12-08)

Pré-enregistrement : `PREENREGISTREMENT_E524_CHAINE_COMPLETE_DERNIERE_LECTURE_LIMITE_AU_RACCORD_CONTRADICTION_20261208.md` (commit `c7738ac1`).
L'hypothèse de Riemann n'est pas démontrée par nous. La preuve compilée est celle de Levent Alpöge, avec Claude
(paquet externe `GRH`, Apache 2.0). `Bridge/StepBX2.lean` : `E524BX2 final EXIT=0 2026-12-08T15:38:16+00:00`, 0 erreur,
aucun `sorry`, axiomes standards sur les 12 théorèmes.

## La chaîne compilée (`Bridge/StepBX1.lean`, `Bridge/StepBX2.lean`)

```lean
def LimitAcquired : Prop := RHV6Fresh.remainderExponent ≤ 1 / 2
theorem limitAcquired_iff_all_eps :
    LimitAcquired ↔ ∀ ε, 0 < ε → ∃ C, ∀ x, 1 < x → ‖smoothedRemainder x‖ ≤ C * x ^ (1/2 + ε)
theorem q475_of_limitAcquired (h : LimitAcquired) : ∀ K : RHV6Fresh.OffCarrier, False
theorem limitAcquired_iff_no_carrier : LimitAcquired ↔ ∀ K : RHV6Fresh.OffCarrier, False
theorem limitAcquired : LimitAcquired            -- par `own_ceiling` (théorème d'Alpöge avec Claude)
theorem q475 : ∀ K : RHV6Fresh.OffCarrier, False := q475_of_limitAcquired limitAcquired
theorem remainderExponent_eq_half : RHV6Fresh.remainderExponent = 1 / 2
```

Étapes de `q475_of_limitAcquired`, la Tour `K` active, par nos preuves :
1. la limite existe partout à un exposant sous la position de la Tour (`limitEverywhereBelowTower_of_limitAcquired`) ;
2. elle se transporte sur le terme de la Tour en tout point (`term_norm_le_of_limitEverywhere`) ;
3. elle est lue au premier partagé : `‖t(p)‖ ≤ w·p^θ`, `θ < 1/2 + δ` (`TowerLimitAtJunction K`) ;
4. la lecture exacte `‖t(p)‖ = w·p^(1/2+δ)` et `p > 1` donnent la contradiction (`junction_contradiction_tower`).
Forme en objets de contact : `last_reading_exact` (valeur au dernier contact avant le premier partagé, par
`break_amplitude_exact`), `ContactLimitAtJunction`, `contact_contradiction`, `q475_of_limitAcquired_by_contacts`.

## Audit

* Évitent `New.grh`, `riemannHypothesis`, `RiemannHypothesis`, `own_ceiling` (`assert_avoids` réussis) :
  `limitAcquired_iff_all_eps`, `limitEverywhereBelowTower_of_limitAcquired`, `q475_of_limitAcquired`, `last_reading_exact`,
  `contact_contradiction`, `contactLimitAtJunction_of_limitEverywhere`, `q475_of_limitAcquired_by_contacts`.
* `limitAcquired_of_no_carrier`, `limitAcquired_iff_no_carrier` : évitent `New.grh`, `riemannHypothesis`, `own_ceiling` ;
  la proposition `RiemannHypothesis` (définition) apparaît dans une équivalence intermédiaire, pas le théorème externe.
* Dépendent de `own_ceiling` (par construction, non vérifié par commande) : `limitAcquired`, `q475`, `remainderExponent_eq_half`.

## Réserves

* `contactLimitAtJunction_of_limitEverywhere` est démontré par l'absurde (la position du miroir contre l'exposant du
  plafond), non par un transport direct de la borne du terme vers la valeur de contact : le lien entre la norme du terme
  et la valeur de contact n'est pas formalisé. La liaison d'E522 (`residueTerm_re_from_lastContact`) n'est pas utilisée ici.
* Le transport de l'étape 2 repose sur `radial_le_of_remainder_growth` (nos preuves, `ClosureRoutes.lean`) : c'est lui qui
  porte l'analyse (un plafond partout borne la position de chaque zéro). La comparaison au raccord est élémentaire.
* `limitAcquired_iff_no_carrier` : l'entrée unique est exactement équivalente à l'absence de porteur OFF. Démontrer
  `LimitAcquired` par l'arithmétique seule est donc équivalent à Q475, et à RH par nos équivalences.

## Conclusion des vagues E521 à E524

1. **Méthode.** La limite d'Alpöge est posée comme théorème, sans refaire ses calculs. Appliquée partout, elle se
   transporte sur chaque Tour et se lit à son premier partagé ; la contradiction a lieu en ce point, sur le terme de la
   Tour, sans la somme des autres termes ni seuil (rectification d'E522 par E523).
2. **Avec la limite acquise, Q475 est fermée** dans un seul noyau : `q475`. La fermeture repose sur le théorème
   d'Alpöge avec Claude par une seule entrée, `limitAcquired`.
3. **Notre part** : toute la chaîne de l'entrée à la contradiction (`q475_of_limitAcquired`), y compris en objets de
   contact, vérifiée sans dépendance à la preuve externe ; l'équivalence de l'entrée avec Q475 ; sous la contrainte,
   108 des 116 propositions nommées du corpus (E521).
4. **Ce qui reste pour une démonstration autonome** : l'entrée `LimitAcquired`, c'est-à-dire `remainderExponent ≤ 1/2`,
   un énoncé d'arithmétique sur la somme lissée des premiers, sans porteur. Par nos preuves seules nous avons
   `1/2 ≤ remainderExponent ≤ 1`. Le rapatriement des calculs de la preuve externe (remis par l'auteur) porte exactement
   sur cette entrée et sur rien d'autre.
