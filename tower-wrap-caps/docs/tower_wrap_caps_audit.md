# Audit enroulement et caps des Tours — zeta24-lean privé

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Question : les Tours s'enroulent les unes derrière les autres, doivent
laisser place à la suivante, ne pas dépasser précédente ; cap entre
première Tour et ensemble suivantes ? Hypothèse ajoutée : 0,210 serait
exact cap entre Tour précédente et suivante, premier zéro ON sur ligne.

## Verdict

Partiel. Charles a raison : enroulement et caps individuels existent,
compilés. Mais cap individuel/contact ne donne pas cap somme autres
Tours, et 0,210 n'est pas exact cap géométrique entre Tours. Plafond
RMS somme reste mesuré/identifié, pas démontré par enroulement.

## Théorèmes compilés exacts

FirstZeroField.lean, aucun sorry annoncé :
- `inside_field_of_onLine` : zéro en ligne plus haut dans champ premier
  zéro en ligne, amplitude jamais supérieure.
- `prime_axis_nesting_any_depth` : enroulement contacts, si écart
  hauteur assez grand, contact k Tour haute en deçà contact k Tour
  basse, toutes positions radiales.
- `inside_field_forces_line`, `riemannHypothesis_of_first_field`,
  `first_field_iff_riemannHypothesis` : si aucun zéro ne dépasse champ
  premier zéro en ligne, RH ; équivalence. Donc cap universel champ
  n'est pas acquis, c'est RH reformulée.

FirstTowerHorizon.lean :
- `tower_le_iff_parameters`, `tower_surpasses_iff_parameters` :
  comparaison deux Tours = inégalité paramètres.
- `inside_field_of_parameters`, `onLine_energy_order_iff_height` :
  prison paramètres ; sur ligne ordre énergies = ordre hauteurs.
- `tower_inside_below_horizon`, `tower_inside_of_height` : horizon
  garanti pire cas bêta<1, tant que racine x fois support premier ≤
  hauteur suivante. Pour Tour 2, horizon garanti x≈2,21 seulement.
- `mirror_pair_has_prisoner`, `lower_member_prisoner` : membre bas
  prisonnier toujours.
- `upper_member_ratio`, `upper_member_escapes_iff`,
  `upper_member_exact_horizon` : membre haut bêta=1/2+delta échappe
  quand x^delta dépasse rapport supports. Cap précédent cassé loin
  si OFF haut.

TowerHierarchy.lean / LocalRaccordCaptivity.lean :
- `onLine_tower_hierarchy`, `raccordHierarchy_of_height_advance` :
  hauteur avance => arrivée énergie ≤ départ au raccord, pas plus petit.
- `sameHeight_breaks_hierarchy`, `sameHeight_local_budget_refuted` :
  même hauteur, énergie renversée, captivité fausse.
- `successive_tower_ratio`, `tower_le_iff_local_budget`,
  `localCaptivity_iff_budget`, `local_captivity_computed` : budget
  local coût sortie contre disponible ; captivité ⟺ hauteur avance.
- `captivity_renewed_along_chain`, `chain_interior_steps_ge_one` :
  loi répétée n'est pas décroissance cumulée ni prison globale.
- `raccordHierarchy_iff_riemannHypothesis` : hiérarchie tous raccords
  équivaut RH.

TowerTwoSidedRoom.lean :
- `TowerRoom` définition, `towerRoom_of_riemannHypothesis` nécessaire
  sous RH, `towerRoom_squeeze` encadrement contacts si place acquise,
  `mirror_takes_room_below`, `windingNestedAtInfinity_of_precedes`,
  `towerRoomAtInfinity` enroulement à l'infini sans prémisse,
  `room_parameter_model_with_mirror_pair` contre-modèle paramètres :
  double obstruction contacts compatible paire OFF. TowerRoom tout k
  non dérivé.

FrequencyCap.lean, module isolé :
- `lower_cap`, `upper_cap` inconditionnels : fréquence rang k+1 bornée
  fonctions de k, comptage Riemann-von Mangoldt + multiplicité locale.
- `zeroMult_le_Ncount` : multiplicité ≤ comptage fenêtre unité.
- Portée consignée fichier : caps comptage total ON+OFF, paire OFF
  compte deux fois, ne borne pas fréquence suivante par courante, ne
  distingue pas OFF. Constantes A0/C/T0 existentielles non explicites.

CLAUDE.md : route contacts -> mot écarts -> inversion -> paire ->
sélection porteurs ; arête manquante sélection porteurs, poids
zeroMult non lu canal contacts.

## Test 0,210 cap exact ?

Identifié RMS total 0,214944, mesuré 0,210799, écart 0,004145,
mesuré/identifié 0,9807. Première Tour variance 21,64 %, RMS première
0,09999, RMS autres 0,19027, autres/première 1,903. Sans première,
RMS autres 0,1903 déjà proche 0,210 mais inférieur ; avec première
0,2149. Mesuré/autres 1,108. Aucune égalité cap : 0,210 entre autres
seules et total, compatible fenêtre finie/queue.

Cap individuel amplitude : plus grande autre/première 0,452, chaque
suivante en ligne sous première. Mais somme amplitudes autres 200 /
première = 3,208. Beaucoup petites Tours dépassent ensemble première.
RMS autres 1,90 fois RMS première. Donc enroulement borne chacune,
pas ensemble.

Premier zéro ON donne champ première Tour et ordre hauteurs si autres
ON. Si autre OFF haut, horizon fini puis dépassement ; cap universel
équivaut RH (`first_field_iff_riemannHypothesis`). Contacts nesting
reste vrai grandes hauteurs mais ne lit ni poids zeroMult ni somme.

## Conclusion

Oui caps : contacts enroulés, énergie suivante ≤ précédente au raccord
si hauteur avance, fréquence rang capée comptage, multiplicité capée
localement log. Non plafond somme : pas borne utilisable somme autres /
première au même raccord depuis enroulement seul ; somme autres RMS
1,90× première, amplitudes 3,21×. Manquant inchangé : sélection
porteurs/zeroMult + phases/somme, ou cap champ universel = RH.

Fichiers : wrap_caps.py, results.json, lean/WrapCapsBookkeeping.lean
compilé sans sorry.
