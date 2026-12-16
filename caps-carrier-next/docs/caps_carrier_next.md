# Caps + sélection porteurs + prison entre voisines — attaque suivante

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Indices caps/enroulement intégrés sans restructurer les pistes.
Base : audits carrier selection + wrap caps.

## Verdict simple

Combiner caps individuels, FrequencyCap, enroulement, concentration
porteurs ne borne toujours pas somme autres Tours même raccord à
précision utile. Prison entre voisines réelle en amplitude si ON,
mais faible : voisines proches en hauteur, horizon évasion membre
haut court dès rangs moyens. Signes contacts annulent beaucoup en
baseline, mais sélection/multiplicité peut défaire annulation.
Budget variance total aide, intervalles restent 5 à 15 fois excès OFF.

## Théorèmes compilés relus avant inventer

FrequencyCap.lean :
- `lower_cap`, `upper_cap` : hauteur rang capée comptage, constantes
  existentielles.
- `zeroMult_le_Ncount` : multiplicité ≤ comptage fenêtre unité.
- `upperCount_le_card_mul` : comptage multiplicité ≤ points ×
  A0 log(a+3), A0 existentiel.
- `caps_count_off_pairs_twice` : paire OFF compte deux fois.
- `contact_interval_ge_of_height_le`, `contact_interval_lt_of_lt_height` :
  pas contact π/T capé par hauteur.

PrimeCapsContactsBridge.lean :
- `pair_blind_to_caps_and_steps` : paire même hauteur/pas/foules,
  caps aveugles radial.
- `crowd_family_contacts_cap`, `crowd_transition_cap`,
  `tail_unit_window_cap` : contacts foule, transitions, queue par
  fenêtre unité capés A0 log, A0 existentiel.
- `primeDetermined_demand_decomposition` : demande = foule + queue.
- `crowdRadialRigidity_iff_riemannHypothesis'` : rigidité radiale
  foule = RH.

ContactRealValue / MeetingCellSigns :
- `contactRealValue_alternates`, `contactRealValue_mul_pos` :
  signes contacts alternent, même indice même signe.
- `collectiveAxisSum_at_contact` : somme collective au contact =
  valeur propre + autres hors contacts.
- `meetingCell_telescope`, `meeting_sign_series`,
  `meetingCell_series_read_by_frequency` : cellule télescope,
  signe lu par déplacement/fréquence.

LocalRaccordCaptivity / TowerHierarchy :
- `tower_le_iff_local_budget`, `local_captivity_computed` :
  captivité locale ⟺ budget ⟺ hauteur avance.
- `captivity_renewed_along_chain`, `chain_interior_steps_ge_one` :
  chaîne budgets laisse croître borne, pas décroissance cumulée.
- `raccordHierarchy_iff_riemannHypothesis`.

FirstTowerHorizon :
- `inside_field_of_parameters`, `lower_member_prisoner`,
  `mirror_pair_has_prisoner` : membre bas prisonnier toujours.
- `upper_member_ratio`, `upper_member_escapes_iff`,
  `upper_member_exact_horizon` : membre haut échappe x^δ >
  rapport supports.
- `upper_member_gain_must_be_financed` : lecture globale, pas budget
  raccord.

## Test combiné raccords, 200 Tours

Baseline m=1, somme autres, annulation |somme|/somme absolue :
101 somme -0,01584, annulation 0,094, positifs 102/199 ;
547 somme +0,00999, annulation 0,041 ;
1013 somme -0,00913, annulation 0,110 ;
5003 somme -0,00094, annulation 0,109.
Signe contribution contre parité contact proxy : accord 0,425 à
0,54, pondéré amplitude 0,419 à 0,591. Pas loi signe raccord simple.

LP relaxations somme totale, m_i≥1, m_i≤A0 log(γ+3) :
A0=1 optimiste, sans budget variance, intervalles
101 [-0,344 ; 0,254], 547 [-0,449 ; 0,500],
1013 [-0,207 ; 0,147], 5003 [-0,021 ; 0,016].
Avec budget variance total identifié :
101 [-0,087 ; 0,040], 547 [-0,139 ; 0,164],
1013 [-0,111 ; 0,073], 5003 [-0,011 ; 0,009].
A0=2 + budget : à peine plus lâche, budget domine.
Excès OFF RMS β=0,4 : 0,00020, 0,00035, 0,00012, 0,000033.
Intervalles combinés encore centaines fois excès en largeur,
absorption facile. m_i dans [0,1] seul déjà [-0,098 ; 0,077] à 101.

Calibration FrequencyCap baseline : max 2 Tours connues par fenêtre
unité, A0 nécessaire 0,42 à hauteur 111. Mais A0 théorème
existentiel non explicite, cap multiplicité A0 log reste ≥2,8
première Tour si A0=1, trop lâche sélection.

Budget chaîne locale : transport raccords 101→547→1013→5003
produit 7,04 si β=0,5, 10,40 si β=0,6, 18,67 si β=0,75.
Répéter budget local ne resserre pas, borne croît.

## Prison entre voisines

Amplitude suivante/précédente si ON :
Tour2/1 0,673, 3/2 0,841, 6/5 0,876, 11/10 0,940,
26/25 0,960, 51/50 0,980, 101/100 0,995, 200/199 0,998.
Chaque suivante prisonnière sous précédente, mais presque égale
rangs moyens/hauts.

Horizon évasion membre haut contre voisine précédente,
x=(γ_next/γ_prev)^(1/δ) :
δ=0,1 : Tour2 x=53,0, Tour3 x=5,68, Tour11 x=1,86,
Tour51 x=1,22, Tour200 x=1,02.
δ=0,01 : Tour2 x=1,7e17, Tour11 x=505, Tour51 x=7,38,
Tour200 x=1,22.
Donc prison voisine forte seulement premières Tours ou δ minuscule.
Aux raccords p≥101, membre haut rang≥10 δ=0,1 déjà échappé champ
voisine. Membre bas reste prisonnier, paire garde un prisonnier,
pas les deux.

Borne densité somme variance : si N(t)≤A0 log(t+3), intégration
parties donne somme variance depuis γ1 ≤0,0613 si A0=1,
≤0,1226 si A0=2, contre total identifié 0,0462, autres 0,0362.
Cap densité A0=1 déjà 1,33 fois total, A0 inconnu théorème.
Densité attendue intégrale 0,0408, proche mais pas borne prouvée
précise même raccord/signes.

## Limites / manquant

- Caps comptent hauteurs/multiplicités, aveugles radial et signes
  raccord (`pair_blind_to_caps_and_steps`).
- Annulation baseline réelle, non protégée sélection : LP montre
  multiplicité capée + budget variance laisse absorption.
- Prison voisine amplitude, pas somme ; horizon court rangs moyens.
- Chaîne budget local croît, pas prison globale.
- Manquant inchangé : borne sélection premières porteurs +
  multiplicité/queue explicite + contrôle phases/signes même raccord,
  ou rigidité radiale = RH.

Lean bookkeeping compilé sans sorry :
`lean/CapsCarrierNextBookkeeping.lean`.
Scripts/résultats : `caps_carrier_next.py`, `results.json`,
`neighbor_prison.py`, `neighbor_results.json`.
