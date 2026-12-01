# Rapport — géométrie des contacts sur l'axe réel : valeurs réelles, inversion tangentielle, entrelacement, somme collective, ON/OFF
(objectifs de l'auteur du 2026-11-03 ; dépôt `csim-cognitive-labs/zeta24-lean`, branche `main`)

## 0. Réponse aux sept points de l'auteur

| Point | Compilé (`Terminal/ContactRealValue.lean`) | Mesuré |
|---|---|---|
| 1. valeur réelle à chaque contact, signe et amplitude | `towerValue_at_contact` : `v_k = (−1)^k C_k^β/‖ρ‖`, partie imaginaire nulle | E420 : forme fermée tenue à 7e−16 sur 5,2 M de contacts |
| 2. alternance entre contacts consécutifs | `contactRealValue_succ`, `contactRealValue_alternates` (`v_{k+1} = −e^{βπ/T} v_k`) ; `contactRealValue_mul_pos` (même signe à même k pour toutes les Tours) | E420 : 0 paire de même signe |
| 3. hauteur et position radiale par inversion tangentielle | `height_of_contact_log_step`, `radial_of_contact_tangent` (`β = T/tan(T log C_k − kπ)`), `radial_of_contact_value_ratio` | E420 : T à 7e−10, β à 3e−10 (amplitudes) ; tangente conditionnée en T²·ε |
| 4. évolution des amplitudes quand la Tour s'enroule | `log_abs_contactRealValue` : affine en k, pente βπ/T | E420 : pente mesurée = βπ/T à 16 chiffres ; doublement tous les T log 2/(βπ) contacts |
| 5. entrelacement des contacts de Tours différentes | `interleaving_offset`, `cycleIndex`, `interleavingCount_bounds` (⌊T₂/T₁⌋ ou ⌈T₂/T₁⌉, pour tout β), `contact_displacement_lt_half_step`, `mirror_contacts_coincide_iff` | E421 : bornes tenues sur 10 paires jusqu'à 2 001 052 ; phases équiréparties ; prédiction « un cran » réfutée (jusqu'à 72 crans) |
| 6. somme collective aux contacts, contributions des autres Tours à la même position | `collectiveAxisSum`, `collectiveAxisSum_at_contact` (valeur propre réelle + autres Tours à x) | E422 : part propre 0,8 (Tour 1) à 0,01 (rang 1000) ; reste de phases plates, rms 3–4 ; stabilisé à 2 001 052 |
| 7. comparaison ON/OFF aux contacts déplacés, avec les valeurs | mêmes identités à β ≠ ½ ; `contact_radial_factor` (déplacement), `contactRealValue_mul_pos` (même signe), `mirror_contacts_coincide_iff` | E423 : déplacement (½−β)/T² constant en k, < demi-pas ; rapport des modules x^{β−½}·|ρ_½|/|ρ_β| exact ; paire miroir : passages distincts, membre 1−β dominant ; invisible dans S_F (≤ 7,5e−4) |

## 1. Compilé
`RHV6Fresh/Terminal/ContactRealValue.lean` : 32 déclarations, aucun `sorry`, axiomes `[propext, Classical.choice, Quot.sound]` sur
les sept `#print axioms` ; isolé (non importé par `RHV6Fresh.lean`) ; balayage `grep` des identifiants avant création (aucune
collision) ; `lake build RHV6Fresh.Terminal.ContactRealValue` : 3 911 tâches ; `lake build RHV6Fresh` (cible par défaut) :
9 064 tâches, succès. Trois tentatives de compilation (journaux `E420_ContactRealValues/logs/lean_attempt{1,2,3}.log`) :
1) sept erreurs (réécriture polaire, argument implicite, `field_simp` incomplet, `le_or_lt` inconnu, `push_neg` déprécié,
injectivité d'arctan sur une différence) ; 2) une erreur restante (ordre d'un produit dans `contactAt_ratio`) ; 3) succès.
Aucun énoncé affaibli entre les tentatives ; seules les preuves ont changé.

## 2. Mesuré (pré-enregistré au commit b89b57b5, puis exécuté ; 2 001 052 zéros ; jumeaux mpmath ; synthétique séparé)
E420 (2 s), E421 (75 s + 23 s), E422 (120 s après une passe interrompue pour mémoire), E423 (17 s). Détails dans les
`RESULTS.md`. Corrections consignées : E421 (fenêtre sans intervalle complet → sous-famille dédiée), E422 (histogramme sur
sous-échantillon). Une prédiction pré-enregistrée est réfutée (E421 : « au plus un cran »).

## 3. Ce que la géométrie des contacts dit, et ne dit pas
* Chaque contact porte une valeur réelle exacte dont le signe est fixé par l'indice (le même pour toutes les Tours) et dont
  l'amplitude croît géométriquement avec l'enroulement ; deux contacts consécutifs et leurs valeurs rendent T et β exactement.
* L'entrelacement de deux Tours est fixé par le rapport des hauteurs à une unité près ; la position radiale ne le modifie que
  par un décalage inférieur au demi-pas de la Tour déplacée, décalage qui vaut pourtant des dizaines de crans dans une fusion
  dense. Les contacts d'une paire miroir hors ligne sont distincts, à un écart (1−2β)/(πT) pas.
* Aux contacts d'une Tour, la somme collective est la valeur propre plus les autres Tours hors contact, de phases plates ;
  elle n'est pas dominée par l'hôte au-delà des premiers rangs. Les contacts ne sont pas des points remarquables de la somme.
* ON et OFF à même hauteur partagent signes, indices et entrelacement ; ils diffèrent par l'amplitude x^β et par le décalage
  de phase. **Aucune contrainte nouvelle n'apparaît** : rien dans ces identités n'oblige β = ½. Conforme à la consigne :
  cette géométrie est soumise à la compilation et à la mesure sans présumer qu'elle exclut les zéros OFF ; elle ne les exclut
  pas. Le manque unique reste celui de §19.35.3 / §19.37.4.

## 4. Lecture de la position radiale depuis les contacts : deux canaux, une information
La tangente lit β dans la phase résiduelle (position du contact dans son cycle), le rapport d'amplitudes le lit dans la
croissance ; ce sont les deux faces de `arctan(T/β)` et de `C^β`. Numériquement, la phase résiduelle se dégrade en T²·ε, le
rapport d'amplitudes non. Toute tentative future de lire β « par les contacts » doit passer par les amplitudes ou par une
phase relative (entre Tours), jamais par la phase absolue à grande hauteur.
