# E141–E145 — Résidu de changement et prédicteur (auteur, 2026-10-01)

Code : `RHV6Fresh/Terminal/ChangePredictor.lean`. Aucune prémisse ajoutée, aucun membre hors ligne posé, `PNoRegimeChange` non utilisée.

## Objet

`D = X_réel − X_ligne = arctan(2T) − arctan(T/β) = −T·log r`, lu sur le membre d'arrivée. Cible : une quantité arithmétique antérieure à l'arrivée, égale à `D`, et nulle dans l'état engagé.

## Résultats

| Expérience | Question | Résultat compilé | Statut |
|---|---|---|---|
| E141 | toutes les lectures du changement coïncident-elles ? | `change_detector`, `passage_change_detector` : position radiale, phase, facteur radial, contacts, position de l'occurrence, déplacement sur le passage, régime du passage suivant ⟺ `D = 0` ; fenêtre `−1/(2T) < D < 1/T` ; registre `D_l = ΔΠ − H − T_e·log(p_{n+1}/p_n)` depuis la ligne | acquis |
| E142 | existe-t-il `D̂ = F(T_n, rang)` ? | `predictor_exists` : oui, par l'existence du générateur, donc la signature ne suffit pas ; candidats sur formule : réponse au premier ordre (aveugle à `regimeWitness`), exposant de croissance du reste arithmétique (encadrement de `D`) | candidats |
| E143 | `D̂ = D` ? | `changeResidue_enclosed_by_remainder_growth` : exact pour l'encadrement par la croissance | acquis pour ce candidat |
| E144 | `D̂ = 0` dans l'état engagé ? | `changeResidue_vanishes_iff_remainder_sqrt_growth` : ⟺ borne en `√x` du reste | ouvert |
| E145 | propagation | `predictor_closes`, `engaged_persists_of_predictor` | acquis sous hypothèses |

## Bornes

- `predictor_pair_iff_heightOnly` : « un prédicteur exact et nul dans l'état engagé existe » ⟺ loi « seule la hauteur évolue ».
- Le registre donne `D` depuis `ΔΠ`, mais `ΔΠ` est lu sur l'arrivée : aucun énoncé des bases ne le fixe.
- Contrôles : `engagedBreakWorld_change_detected`, `regimeWitness_change_detected`.

## Non compilé

Une formule arithmétique de `D̂` propre à chaque passage (fonction de `T_n` et des premiers jusqu'au rang `n + 1`) ; la borne en `√x` du reste.
