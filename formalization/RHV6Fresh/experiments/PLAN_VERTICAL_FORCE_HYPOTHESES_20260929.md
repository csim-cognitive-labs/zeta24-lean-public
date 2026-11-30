# Plan — la force verticale : hypothèses, expériences, verdicts (2026-09-29)

Demande de l'auteur : étudier une force verticale (pas RH) issue de trois éléments indissociables :
(1) annulation des forces horizontales sur la ligne (β et β* se neutralisent, la Tour est bloquée,
seule la verticalité reste) ; (2) la Tour harmonique unique ENTOURE le centre du zéro par sa phase et
son rayon, aucun autre zéro ne peut s'y insérer ; (3) le zéro émet PARCE QU'il est lié à un premier
(pointeur unique, écart, grammaire).

Déjà compilé (non refait) : D1–D4 de `MirrorDegeneracy.lean` (Δβ = 1−2β, dégénérescence totale sur la
ligne, activité totale hors ligne) ; `sameHeight_amplitude_inverts_at_primes` (T ≥ 2, q ≥ 2) ;
`log_amplitude_ratio_eq` (H − V) ; `expectedMinimumPrime_injective` ; `passage_event_increment`.

## Hypothèses (chacune reçoit un verdict compilé : THÉORÈME / RÉFUTÉE / ⟺ RH / OUVERTE)

- **F1a — force horizontale nette** : δ(z) + δ(z*) = 0 pour TOUT zéro (δ = β − ½). La résultante
  horizontale s'annule toujours, hors ligne aussi : elle ne sépare rien.
- **F1b — tension horizontale** : δ(z)² + δ(z*)² = 2δ², nulle ⟺ β = ½. C'est l'énergie horizontale
  qui distingue la ligne (et non la résultante).
- **F1c — énergie verticale de la paire** : V(z,z*) = 0 ⟺ β = ½ ; hors ligne V(z,z*) > 0 petit.
- **F1d — verticalité pure sur la ligne** : tout passage entre deux membres ON a H ≡ 0 pour tout q,
  V > 0, et la poussée verticale ‖zt_l q‖ < ‖zt_e q‖ pour tout q > 0.
- **F2a — la Tour enveloppe son zéro** : (phase, ‖ρ‖) déterminent ρ ; deux zéros distincts ont deux
  Tours distinctes (injectivité polaire).
- **F2b — non-insertion dans les cellules** : « aucun contact d'un autre zéro dans une cellule de la
  Tour de z ». Test : pour z hors ligne, chaque contact du miroir tombe STRICTEMENT dans une cellule
  de z (entrelacement). Attendu : RÉFUTÉE (théorème d'entrelacement).
- **F2c — exclusion arithmétique** : p_min(z*) ≠ p_min(z) (injectivité) : l'exclusion vit dans le
  pointeur premier, pas dans la géométrie des cellules.
- **F3 — liaison au premier** : la grammaire par rang est satisfaite par le passage OFF (déjà G2).
- **F4 — composition** : pour tout OFF (T ≥ 2), F1a, F2a, F2b, F2c, F3 sont VRAIS sur le passage
  miroir ET la force verticale échoue à TOUT premier. Donc F1∧F2∧F3 n'impliquent pas la force
  verticale ; la force verticale (sur tout passage) ⟺ RH.

## Exécution
- Lean (agent Sonnet) : `Terminal/VerticalForce.lean`, importé dans `RHV6Fresh.lean`, `#print axioms`.
- Expérience (agent Sonnet) : E123 sur `e121_tower_data_300.csv` + β synthétiques (0,4 ; 0,2 ; 0,05).
