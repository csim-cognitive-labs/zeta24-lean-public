# E364–E370 — audit des formules et conventions

## Résultat de l’audit

La couche Lean distingue le reste arithmétique exact `exactRemainder`/`spectralRemainder`, le canal spectral lissé et son complément, ainsi que les modes harmoniques normalisés. Les expériences E364–E370 ajoutent une somme finie explicitement marquée comme troncature.

| Objet | Source actuelle | Convention | Statut |
|---|---|---|---|
| variation d’un zéro | `Terminal/GlobalGapSignature.lean` (`zeroTerm`, `gapVariation`) | terme exact avec dénominateur spectral | identité Lean |
| mode normalisé | `Terminal/HarmonicRestoringLaw.lean` (`zeroTerm_normalized_mode`) | enveloppe `exp((beta-1/2)u)` et fréquence `T` | identité Lean |
| reste arithmétique | `Terminal/InverseReading.lean` (`exactRemainder`, `remainderBetween`) | `psi` moins fond lissé | identité Lean |
| canal spectral | `Terminal/HeightPacket.lean`, `InverseReading.lean` | série collective et complément | identité Lean, sous hypothèses de domaine explicites |
| somme finie E364 | `e364_fixed_spectral_windows.py` | `Q_N(u)=-2 Re sum exp(iTu)/(1/2+iT)` pour N fixé | calcul numérique exact à précision flottante |
| contacts | `Tower/Incidences.lean` | cellules analytiques consécutives | identité Lean |
| inversion des contacts | `TDD_ContactInversion.lean` | largeur positive et contacts authentiques | identité Lean sous hypothèses de contact |

`psi` contient les puissances de premiers via von Mangoldt dans E365. Ce canal n’est pas mélangé avec `pi`/`li` ni avec la formule de comptage `Ei`. Aucune formule de comptage finie n’est présentée comme la formule explicite complète.

## Audit logique

Les fréquences fixes, les coefficients fixes et les phases fixes d’un signal fini ne changent pas d’une fenêtre à l’autre ; seule l’intervalle d’évaluation change. Une inversion directe de contacts récupère les paramètres qui ont servi à produire ces contacts. E367 ne produit pas de contacts depuis les seuls premiers : cette flèche reste absente.

La stabilité de la grammaire mod 6 ne fournit pas, à elle seule, un contrôle signé et uniforme de la somme collective `R`. Le complément spectral infini demeure le terme non contrôlé dans les expériences finies.
