# Pré-enregistrement E481 : fenêtre ancrée au premier partagé, sur le porteur OFF (2026-11-30)

Écrit avant compilation. Module isolé `RHV6Fresh/Terminal/ScaleWindowAtRaccord.lean`. Complète E480 sur deux consignes
de l'auteur non respectées : ancrage à `M_n` et miroir au seul porteur OFF. `DemonstrationChain.lean` inchangé.

| # | Lemme visé | Réussite |
|---|---|---|
| R1 | bornes explicites de la fenêtre : `1 < Y`, `4π ≤ T log Y`, `‖ρ(ρ−1)‖ < 2 Y^{β−θ}` suffisent au dépassement du terme d'une paire dans `[Y, Y^{3/2}]` | compilé, axiomes standard |
| R2 | sur un porteur OFF : le miroir est à droite d'un demi ; pour `Y ≥ M_n` sous les bornes de R1, dépassement du terme du miroir en un `x ≥ M_n` de la fenêtre | idem |
| R3 | conditionnel : dépassement de `G` forcé par tout porteur OFF et plafond de `G` entraînent « aucun porteur OFF », puis RH | compilé, deux hypothèses nommées, jamais posées |
| R4 | R1, R2 et l'énoncé de dépassement ne dépendent ni de `RiemannHypothesis` ni d'`ExpectedFrequencyRises` | contrôle exécuté |

Règles de lecture : les bornes de R1 ne sont pas garanties en `Y = M_n` (la troisième exige `Y` grand devant la
hauteur) ; `M_n` n'est donc qu'une borne inférieure de la fenêtre. `WindowCeiling` a la force de RH (il en découle
classiquement, et il l'entraîne avec le dépassement) : R3 n'est pas une réduction.
