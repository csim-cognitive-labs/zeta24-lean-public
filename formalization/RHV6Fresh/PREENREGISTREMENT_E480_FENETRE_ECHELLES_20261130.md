# Pré-enregistrement E480 : fenêtre d'échelles au raccord (directive de l'auteur, 2026-11-30)

Écrit avant toute compilation. Module isolé `RHV6Fresh/Terminal/ScaleWindowObligation.lean` ; `DemonstrationChain.lean`
non modifié. Variable de la fenêtre : `x` réel, fenêtre `[Y, Y^{3/2}]`.

Quantité comparée (définition prise dans la rédaction de M. Rubinstein, `zeta-paper_v2.tex`, partie I, §I.1, lue le
2026-11-30 ; elle n'est pas notre travail) : `G(x) = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1+γ)x`. Terme d'une paire de
zéros conjugués, même normalisation : `−2 x^β/|ρ(ρ−1)| · cos(T log x − arg ρ(ρ−1))`.

| # | Lemme visé | Hypothèses | Réussite |
|---|---|---|---|
| W1 | toute fenêtre avec `4π ≤ T log Y` contient une phase minimale | `T>0`, `Y>1` | compilé, axiomes standard |
| W2 | pour `θ<β`, à toute grande échelle `Y` le terme de la paire dépasse `x^θ` quelque part dans la fenêtre | `T>0` | idem |
| W3 | la pente de la somme de `G` saute de `Λ(p)/p` au premier `p` | `p` premier | idem |
| W4 | indépendance : la fermeture des constantes de W1–W3 et des deux énoncés manquants ne contient ni `RiemannHypothesis` ni `ExpectedFrequencyRises` | | contrôle exécuté dans le module |
| W5 | conditionnel : (dépassement de `G` sous un zéro à droite de `θ`) et (plafond de `G` sur des fenêtres arbitrairement grandes) entraînent RH, puis H4 | deux hypothèses nommées, jamais posées | compilé |

## Règles de lecture (écrites d'avance)

* W2 porte sur **un** terme. Elle ne dit rien de `G` : la réintégration des autres zéros est le premier lemme manquant.
* Aucune compensation statistique ni logarithmique n'est supposée. Aucun plafond sur `G` n'est affirmé.
* « H4 » est lu comme l'énoncé recommandé d'E351 : `0 ≤ windowDrift ⟨p.zLaterMember, hL⟩ r 1`. Si l'auteur visait un
  autre H4, W5 est à refaire.
* Le théorème terminal et sa prémisse `ExpectedFrequencyRises` restent inchangés.
