# Vérification de E321 contre les quatre points de l'auteur (2026-10-16) — et reprise en E322

Texte de l'auteur (collé, 2026-10-16) : « Les composantes ne doivent pas être analysées comme des courbes isolées autour de zéro.
Elles modifient collectivement la reconstruction du comptage autour de li(x). […] commencer par la fonction de Riemann
J(x) = Σ_{p^m ≤ x} 1/m, J = li(x) − Σ_ρ li(x^ρ) − log 2 + ∫_x^∞ dt/(t(t²−1) log t). […] amplitude proportionnelle à x^β/(|ρ| log x),
phase principale T log x − arg ρ ; dépendance radiale normalisée x^{β−1/2}. […] La véritable expérience E321 doit partir de li(x),
ajouter successivement les contributions des fréquences extraites des premiers, puis mesurer les rencontres avec le fond, leurs
déplacements, les amplitudes et les résidus de reconstruction. La propriété nulle part dérivable doit être examinée sur la limite de
cette reconstruction collective. […] La question centrale devient : la reconstruction exacte du comptage des premiers autour de li(x)
impose-t-elle une loi de synchronisation qui interdit à une fréquence de modifier son amplitude normalisée ? »

| point | E321 (livrée) | verdict | ce qui manquait, fait en E322 |
|---|---|---|---|
| 1. composantes collectives, pas des courbes isolées autour de zéro | la mesure était collective (vingt modes extraits de la courbe entière, relus chacun sur la courbe moins les autres) ; mais le canal était le reste lissé de ψ, `Σ Λ(n)(1 − n/x) − x/2 + log 2π`, pas le comptage autour de li ; la « courbe autour de zéro » n'est que l'objet compilé (Tour normalisée), aucune mesure ne la lit isolément | partiel | canal de comptage `J − li`, résidu de reconstruction après chaque fréquence ajoutée au fond, profil du résidu quand une seule fréquence change sa position radiale, les autres fixées |
| 2. formule exacte de J | non utilisée (canal lissé démontré en Lean) | absent | `J(x)` exacte par crible, fond `li − log 2 + Σ_k E1(2k log x)` (identité avec l'intégrale vérifiée), contribution exacte `−2 Re Ei(ρ log x)` (branche de E302), forme normalisée vérifiée à `10⁻⁹` contre `scipy.expi` |
| 3. amplitude `x^β/(|ρ| log x)`, dépendance normalisée `x^{β−1/2}` | vraie ; le canal lissé a la même dépendance normalisée (`x^{β−1/2}/(|ρ||ρ+1|)`), c'est la pente `b` lue à `1/2` | conforme | la même pente lue sur le canal de comptage normalisé `D·log x/√x` : `b = 0 ± 10⁻⁵` aux huit premières fréquences, égale au contrôle ON |
| 4a. partir de li, ajouter successivement, mesurer rencontres / déplacements / amplitudes / résidus | rencontres = contacts de phase (extrema du signal), lues par la progression de phase locale ; déplacement `log λ̂` ; amplitudes ; PAS de résidu de reconstruction après chaque ajout, PAS de rencontre avec le fond li | partiel | rencontres avec le fond = zéros de la contribution (la courbe `li + b_j` recoupe `li`), déplacement `Δu` par fenêtre le long de `u`, résidu RMS après `N = 0…20` fréquences (ζ contre contrôle ON à 5000 zéros) |
| 4b. propriété « nulle part dérivable » examinée sur la limite | non examinée | absent | la limite de la reconstruction collective est `J − F` elle-même : dérivable en tout point qui n'est pas une puissance de premier (dérivée `−1/log x + 1/(x(x²−1) log x)`), sauts `1/m` en `p^m` ; les sommes partielles sont lisses, leur série dérivée terme à terme ne converge pas (termes de module constant `2x^{−1/2}/log x`), et au voisinage d'un premier leur pente croît linéairement en `T_N` (Landau : `T_N/(πp)`, mesuré 1,622 contre 1,719 à `N = 5000`). La propriété « nulle part dérivable » est RÉFUTÉE sur la limite ; comme l'auteur l'anticipait, elle ne résulte pas de l'infinité des fréquences |
| question centrale | la règle mesurée (un seul signal, rencontre de ligne, besoin constant) à vingt fréquences sur le canal lissé | mesurée, non dérivée | sur le canal de comptage : à vingt fréquences, le minimum du résidu de reconstruction quand une fréquence change sa position radiale est à `β = 1/2` (grille 0,005), avec un surcroît de résidu mesuré (26 % à `β = 0,40` ou `0,60` pour la première fréquence, 10 % pour la sixième) ; un seul signal par fréquence ; témoin séparé. C'est la forme mesurée de la loi de synchronisation ; sa forme quantifiée a la force de RH (compilé, `singleSignal_law_iff_riemannHypothesis`) ; elle n'est pas dérivée |

Deux corrections de méthode apparues en refaisant l'expérience (sans effet sur E321, dont le canal est lisse) :
- une fonction en escalier échantillonnée sur une grille porte une erreur de somme de Riemann aux sauts, blanche en fréquence, qui
  déplaçait les phases lues de `~5·10⁻³ rad` ; elle est supprimée en prenant la moyenne exacte de `J` sur chaque cellule ;
- un ajustement non linéaire d'un mode sur tout l'horizon est déplacé en fréquence (`~10⁻²`) par les fréquences non modélisées d'amplitude
  comparable ; toutes les lectures sont faites par différence fenêtrée (Hann) avec le modèle exact de ligne.

Le canal de comptage n'est pas formalisé en Lean (la formule explicite de `J` n'est pas dans le dépôt) ; le but de la chaîne reste écrit
sur le canal lissé (`contactMinusAt w 0 = lineContact T_w 0`), dont les rencontres sont les contacts de phase ; les rencontres avec le
fond li en sont le quart de tour (E302), la même phase les porte.
