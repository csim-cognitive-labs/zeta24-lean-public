# Attaque 6/6 — Horloge grammaire des premiers vs Tours contacts/porteurs

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Route Tours = contacts/écarts/mot/inversion/paire miroir/sélection porteurs,
pas spectral.

## Question

L'horloge des transitions (switch 0,571 à 10^6 → 0,539 à 10^14 ; âge
résiduel +0,99 pt à 10^12, +0,67 pt à 10^14, fenêtres larges) contraint-elle
les contacts/porteurs des Tours au raccord, ou reste-t-elle une statistique
des premiers seuls ?

## Point structurel d'abord

La contribution d'une Tour au raccord, c_i(a,p,b), ne dépend que du triplet
(a,p,b) et de γ_i. L'âge, le dwell et le mot passé n'y entrent pas.
De plus, le type de transition d'un pas est exactement l'écart mod 6
(stay : 0, 1→5 : 4, 5→1 : 2) : la grammaire d'un pas EST le mot des écarts.
Le seul contenu de l'horloge au-delà des écarts (g1=p−a, g2=b−p) est donc
l'histoire : âge du run, dwell précédent. Tout effet sur les contacts doit
être médié par la distribution des écarts. Lean bookkeeping compilé sans
sorry : même triplet + mêmes porteurs ⇒ même somme, quelle que soit
l'histoire ; changer les porteurs, en revanche, change la somme.

## Test

41 533 raccords, premiers ≤ 5·10^5, S = somme des 200 premières Tours
c_i(a,p,b). Switch mesuré 0,589 (cohérent avec la relaxation connue).

1. **Effets fixes (g1,g2) exacts** (64 strates ≥ 200 raccords, n=29 162),
   S ~ strate + log p, puis âge : corrélation partielle âge→S = **−0,0055**,
   permutation de l'âge intra-strate (1 000 tirages) : écart-type nul 0,0072,
   **p = 0,48**. Nul propre. Corrélation brute âge–S : 0,002.
2. **Hors-échantillon** (split aléatoire) : géométrie seule vs
   géométrie+grammaire (état, âge, switch précédent, dwell, écart précédent) :
   ΔR² = −0,0001 (S brut), +0,0007 (S normalisé par l'échelle du raccord).
   La grammaire n'ajoute rien ; seule, R² ≈ 0,0001–0,0007.
3. **Contrôle Markov** (matrice de transition réelle, écarts rééchantillonnés
   par type de transition) : le hazard par âge réel monte 0,567 → 0,610 →
   0,626 → 0,633 (âges 1–4), le Markov reste plat ≈ 0,59 : l'horloge est
   bien réelle côté premiers. Mais à (g1,g2) fixés, la dispersion résiduelle
   de S est la même : réel 0,00202, Markov 0,00193. Les contacts lisent la
   géométrie des écarts, pas l'histoire de l'horloge. (S Markov global plus
   dispersé, 0,00267 contre 0,00186, uniquement parce que des écarts
   indépendants produisent plus de grandes paires (g1,g2) : encore un effet
   de distribution d'écarts, pas de porteurs.)

## Falsifications

- « L'âge/dwell contraint la somme des Tours au raccord » : **réfutée** à
  écarts fixés (p permutation 0,48), et structurellement impossible hors
  médiation par les écarts (c_i ne voit que le triplet).
- « L'horloge lit la sélection des porteurs m_i » : **réfutée** — même
  triplet, histoires différentes, même somme ; m_i reste libre exactement
  comme dans l'audit sélection des porteurs (multiplicité arbitraire non
  bornée par le canal contacts). L'horloge n'ajoute aucune borne sur m_i,
  ni inférieure sur les premiers porteurs, ni supérieure sur la queue.
- « L'horloge est un artefact Markov » : réfutée aussi, dans l'autre sens —
  hazard par âge réel croissant, Markov plat ; âge résiduel déjà mesuré
  +0,99/+0,67 pt en fenêtres larges. C'est une vraie statistique des
  premiers, simplement sans prise directe sur les Tours.

## Le seul canal restant, et sa taille

L'âge prédit faiblement le prochain pas (hazard croissant, résidu
+0,7 à +1 pt loin), donc la classe mod 6 du prochain écart g2, donc la
distribution du prochain raccord. C'est un canal prédictif sur les écarts
futurs, d'effet mesuré sur S : corrélation brute 0,002. Il ne borne ni les
porteurs, ni la somme des autres Tours au même raccord — le manquant de
l'attaque Tours (borne indépendante sélection/queue sans supposer la ligne)
reste inchangé.

## Verdict

Horloge = statistique des premiers, réelle et non markovienne, mais
**sans contrainte sur contacts/porteurs** au-delà du mot des écarts qu'elle
partage déjà avec les Tours. Sa valeur pour le projet est ailleurs :
comparaison protéines/gènes (dwell, âge, flèche opposée) et prédiction
faible du prochain écart — pas la fermeture du plafond 0,210/0,215.

Fichiers : `grammar_clock_towers.py`, `results.json`,
`lean/GrammarClockTowers.lean` (compilé, sans sorry).
