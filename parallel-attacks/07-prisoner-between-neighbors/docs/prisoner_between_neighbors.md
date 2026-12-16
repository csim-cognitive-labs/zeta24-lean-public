# Attaque 07 — Prisonnier entre deux Tours voisines (précédente et suivante)

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée, pas de
route spectrale. Sources lues : `~/workspace/zeta24-tower-wrap-caps/`
(audit enroulement/caps) et attaque 02
`02-wrap-horizon-hierarchy/` (chaîne de raccords, horizon membre haut).
Différence avec 02/03 : ici le membre est pris **entre ses deux
voisines en hauteur**, précédente et suivante — pas seulement membre
bas prisonnier, pas seulement place contacts (TowerRoom, attaque 03).
Question : ce sandwich donne-t-il un cap sur la somme/RMS des autres
Tours, ou une prison OFF plus forte que l'horizon d'un seul côté ?

## Verdict

Non pour le cap somme, oui pour une fenêtre finie précise côté OFF.
Six formes de « prison entre voisines » testées : les trois formes
faibles (ordinal, sous la corde, log-convexe) sont vraies mais ne
capent rien ; les deux formes fortes qui caperaient (corde renversée,
log-concave) sont falsifiées par les agrégats réels audités ; la seule
forme qui télescope en cap somme (prison payée par l'écart entre
voisines) est falsifiée à C = 1 par les données (C ≥ 1,897 déjà à
200 Tours) et le C requis croît sans borne dans le modèle ON
(~ T·log(T/2π)/(8π), déjà ≈ 50 à T = 320). Côté OFF, le sandwich entre
voisines ON est réel mais c'est une **fenêtre finie en x** :
log x* = log(s)/δ, les deux membres naissent dedans à x = 1 et en
sortent par des murs opposés. Elle s'effondre à grande hauteur à δ
fixe, reste immense à δ → 0 : aucun uniforme, comme l'horizon 02,
mais avec un taux conditionnel nouveau (voir §4).

## Définitions (deux observables, à ne pas mélanger)

- Poids variance `w_k = 2/(1/4+γ_k²)` : c'est le « amplitude » de
  l'audit — w₂/w₁ = 0,4524 (max autre/première),
  Σ₂²⁰⁰ w_k/w₁ = 3,2078.
- Amplitude RMS `a_k = √w_k` : a₁ = 0,09999, RMS autres = 0,19027,
  Σ_autres a_k²/a₁² = 3,621.
- Intérieur : k = 2..n−1. La première et la dernière Tour n'ont qu'une
  voisine : une chaîne de prisons intérieures ne borne jamais les bouts.

## 1. Formes faibles : vraies, aucun cap

Pour tout p > 0, `a_k = k^{−p}` satisfait simultanément, à chaque
intérieur (vérifié numériquement k = 2..5000) :

- sandwich strict `a_{k+1} < a_k < a_{k−1}` ;
- sous la corde `a_k ≤ (a_{k−1}+a_{k+1})/2` (convexité) ;
- log-convexe `a_k² ≤ a_{k−1}·a_{k+1}` (sous la moyenne géométrique
  des voisines).

Pourtant p = 1/4 : Σa_k² = 26,9 à n = 200, 1998,5 à n = 10⁶
(diverge) ; p = 1/2 : Σa_k² ~ log n diverge encore ; p = 1 : Σa_k
diverge. Et la constante satisfait le sandwich avec égalités,
somme = n, RMS = √n. **Une chaîne de sandwichs = monotonie, rien de
plus** (Lean : `sandwich_chain_is_monotonicity`,
`constant_sandwich_no_sum_cap`). C'est le même mur que l'attaque 02,
vu depuis les voisines : ≤ sans taux ne somme pas.

Seuil exact en ratio voisin : si `a_{k+1}/a_k = 1 − c/k` (sandwich
strict, ratio < 1 à chaque pas, pour tout c > 0), alors a_k ~ k^{−c} :
somme capée ⟺ c > 1, somme des carrés capée ⟺ c > 1/2. Numérique :
c = 1/4, Σa² autres = 2364 à 10⁶ ; c = 1/2, 16,9 et croît comme
log n ; c = 1, 0,645 borné. Le réel ON est à c → 1 pour a_k
(a_k ~ (log k)/(2πk) par inversion RvM) et c → 2 pour w_k : **le cap
réel vient du comptage des hauteurs (FrequencyCap), pas du sandwich**.
Le sandwich autorise n'importe quel c > 0.

## 2. Formes fortes qui caperaient : falsifiées par les agrégats

**Corde renversée** `a_k ≥ (a_{k−1}+a_{k+1})/2` (concave) : les chutes
d_k = a_k − a_{k+1} sont croissantes ; si d₁ > 0, la chaîne positive
meurt en ≤ a₁/d₁ pas. Réel w : d₁/w₁ = 1 − 0,4524 = 0,5476, donc
longueur ≤ 2 si concave — contre 200 Tours positives. Falsifiée.
(Lean : `concave_chain_dies`.) La direction de la corde est donc
forcée : convexe, celle qui ne cape pas.

**Log-concave** `a_k² ≥ a_{k−1}·a_{k+1}` : les ratios voisins
décroissent ; premier ratio q < 1 ⇒ décroissance exponentielle,
Σ_autres ≤ q/(1−q). Réel w : q = 0,4524 ⇒ borne 0,826 contre
3,2078 mesuré (×3,88). Réel a : Σ_autres a_k²/a₁² ≤ 0,826 contre
3,621 mesuré. Falsifiée des deux côtés. (Lean forme forte :
`uniform_half_ratio_caps`.) Nuance honnête : un plafond de ratio
uniforme q ≥ 0,762 n'est pas falsifié par l'agrégat seul ; il l'est
asymptotiquement, le ratio voisin ON tendant vers 1 (§1, c fini).

## 3. Prison payée par l'écart entre voisines : télescope, mais fausse

La seule forme qui donne un cap somme par télescopage de la chaîne :

    w_k ≤ C·(w_{k−1} − w_{k+1})   pour k = 2..199
    ⇒ Σ₂¹⁹⁹ w_k ≤ C·[(w₁+w₂) − (w₁₉₉+w₂₀₀)] ≤ C·(w₁+w₂) ≤ 1,4524·C·w₁

(sous-chaînes paire/impaire ; Lean : `gap_paid_telescopes`, forme
finie). Or Σ₂¹⁹⁹ w_k/w₁ ≥ 3,2078 − 0,4524 = 2,7554. Donc
**C ≥ 1,897 déjà à 200 Tours : C = 1 est falsifié sur données
réelles.** Pire, aucun C fixe ne survit : modèle ON w ~ 2/T²,
espacement moyen RvM 2π/log(T/2π), le ratio ponctuel requis
w_k/(w_{k−1}−w_{k+1}) ~ T·log(T/2π)/(8π) vaut ≈ 4,1 à T = 50,
11,0 à 100, 50,0 à 320, 202 à 1000, 2933 à 10⁴. L'écart entre
voisines est d'un ordre trop petit pour payer le membre : les Tours
voisines sont presque égales, leur différence ne finance pas leur
somme. Les formes à un seul côté, w_k ≤ C(w_k−w_{k+1}) ou
w_k ≤ C(w_{k−1}−w_k), forcent un ratio uniforme ≤ C/(C+1) :
exponentiel, falsifié comme au §2.

## 4. Membre OFF entre voisines ON : fenêtre finie, sorties opposées

Hauteur T entre voisines γ₋ < T < γ₊, β = 1/2 ± δ. Ratio d'amplitude
RMS contre une voisine de hauteur g (formule attaque 02) :
x^{±δ}·√((1/4+g²)/(1/4+T²)).

- **Membre haut** (1/2+δ) : toujours au-dessus de la suivante (x > 1),
  sous la précédente seulement si x ≤ s₋^{1/δ},
  s₋ = √((1/4+T²)/(1/4+γ₋²)). Sort par le mur du haut.
- **Membre bas** (1/2−δ) : toujours sous la précédente, au-dessus de
  la suivante seulement si x ≤ s₊^{1/δ},
  s₊ = √((1/4+γ₊²)/(1/4+T²)). Sort par le mur du bas — il finit
  sous ses deux voisines, pas prisonnier entre elles.

Les deux naissent dans le sandwich à x = 1 (ordre des hauteurs pur).
Largeur : log x* = log(s)/δ. Le nouveau par rapport à l'horizon 02 :
s est le ratio à la **voisine**, pas à la première Tour, et s → 1 à
grande hauteur (voisines relatives proches), donc la fenêtre
s'effondre :

| T | s₋ (modèle espacement moyen) | log₁₀ x* δ=0,1 | δ=0,01 | δ=0,001 |
|---:|---:|---:|---:|---:|
| 21,02 (k=2, précédente réelle γ₁) | 1,4868 | 1,72 | 17,22 | 172,2 |
| 50 | 1,0645 | 0,27 | 2,71 | 27,1 |
| 100 | 1,0232 | 0,10 | 1,00 | 9,97 |
| 320 | 1,0050 | 0,022 | 0,22 | 2,17 |
| 1000 | 1,00124 | 0,0054 | 0,054 | 0,54 |

À x = 10⁷ (fenêtre mesurée, attaque axe réel), δ = 0,01 : le membre
haut est encore sous sa précédente à T = 21 (ratio 0,79) mais déjà
au-dessus à T = 50 (1,10), 100 (1,15), 320 (1,17). Seuil modèle :
sandwich tenu à x = 10⁷, δ = 0,01 seulement si T ≲ 27. Réciproque
conditionnelle, le seul gain net de l'attaque : **si** une chaîne de
sandwichs entre voisines était établie à un x > 1 fixé pour toutes
les hauteurs, alors δ_k ≤ log(s_k)/log x ~ 2π/(log x · γ_k·log γ_k) :
confinement à la ligne avec taux, plus fort que δ → 0. Mais par la
formule du ratio, « sandwich d'amplitude à x » ⟺ cette borne sur δ :
sans dérivation indépendante du sandwich (contacts/raccords), c'est
une reformulation, pas une preuve. Et l'écart d'échelle avec le canal
contacts est brutal : le slack contacts ordinaire (~ écart π/T) ne
donne que δ ≲ s·T² (attaque 03), là où le sandwich d'amplitude à
x = e exige δ ≲ 2π/(T log T). Entre les deux, tout le problème.

Aucun uniforme en δ : δ → 0 donne x* → ∞ à toute hauteur, comme en
02. Une prison entre voisines observée en fenêtre finie ne falsifie
jamais un OFF assez proche de la ligne ; prison entre voisines pour
tout x ⟺ δ = 0, RH reformulée pour ce membre.

## Hypothèses / contrôles / falsifications

| Hypothèse ajoutée | Verdict |
|---|---|
| Sandwich ordinal strict entre voisines | Vrai (ON), aucun cap : k^{−1/4} |
| Sous la corde / log-convexe | Vrai pour les lois de puissance, aucun cap |
| Corde renversée (concave) | Falsifiée : chaîne mourrait en ≤ 2 pas, réel 200 |
| Log-concave (ratios voisins décroissants) | Falsifiée : borne 0,826 contre 3,208 / 3,621 |
| Payé par l'écart voisines, C = 1 | Falsifiée sur agrégats : C ≥ 1,897 à 200 |
| Payé par l'écart, C fixe quelconque | Falsifiée modèle ON : C requis ~ T log T/(8π) → ∞ |
| Ratio voisin ≤ q < 1 uniforme | q ≥ 0,762 requis par l'agrégat ; ratio réel → 1 |
| Sandwich OFF entre voisines ON, tout x | ⟺ δ = 0 : RH reformulée, pas acquise |
| Sandwich OFF à x fixé, toutes hauteurs | Donne δ_k = O(1/(γ log γ)), mais équivalent à la borne : circulaire sans source indépendante |

Tests décisifs proposés (données non présentes dans les agrégats
audités, à faire sur la liste réelle des γ) : (i) ratio ponctuel
w_k/(w_{k−1}−w_{k+1}) contre la prédiction T·log(T/2π)/(8π) ;
(ii) ratio voisin a_{k+1}/a_k contre 1 − c/k, c mesuré ~1 ;
si (i) restait borné, la route télescopique rouvrirait — le modèle
dit le contraire, de loin.

## Limites

- Données réelles limitées aux agrégats audités (max, somme 200, RMS) ;
  aucun γ individuel au-delà de γ₁, γ₂ (attaque 02) n'est dans les
  sources lues. Les lignes T ≥ 50 utilisent l'espacement moyen RvM :
  modèle étiqueté, pas mesure ; les espacements réels fluctuent, s₋
  individuel peut être plus grand (grand écart local = fenêtre plus
  large) ou plus petit.
- Le modèle asymptotique suppose la loi ON w = 2/(1/4+γ²) et le
  comptage RvM ; il sert à falsifier des formes de prison, pas à
  établir un plafond.
- Lean = bookkeeping abstrait entier (sandwich constant sans cap,
  chaîne concave qui meurt, télescopage écart-payé fini, ratio 1/2
  exponentiel, sorties par les deux murs, chaîne = monotonie),
  compilé Lean 4.15.0, aucun sorry. L'analyse continue est dans ce
  rapport, pas formalisée. Les sources Lean privées ne sont pas dans
  le workspace : énoncés repris de l'audit, non re-compilés ici.

## Conclusion

Entre ses deux voisines, un membre ON est prisonnier au sens ordinal
— et c'est tout ce que le voisinage donne gratuitement : monotonie
sans taux, somme non capée, exactement le mur de l'attaque 02. Toute
forme de prison entre voisines assez forte pour caper la somme est
soit falsifiée par les agrégats réels (concave, log-concave,
écart-payé C = 1), soit exige un C qui croît comme T log T. Le
sandwich OFF entre voisines ON est une fenêtre finie en x,
log x* = log(s)/δ, sorties par murs opposés, qui s'effondre à grande
hauteur : bon détecteur conditionnel avec taux δ_k = O(1/(γ log γ))
si on savait l'établir indépendamment, reformulation circulaire
sinon. Manquant inchangé : sélection des porteurs / zeroMult, ou
plafond somme indépendant — le voisinage seul ne le fournit pas.

Livrables : `prisoner_between_neighbors.py`, `results.json`,
`lean/PrisonerBetweenNeighbors.lean` (compilé, aucun sorry).
