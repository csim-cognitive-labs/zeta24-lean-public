# Attaque 4/6 — FrequencyCap / zeroMult / sélection des porteurs

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Route Tours axe réel : contacts, raccords, sélection des porteurs.
Pas de route spectrale.

Base relue : `zeta24-carrier-selection/docs/carrier_selection.md`,
`zeta24-tower-wrap-caps/docs/tower_wrap_caps_audit.md`,
`zeta24-caps-carrier-next/docs/caps_carrier_next.md`,
`zeta24-towers-real-axis-attack/docs/towers_real_axis_attack.md`.

## Question et critères de falsification (fixés avant lecture des résultats)

FrequencyCap donne, d'après les audits : `lower_cap`/`upper_cap`
(hauteur du rang k bornée par comptage Riemann–von Mangoldt),
`zeroMult_le_Ncount` (multiplicité ≤ comptage en fenêtre unité),
`upperCount_le_card_mul` (comptage ≤ points × A0·log(a+3)),
`caps_count_off_pairs_twice` (paire OFF compte deux fois).
Constantes A0/C/T0 existentielles, non explicites.

Le cap suffirait s'il donnait, sans supposer la ligne :

- **C1 (plafond)** un RMS max ≤ identifié + gap = 0,214944 + 0,004145
  = 0,219089 ;
- **C2 (raccord)** une largeur d'intervalle de la somme des autres Tours
  au même raccord ≤ 2 × excès RMS d'une paire OFF β=0,4 (échelle
  d'absorption à exclure) ;
- **C3 (queue)** une queue négligeable à l'échelle du gap, ou bornée
  assez finement pour ne pas rouvrir C1/C2.

## Verdict

**Falsifié sur C1, C2, C3, même sous la forme la plus forte du cap
(budget cumulatif).** Un seul point partiel en faveur du cap, honnête :
si le compte par fenêtre unité était *exact* (extra E=0, ce que
FrequencyCap ne donne pas), l'allocation libre dans les fenêtres
épinglerait le RMS à [0,214933 ; 0,214956] — mais pas la somme au
raccord (largeur 10 à 36 fois l'échelle C2), et pas le β.

Le cœur du blocage tient en un nombre : rester dans le gap autorise
au plus **δm₁ = 0,180 copie** de la première Tour. Toute borne de
multiplicité entière qui n'exclut pas m₁=2 laisse passer une copie
entière, 5,6 fois le budget. FrequencyCap, avec constantes
existentielles, n'exclut même pas numériquement m₁=3 (cap
A0·log(γ₁+3) ≥ 2,8 si A0=1, audit caps/carrier).

## Concentration et queue (200 Tours exactes + queue identifiée)

Poids w_i = 2/(1/4+γ_i²), variance totale identifiée 0,046201.

| famille | part variance | RMS famille | RMS queue au-delà |
|---|---:|---:|---:|
| 1 Tour | 21,6 % | 0,1000 | 0,1903 |
| 5 | 47,0 % | 0,1474 | 0,1565 |
| 10 | 58,6 % | 0,1645 | 0,1383 |
| 50 | 80,3 % | 0,1926 | 0,0955 |
| 100 | 86,5 % | 0,1999 | 0,0789 |
| 200 | 91,1 % | 0,2051 | 0,0643 |

Porteurs effectifs (participation) : 9,3 sur les 50 premières,
11,9 sur 200. Gini des poids (200) : 0,807. Fréquence observée :
184 fenêtres unité à 1 Tour, max 2 par fenêtre, écart min 0,498
(rang 186), densité principale 0,129 à γ₁ contre 0,660 à γ₂₀₀.

Queue : RMS au-delà de 200 = 0,0643, soit **15,5 × le gap** (C3
falsifié comme négligeabilité). L'asymptotique densité
(log(T/2π)+1)/(πT) colle à la queue identifiée au-delà de 200 au
rapport 1,00001 — mais c'est l'identification sous hypothèse ligne,
pas une borne prouvée : un cap de densité avec constante C=1 donne
une borne de queue 1,19 × l'actuelle, C=2 → 1,39 ×, C=5 → 1,97 ×.
Modèle synthétique (inversion du comptage principal, rangs
201–5000) : queue RMS encore 0,0479 au-delà du rang 500, 0,0379
au-delà de 1000, 0,0213 au-delà de 5000. La queue décroît en
√(log T/T), trop lentement pour fermer quoi que ce soit seule.

## Cap par zéro : m_i ∈ [1,M] (porteur nommé)

| M | RMS max | contre C1 (≤0,219089) |
|---:|---:|---|
| 2 | 0,3040 | 1,39 × le seuil |
| 3 | 0,3723 | 1,70 × |
| 5 | 0,4806 | 2,19 × |
| ⌈log γ⌉ (3 à γ₁, 6 à γ₂₀₀) | 0,4496 | — |
| ⌈½ log γ⌉ (2 à γ₁) | 0,3329 | — |
| ⌈log γ/π+1⌉ (2 à γ₁) | 0,3523 | — |

Même le cap optimiste M=2 partout falsifie C1 largement. Au raccord,
m_i ∈ [0,1] seul donne déjà des largeurs de somme (200 Tours) de
0,1747 (101), 0,2457 (547), 0,0836 (1013), 0,0087 (5003), soit
**427 ×, 354 ×, 351 ×, 131 ×** l'échelle C2. L'extension synthétique
201–5000 élargit encore ces largeurs (modèle : 0,203 / 0,306 /
0,186 / 0,102 au total) : tronquer à 200 Tours sous-estime
l'intervalle, ne le surestime pas.

## Budget par fenêtre seule (sans cumul) : très faible

Extra E=1 par fenêtre unité, porteurs nommés, allocation adverse :
RMS max 0,2964 ; E=⌈0,5 log T⌉ : 0,3786. Sans borne cumulative,
chaque fenêtre dépense son extra indépendamment (≈184 fenêtres
occupées). Au raccord 101, l'intervalle nommé E=1 est
[−0,0461 ; −0,0387] contre baseline −0,0211 : déplacement massif
même si la largeur paraît petite (fenêtres singleton : la copie
extra est forcée sur l'unique porteur des deux côtés).

## Budget cumulatif : forme la plus forte, encore falsifiée

`lower_cap`/`upper_cap` bornent le compte cumulé : l'extra total
jusqu'à hauteur T est ≤ erreur de comptage B. Adversaire : B copies
extra au total, ≤1 extra par fenêtre, allouées au meilleur gain.

| B | RMS max nommé | RMS min (supprimer B plus gros) | largeur raccord 101 / C2 | 547 | 1013 | 5003 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0,2371 | 0,1903 | 33 × | 13 × | 6,2 × | 2,0 × |
| 2 | 0,2464 | 0,1780 | 62 × | 25 × | 12 × | 4,1 × |
| 3 | 0,2528 | 0,1688 | 88 × | 37 × | 18 × | 6,1 × |
| 5 | 0,2606 | 0,1565 | 133 × | 59 × | 30 × | 10 × |
| 10 | 0,2707 | 0,1383 | 219 × | 108 × | 58 × | 20 × |

Scénarios d'erreur de comptage à T=396 (γ₂₀₀), constantes **non
revendiquées** puisque celles du théorème sont existentielles :
0,137·log T = 0,82 ; +1 → 1,82 ; 0,5·log T = 2,99. Donc même le
scénario le plus optimiste laisse B≈1 copie extra, et B=1 suffit :
RMS 0,2371 > 0,219089 (C1 falsifié), raccord 101 élargi 33 × C2
(C2 falsifié). Suppression symétrique : B=1 suppression de la plus
grosse Tour donne RMS 0,1903, très sous le mesuré — le cap cumulatif
ne borne ni par en haut ni par en bas à l'échelle du gap.

## Le point partiel : compte exact par fenêtre (E=0)

Si le compte par fenêtre unité était exact et les porteurs non
nommés (allocation libre dans chaque fenêtre), le RMS serait épinglé
à [0,214933 ; 0,214956] : les basses fenêtres sont singleton et les
poids voisins sont proches. Mais (a) FrequencyCap donne un cap à
constantes existentielles, pas un compte exact ; (b) au raccord,
l'allocation libre donne des largeurs 0,0148 (101), 0,0141 (547),
0,0047 (1013), 0,00067 (5003), soit 36 ×, 20 ×, 20 ×, 10 × C2 —
les signes c_i(p) varient dans la fenêtre, la fréquence ne les lit
pas ; (c) le compte est aveugle au β (voir ci-dessous).

## Suppression / doublement / sélection aléatoire

RMS : baseline 0,2149 ; supprimer 1ʳᵉ 0,1903, la doubler 0,2371 ;
supprimer 5 premières 0,1565, les doubler 0,2606 ; supprimer 50
premières 0,0955 ; supprimer la queue >200 : 0,2051, la doubler :
0,2243 (déjà > C1 : la seule sélection de queue casse le plafond).
Bernoulli garder 90 % : 0,2047 ± 0,0092 ; garder 50 % :
0,1572 ± 0,0196 ; Poisson multiplicité moyenne 1 : 0,2133 ± 0,0274,
39,7 % des tirages au-dessus de C1. La sélection des premières
Tours domine tout ; aucun modèle de sélection libre ne reste dans
le gap.

## Précision requise : ce qu'il faudrait prouver

- δm commun maximal pour rester ≤ identifié + gap : première Tour
  **0,180** copie ; 5 premières 0,083 ; 10 premières 0,066 ;
  50 premières 0,049 ; 200 premières 0,043. En multiplicité entière :
  il faut prouver m₁=1 exactement, et de même l'essentiel des
  premières Tours. Un cap « m_i ≤ 2 » ou « m_i ≤ A0 log » est
  structurellement trop grossier, pas seulement mal calibré.
- Au raccord : (M−1) maximal pour largeur ≤ C2 : 0,0023 (101),
  0,0028 (547), 0,0028 (1013), 0,0076 (5003). Copies extra dans la
  seule première fenêtre tolérées : 0,078 (101) à 1,87 (5003).
- Invariance β : à hauteur fixée, le poids de paire OFF/ON vaut
  0,9999995 (β=0,49), 0,99995 (β=0,4), 0,99980 (β=0,3) à γ₁, et le
  comptage FrequencyCap compte la paire OFF deux fois comme une
  paire ON : le cap est invariant sous déplacement radial. Même un
  cap parfait de fréquence ne sépare pas ON de OFF.

## Falsifications précises

1. **FrequencyCap tel quel → borne numérique** : falsifié par
   construction, constantes existentielles non explicites (audits
   wrap/caps). Aucun RMS max numérique n'en sort sans extraction de
   constantes, et les scénarios optimistes échouent quand même.
2. **Cap par zéro M≤2 (optimiste) → C1** : falsifié, RMS max 0,3040.
3. **Budget fenêtre E=1 → C1** : falsifié, RMS max 0,2964.
4. **Budget cumulatif B=1 (forme la plus forte) → C1 et C2** :
   falsifié, RMS 0,2371, raccord 101 à 33 × C2.
5. **Queue négligeable / sélection de queue libre → C3** : falsifié,
   queue RMS 0,0643 = 15,5 × gap ; doubler la queue seule donne
   0,2243 > C1.
6. **Compte exact par fenêtre → raccord** : falsifié pour C2
   (10–36 ×), **confirmé partiellement pour le RMS seul**
   ([0,214933 ; 0,214956]) — mais ce compte exact n'est pas ce que
   FrequencyCap prouve.
7. **Fréquence → séparation ON/OFF** : falsifié, invariance β du
   comptage et du poids à 5×10⁻⁵ près à γ₁ pour β=0,4.

## Manquant précis (inchangé, resserré)

Il faut une borne de sélection signée au même raccord :
|Σ (m_i−1) c_i(p)| à l'échelle de l'excès OFF (≈2×10⁻⁴ à 101),
ou m_i=1 prouvé pour les premières Tours avec queue bornée des deux
côtés. FrequencyCap borne combien de porteurs peuvent exister par
hauteur ; il ne lit ni leur multiplicité exacte à la copie près
(δm₁<0,18 requis), ni les signes au raccord, ni le β. Les contacts
donnent le mot, l'inversion et la paire ; zeroMult reste l'arête
manquante, et le cap de fréquence ne la remplace pas.

## Livrables

- `frequencycap_zeromult.py` : calcul complet, graine 20261216,
  200 hauteurs exactes (`gammas_200.json`, reprises du cache attaque
  5 ; régénérables par mpmath zetazero), queue synthétique étiquetée
  modèle.
- `results.json` : tous les chiffres ci-dessus.
- `lean/FrequencyCapZeroMultBookkeeping.lean` : bookkeeping entier
  (copie extra contre budget, précision δm, budget cumulé, largeur
  raccord, invariance β, fenêtre sans cumul, queue), compilé sans
  sorry avec `~/.elan/bin/lean`. Bookkeeping seulement, aucun
  théorème sur zeta.
