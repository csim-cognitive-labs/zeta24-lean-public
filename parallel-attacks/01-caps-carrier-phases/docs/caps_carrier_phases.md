# Attaque 1/6 — Caps individuels + sélection porteurs + phases/signes des contacts

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Route : Tours = contacts/écarts sur l'axe algébrique/réel, pas spectrale.
Audits relus : `zeta24-towers-real-axis-attack/`, `zeta24-carrier-selection/`,
`zeta24-tower-wrap-caps/`. Manquant visé : borner la somme des autres Tours
au même raccord, sans supposer la ligne.

## Verdict d'abord

Non au même raccord, en pire cas. Caps individuels + sélection bornée +
signes des contacts ne resserrent pas la borne : la sélection corrélée au
signe atteint exactement l'extrémité de l'intervalle déjà connu
[somme des contacts négatifs, somme des contacts positifs], en respectant
chaque cap et `m_i ∈ {0,1}`. Les phases donnent une annulation typique
forte (facteur ~11 entre typique et pire cas), mais typique exige une
indépendance sélection/phase qu'on n'a pas. Le seul mécanisme où les
phases aident vraiment est multi-raccords — même sélection globale
contrainte à d'autres raccords — et il faut alors ~50–80 raccords
auxiliaires exacts pour resserrer, tolérance quasi nulle, ce que la queue
>200 Tours interdit en l'état (résidu/RMS jusqu'à 1,15). Contrôle mélangé :
même comportement, donc effet générique de dimension, pas structure
propre des contacts.

## Le contact, lu sur l'axe réel

Au raccord `(a,p,b)`, contact d'une Tour de hauteur `γ` :
`c(γ) = 2 Re J(1/2+iγ)`, `J(ρ) = corde(x^ρ)/(ρ(ρ−1))`. Identité exacte
(vérifiée numériquement à 1e-15 sur 3 Tours) :

`c(γ) = 2 Re ∫_a^b tent(t) · t^(−3/2) · e^(iγ log t) dt`

où `tent` est le chapeau triangulaire nul en `a,b`, maximal en `p`.
Conséquences directes :

- Cap individuel **uniforme en γ** : `|c(γ)| ≤ 2∫ tent(t)t^(−3/2)dt`.
  Pas de décroissance en hauteur au départ ; décroissance seulement quand
  la phase tourne dans la fenêtre, `γ·log(b/a) ≳ 1`.
- Le signe est la phase `γ log p` lue à travers la fenêtre : environ
  moitié de contacts positifs (médiane 49 % sur 1 214 raccords premiers
  50–10 000), somme positive ≈ 48,9 % de la somme des valeurs absolues.
- Annulation baseline forte : `|somme|/somme|c|` médiane 0,059 sur le
  scan ; `somme|c|/RMS` médiane 12,7 ; `somme positive/RMS` médiane 6,13.

## Hypothèses, contrôles, falsifications

### H1 — Caps + sélection bornée + signes resserrent la borne au même raccord
**Réfutée, exactement.** `m_i = 1` si `c_i > 0`, `0` sinon : respecte
`m_i ∈ {0,1}` et chaque cap, somme = somme positive. Idem côté négatif.
Les signes ne protègent que contre une sélection qui les ignore.

| raccord | somme baseline | intervalle pire cas m∈[0,1] | RMS autres | positif/RMS |
|---:|---:|---:|---:|---:|
| 101 | −0,021089 | [−0,097882 ; 0,076793] | 0,023747 | 3,2 |
| 547 | +0,011764 | [−0,116974 ; 0,128737] | 0,023792 | 5,4 |
| 1013 | −0,009800 | [−0,046710 ; 0,036909] | 0,006595 | 5,6 |
| 5003 | −0,000908 | [−0,004808 ; 0,003900] | 0,000681 | 5,7 |

Renforts testés par LP (200 Tours), toujours insuffisants :
- Budget porteur exactement préservé `Σ m_i w_i = Σ w_i`, `m_i ∈ [0,1,1]`
  (10 % de slack multiplicité, financé en supprimant d'autres Tours) :
  somme encore jusqu'à 0,0299 / 0,1113 / 0,0321 / 0,00317 aux quatre
  raccords, soit déviation 2,1 à 6,4 fois le RMS des autres.
- Copie supplémentaire `e_i ∈ [0,1]` avec budget queue
  `Σ e_i w_i ≤ 0,004131` (variance au-delà de 200) : déviation jusqu'à
  0,0476 / 0,0908 / 0,0328 / 0,00363. Raison : mismatch des métriques —
  le poids porteur `w_i = 2/(1/4+γ²)` décroît en `γ^(−2)`, le contact non.
  `max|c_i|/w_i` = 17,7 / 42,9 / 38,9 / 4,8 : une Tour haute coûte presque
  rien en budget et plein tarif en contact.
- `m_i ∈ [0,9 ; 1,1]` pour toutes : déviation encore ~0,017 / 0,025 /
  0,0084 / 0,00087, au-dessus des excès OFF β=0,4 des audits
  (0,9 % à 4,9 % du RMS). Absorption locale intacte.

### H2 — Annulation typique si sélection indépendante de la phase
**Vraie, mais conditionnelle.** Sélection Bernoulli garder 50 % :
écart-type de la somme ≈ 0,49–0,51 × RMS des autres aux quatre raccords ;
somme positive = 6,5 à 11,5 écarts-types. C'est le facteur ~11
typique/pire cas. Mais rien, dans caps+sélection+signes, n'impose
l'indépendance : la sélection réelle est déterministe et inconnue
(zeroMult non lu par le canal contacts, audit carrier-selection).
Utilisable en heuristique, pas en borne.

### H3 — Diversité de phases multi-raccords épingle la sélection globale
**Partiellement, à prix irréaliste.** LP : `m ∈ [0,1]^200`, sommes à K
raccords auxiliaires log-espacés contraintes à la baseline, maximiser/
minimiser la somme cible. Largeur d'intervalle, cible 547
(largeur K=0 : 0,2457) : K=5 → 0,2290 ; K=20 → 0,1952 ; K=50 → 0,1289 ;
K=80 → 0,0234 ; K=100 → 0 (effondrement). Même profil aux cibles
101/1013/5003 (K=80 : 19–23 % de la largeur initiale).
Contrôles qui dégonflent :
- **Shuffle** (phases auxiliaires permutées entre Tours, marginales
  conservées) : largeurs quasi identiques, effondrement aussi à K=100.
  C'est un seuil générique de dimension (`m=1` est un coin du cube,
  ~N/2 contraintes exactes épinglent), pas une propriété des contacts.
- **Tolérance** : exiger les sommes auxiliaires à ±0,1 RMS seulement
  laisse à K=100 une largeur de 31–33 % de l'initiale ; à ±0,5 RMS,
  75–87 %. Or la tolérance réelle doit couvrir queue >200 + éventuel OFF
  aux raccords auxiliaires : résidu famille-200/RMS = 0,002 / 0,011 /
  0,795 / 1,145 aux quatre raccords. À tolérance honnête, le mécanisme
  ne resserre presque pas. Et l'utiliser suppose aux autres raccords
  exactement ce qu'on cherche au raccord cible : récursion, pas borne
  indépendante.
- Décorrélation des phases confirmée au passage : corrélation moyenne
  des vecteurs contacts ≈ 0 dès `Δlog p ≥ 0,05` (|corr| moyen 0,04),
  0,18 en valeur absolue pour `Δlog p ∈ [0,005 ; 0,02]`. La diversité
  existe ; c'est le nombre de contraintes et la tolérance qui bloquent.

### H4 — Les caps de contact décroissent avec la hauteur (enroulement)
**Réfutée au niveau contact/raccord.** Cap tent saturé :
`max|c_i|/cap` = 0,874 / 0,965 / 0,994 / 0,9999 aux quatre raccords.
`|c_i|` n'est pas monotone en i : 91 à 103 violations sur 199 pas.
Moyenne `|c|` par tranche de γ à 5003 : 4,66e-5 (γ<50), 4,92e-5
(50–100), 4,52e-5 (100–200), 4,17e-5 (200–400) — plate, parce que
`γ·log(b/a) ≤ 0,8` pour les 200 premières Tours. Décroissance visible
seulement à 101 (fenêtre log large) : 0,00460 → 0,000166. L'enroulement
des audits borne l'énergie/amplitude de chaque Tour ; au raccord, les
200 contacts sont comparables et c'est la phase qui décide du signe.
Borne `200 × cap` : 1,6 à 9,1 fois la somme `|c_i|` réelle — lâche.

## Ce qui manque, précisément

Une des trois, aucune n'est dans caps+sélection+signes :
1. **Non-corrélation sélection/signe** au raccord, ou borne L1 en
   métrique contact : `Σ |m_i − 1| · cap_i` petit. Le budget variance
   ne la donne pas (mismatch `w_i` vs contact, H1).
2. **Multi-raccords à tolérance ≪ RMS** : exige famille élargie et
   contrôle queue/OFF aux raccords auxiliaires — le même problème,
   déplacé. Chiffré ici : K≈80 exacts, ou K=100 à ±0,1 RMS pour
   seulement diviser la largeur par ~3.
3. **Structure imposant les signes** au-delà de `γ log p` (espacement
   des hauteurs, corrélation de paires…) qui interdise à la sélection
   de suivre le signe. Non testée ici, hors périmètre caps/carrier.

Nuance de portée : le contre-modèle suppression/sélection est un
contre-modèle pour la preuve depuis ces trois ingrédients, pas une
affirmation sur les zéros réels — les 200 premières Tours existent,
`m_i = 1` numériquement. Pour les Tours inconnues supplémentaires, la
question devient comptage × cap × décroissance de phase au-delà de
`γ ~ 1/log(b/a)` ; les constantes de comptage des audits sont
existentielles non explicites, et la borne absolue perd le facteur
d'annulation ~12,7 (`somme|c|/RMS` médiane).

## Fichiers

- `caps_carrier_phases.py` — script reproductible (hauteurs en cache
  `gammas200.json`, sinon mpmath), sortie `results.json`.
- `lean/CapsCarrierPhasesBookkeeping.lean` — bookkeeping compilé sans
  sorry (`~/.elan/bin/lean`, Lean 4.15.0) : contre-modèle signe-corrélé
  deux Tours, budget préservé avec multiplicité 2, cap uniforme ≠ cap
  somme en n, borne triangulaire multi-raccords, absorption.
  Bookkeeping abstrait seulement, aucune claim RH.
