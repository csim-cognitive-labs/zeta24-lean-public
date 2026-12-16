# Attaque 3/6 — TowerRoom, double obstruction, contre-modèle paire OFF

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée, pas de
route spectrale. Source lue : `~/workspace/zeta24-tower-wrap-caps/`
(audit enroulement/caps). Le fichier privé `TowerTwoSidedRoom.lean` n'est
pas dans ce dossier : seuls les noms et énoncés résumés par l'audit sont
disponibles ici (`TowerRoom`, `towerRoom_squeeze`, `mirror_takes_room_below`,
`room_parameter_model_with_mirror_pair`). Le travail ci-dessous est donc au
niveau modèle paramètres, reconstruit sur les propriétés que l'audit et le
contrôle déplacements établissent déjà. Conclusions conditionnelles à ces
propriétés, énoncées explicitement.

## Verdict

Insuffisance prouvée au niveau paramètres. Aucune condition supplémentaire
dérivable des seuls contacts/écarts — mot des écarts, place des deux côtés
(TowerRoom), encadrement par les voisines, enroulement à l'infini, cap de
fréquence — ne casse le contre-modèle paire OFF. La condition minimale qui
le casse existe et est exacte : épingler l'offset de contact à sa valeur ON
(slack zéro), ou observer le sous-écart de fusion de la paire. Mais les
deux supposent déjà connu ce qu'on veut dériver : la première équivaut à
beta = 1/2 pour cette Tour, la seconde exige l'attribution des contacts au
porteur, que le canal contacts ne lit pas (audit : poids zeroMult /
sélection des porteurs non lu). Tout slack positif s ne donne au mieux que
|beta − 1/2| ≲ s·T² : une borne sur delta, jamais la ligne.

## Modèle paramètres

En u = log x, contacts d'une Tour (beta, T), T > 0, 0 < beta < 1 :

    c_k(beta, T) = a(beta, T) + k·pi/T,   a(beta, T) = (pi/2 + atan2(T, beta))/T

Propriétés, toutes déjà dans les contrôles précédents :

- Écart c_{k+1} − c_k = pi/T, indépendant de beta. Le mot des écarts d'une
  Tour ne voit pas beta, exactement.
- a strictement décroissante en beta, a'(beta) = −1/(beta² + T²). Donc le
  déplacement OFF vaut, pour delta = |beta − 1/2| :
  delta/(T²+1) ≤ |a(beta,T) − a(1/2,T)| ≤ delta/T².
- Paire miroir (1/2−delta, 1/2+delta) même T : offsets de part et d'autre
  de l'offset ON, a(1/2+delta) < a(1/2) < a(1/2−delta). C'est la double
  obstruction : la paire prend la place des deux côtés du slot ON.
- Largeur totale du strip en offset : W(T) = a(0,T) − a(1,T) = atan(1/T)/T
  ≈ 1/T². Toute la bande 0 < beta < 1 tient dans un intervalle d'offset
  de largeur ~1/T², alors que l'écart entre contacts vaut pi/T, environ
  pi·T fois plus grand.

## Théorème d'insuffisance (paramètres)

Soit une condition C sur beta, à T fixé, qui ne dépend que de :

(i) le mot des écarts de la Tour, ou
(ii) des inégalités de place strictes contre les Tours voisines
     (encadrement TowerRoom, tout k), ou
(iii) l'ordre des contacts / l'enroulement, y compris à l'infini.

Si C tient pour beta = 1/2, alors il existe delta > 0 tel que la paire
miroir (1/2−delta, 1/2+delta) satisfait C des deux côtés.

Preuve. (i) Les écarts valent pi/T pour tout beta : C ne distingue rien.
(ii) Le déplacement d'offset est uniforme en k et ≤ delta/T². Les marges
contre une voisine plus basse (T− < T) et plus haute (T+ > T) sont affines
en k de pentes pi(1/T− − 1/T) > 0 et pi(1/T − 1/T+) > 0 : elles croissent,
leur minimum est au premier k. Place stricte tout k donne donc une marge
uniforme s > 0. Choisir delta < min(1/4, s·T²) : chaque membre de la paire
reste dans la place, tout k, tout en encadrant le slot ON. (iii) Même
argument : l'enroulement à l'infini ne dépend que des pentes pi/T, pas de
beta ; tout ordre strict à marge positive survit à delta assez petit. ∎

Cas limite, le seul qui échappe : une marge exactement nulle, c'est-à-dire
un contact voisin exactement confondu avec le contact ON. Ce n'est plus de
la place, c'est un épinglage exact déguisé (voir ci-dessous), de mesure
nulle et non dérivable des écarts.

## Condition minimale qui casse, et pourquoi elle n'est pas dérivable

Deux formes équivalentes en force :

1. **Pin exact** : a(beta, T) = a(1/2, T). Par stricte monotonie de a en
   beta, ceci équivaut à beta = 1/2. L'affirmer, c'est supposer la ligne
   pour cette Tour. Forme quantitative : un slack s > 0 autour du slot ON
   admet tout delta ≲ s·(T² + 1/4) ; le paramètre seuil normalisé est
   c = s·T², et exclure tout delta > 0 exige c = 0. Aucune précision
   finie, même en 1/T², ne donne la ligne : elle borne delta.
2. **Sous-écart de fusion** : les contacts fusionnés de la paire forment
   des sous-écarts alternés d et pi/T − d, avec d = a(1/2−delta) −
   a(1/2+delta) ≈ 2·delta/T² > 0. Observer d > 0, ou exiger des contacts
   en progression arithmétique unique, casse le contre-modèle. Mais les
   contacts d'une Tour individuelle ne sont pas des événements dans les
   écarts des premiers : les raccords sont des premiers, la décomposition
   en Tours est l'inconnue, et l'audit établit que le canal contacts ne
   lit ni zeroMult ni la sélection des porteurs. Exiger le sous-écart,
   c'est exiger l'attribution au porteur, absente des données contacts/
   écarts. Les Tours voisines entrelacent en outre leurs contacts dans
   tout mot fusionné global : le sous-écart n'y est pas attribuable.

Le seul briseur connu hors contacts/écarts reste l'amplitude de paire en
somme de Tours sous plafond du reste ; le plafond indépendant est
l'entrée manquante déjà identifiée, de force RH dans cette observable.
Hors périmètre ici.

## Contrôle d'hypothèses, falsifications

| Hypothèse ajoutée | Verdict |
|---|---|
| Écarts exactement pi/T, mot régulier | Falsifiée : indépendant de beta |
| TowerRoom tout k, place des deux côtés | Falsifiée : marge uniforme s > 0, delta < s·T² survit |
| Interdire l'encadrement du slot ON | Circulaire : interdire la paire elle-même |
| Enroulement / nesting à l'infini | Falsifiée : pentes seules, beta invisible |
| Cap fréquence / multiplicité locale | Falsifiée : compte ON+OFF, paire compte deux fois (audit FrequencyCap) |
| Avance stricte de hauteur entre Tours consécutives | Non dérivable : exclut aussi zéro ON multiple ; même hauteur déjà hors captivité (audit `sameHeight_breaks_hierarchy`) |
| Contacts fusionnés en progression unique | Casse, mais non dérivable : attribution porteur requise |
| Offset épinglé à la valeur ON | Casse, mais équivaut à beta = 1/2 |

## Numérique (`towerroom_countermodel.py`, `results.json`)

| T | écart pi/T | W(T) strip entier | déplacement delta=0,1 | split/gap delta=0,1 |
|---:|---:|---:|---:|---:|
| 14,135 | 0,222261 | 0,004997 | 0,000500 | 0,45 % |
| 21,022 | 0,149443 | 0,002261 | 0,000226 | 0,30 % |
| 25,011 | 0,125609 | 0,001598 | 0,000160 | 0,25 % |
| 50 | 0,062832 | 0,000400 | 0,000040 | 0,13 % |
| 100 | 0,031416 | 0,000100 | 0,000010 | 0,06 % |

Slack contre delta maximal admis : à T = 14,135, s = 0,01 ≥ W admet tout
le strip ; s = 0,001 admet delta jusqu'à 0,200 ; s = 0,0001 admet delta
jusqu'à 0,020. À T = 50, s = 0,0001 admet encore delta jusqu'à 0,250.
La place géométrique ordinaire est des ordres de grandeur au-dessus du
déplacement OFF : c'est pour cela que le contre-modèle de l'audit tient.

## Lean (`lean/TowerRoomCountermodel.lean`, compilé 4.15.0, aucun sorry)

Bookkeeping entier mis à l'échelle, dans le style des attaques précédentes :
écart indépendant de l'offset, encadrement double obstruction tenant dans
la place sous slack, tout slack ≥ 2 unités admet une paire déplacée,
marge minimale au premier k, pin exact + injectivité ⇒ beta ON,
sous-écarts de fusion d et g−d. L'analyse continue (borne delta/T²,
marges affines) est dans la preuve ci-dessus, pas formalisée.

## Conclusion

La place double obstruction est compatible avec la paire OFF pour une
raison quantitative simple : beta ne déplace les contacts que de
delta/T², la place disponible est d'ordre écart pi/T ou marge voisine,
et le mot des écarts ne contient pas beta du tout. La condition minimale
qui casse est de slack exactement zéro, équivalente à la ligne pour la
Tour, ou l'observation du sous-écart attribué au porteur, absente du
canal contacts. Manquant inchangé : sélection des porteurs / zeroMult,
ou plafond somme indépendant. TowerRoom tout k, même acquis, ne fermerait
pas la paire OFF.
