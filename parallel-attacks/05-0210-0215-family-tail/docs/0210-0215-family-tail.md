# Attaque 5/6 Tours — relation 0,210799 / 0,214944, famille, queue, fenêtre

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée, pas de
route spectrale : lecture Tours axe réel (famille, porteurs, raccords),
audits relus : `zeta24-towers-real-axis-attack`, `zeta24-carrier-selection`,
`zeta24-tower-wrap-caps`, plus plafond identifié `zeta24-online-ceiling`
et mesure premiers seuls `zeta24-primes-alone-ceiling`.

## Verdict

L'écart 0,004145 à X=10^7 n'est ni une marge de sécurité, ni un cap, ni
une queue manquante démontrée : c'est une fluctuation de fenêtre finie,
petite devant l'échelle de fluctuation de cette fenêtre. Écart =
0,22 σ du contrôle phases brouillées (famille complète + pseudo-queue,
σ_RMS = 0,0188 à L=ln 2) et 0,27 σ des fenêtres premiers seuls glissantes
(σ_RMS = 0,0155, X de 10^4 à 10^7). En fenêtre longue, l'écart s'effondre :
RMS premiers seuls sur u ∈ [log 10^4, log 2·10^7] (L = 7,6) = 0,214820,
à 0,000124 de l'identifié 0,214944. La relation 0,210/0,215 est un
détecteur calibré en moyenne longue, pas un plafond lu sur une fenêtre
courte unique.

Déficit de variance : 0,046201 − 0,210799² = 0,001765, soit 3,82 % du
budget total identifié (conditionnel : zéros en ligne).

## 1. Famille N et queue (budget, phases moyennées)

Poids Tour w_i = 2/(1/4+γ_i²), 200 premières exactes, queue par modèle
densité : queue_var(T) = (log(T/2π)+1)/(πT), qui redonne la queue au-delà
de γ_200 = 396,38 à 1,1·10^-5 près en relatif (0,00413123 contre
0,00413128). Queue au-delà de 200 Tours : variance 0,004131 (8,94 %),
RMS queue seule 0,0643 — pas négligeable, conforme audit porteurs.

| N Tours | RMS famille | écart à 0,214944 | part variance |
|---:|---:|---:|---:|
| 1 | 0,099990 | 0,114954 | 21,6 % |
| 5 | 0,147378 | 0,067566 | 47,0 % |
| 10 | 0,164531 | 0,050413 | 58,6 % |
| 50 | 0,192572 | 0,022372 | 80,3 % |
| 100 | 0,199924 | 0,015020 | 86,5 % |
| 200 | 0,205109 | 0,009835 | 91,1 % |
| 500 | 0,209538 | 0,005406 | 95,0 % |
| 1000 | 0,211572 | 0,003372 | 96,9 % |
| 2000 | 0,212877 | 0,002067 | 98,1 % |
| 10000 | 0,214317 | 0,000628 | 99,4 % |
| 100000 | 0,214842 | 0,000103 | 99,9 % |

N ≥ 300 : modèle queue. Décroissance lente : écart famille ∝ N^-0,70
entre 200 et 10000. Le mesuré 0,210799 égale le budget d'une famille
effective N_eff ≈ 741 Tours (hauteur effective ≈ 1114) : lecture
« queue au-delà de ~741 Tours absente » arithmétiquement exacte, mais
voir falsification ci-dessous — elle prédit un mesuré toujours sous
l'identifié, ce que les données contredisent.

## 2. Fenêtre finie : le mécanisme qui bouge des deux côtés

Fenêtre log L = ln 2 ([X, 2X]). Les termes croisés entre Tours voisines
ne sont pas supprimés : facteur sinc((γ_i−γ_j)L/2) proche de 1 pour les
écarts voisins usuels, et la première Tour (période 2π/γ_1 = 0,444 en
u = log y) ne fait que ~1,6 période dans la fenêtre. Le RMS de fenêtre
fluctue donc autour du budget, des deux côtés.

Famille 200 déterministe (phases réelles des raccords), RMS fenêtre :
0,188386 à 10^5, 0,203481 à 10^6, 0,201746 à 10^7 — sous son budget
0,205109 aux trois, par les croisés internes. Ajout du budget queue
(croisés queue-famille ignorés) : 0,199049 / 0,213392 / 0,211737 contre
mesuré premiers seuls 0,199398 / 0,215273 / 0,210799. Reste à porter par
les croisés queue-famille : −0,00035 / −0,00188 / +0,00094 en RMS, ordre
attendu, signe variable.

Contrôles de fluctuation, même fenêtre L = ln 2 :

| contrôle | moyenne RMS | σ_RMS | σ_variance |
|---|---:|---:|---:|
| phases brouillées, famille + pseudo-queue, X=10^7 | 0,213778 | 0,018795 | 0,007947 |
| premiers seuls, 61 fenêtres glissantes 10^4–10^7 | 0,214780 | 0,015451 | 0,006633 |

Premiers seuls : min 0,170312, max 0,249001, 45,9 % des fenêtres
au-dessus de l'identifié ; variance moyenne 0,046369 contre budget
0,046201 (+0,36 %). Fenêtres chevauchantes, corrélation lag 1 = 0,76,
lag 4 ≈ 0 : σ lu comme échelle, pas comme erreur d'échantillon
indépendant.

Échelle en longueur de fenêtre (contrôle brouillé, X=10^6) :
σ_RMS = 0,0308 (L=0,35), 0,0196 (L=ln 2), 0,00826 (L=1,5),
0,00392 (L=3) — soit σ_RMS ≈ 0,012/L. Prédiction testée côté premiers :
fenêtre longue L=7,6 donne 0,214820, écart 0,000124, cohérent avec
σ ≈ 0,0016 à cette longueur et incompatible avec un déficit fixe de
0,004145.

## 3. Première vs autres : dégénérescence complète du déficit

Première Tour : variance 0,009998 (21,6 %), RMS 0,099990. Autres :
variance 0,036203, RMS 0,190271, soit 1,903 fois la première (audit
enroulement : cap individuel oui, cap somme non). Mesuré 0,210799 entre
autres seules et total. Le même déficit de variance 0,001765 s'explique
indifféremment par, au choix :

- queue au-delà de N_eff ≈ 741 Tours absente ;
- première Tour amputée de 17,65 % de sa variance (amplitude × 0,907) ;
- autres Tours amputées de 4,87 % de leur variance (amplitude × 0,975) ;
- toutes les Tours en amplitude × 0,9807 (−1,93 %) ;
- fluctuation de fenêtre de −0,22 σ, sans rien amputer.

Sensibilités : dRMS/dlog amplitude = 0,0465 (première) contre 0,1684
(autres). Aucune attribution ne suit du seul nombre 0,210799 ; seuls les
contrôles en X et en L départagent (section 5). Porteurs effectifs
≈ 11,9 (audit sélection) : concentration réelle, queue lente réelle,
les deux à la fois.

## 4. Sensibilité OFF : signe opposé, masquage large en fenêtre courte

Convention audits : paire miroir β+iT / 1−β−iT remplaçant la paire en
ligne, δ = β−1/2, fenêtre [10^7, 2·10^7]. Un OFF pousse le RMS vers le
haut, l'écart mesuré est vers le bas : pas d'excès à expliquer, mais une
capacité de masquage = déficit + fluctuation. Excès de variance :

| T | β=0,51 | β=0,53 | β=0,55 | β=0,60 |
|---:|---:|---:|---:|---:|
| 14,13 | 0,000547 (0,31× déficit) | 0,005288 (3,0×) | 0,016902 (9,6×) | 0,124803 |
| 50 | 0,000044 | 0,000423 | 0,001353 (0,77×) | 0,009991 |
| 100 | 0,000011 | 0,000106 | 0,000338 | 0,002498 (1,42×) |
| 500 | ~0 | 0,000004 | 0,000014 | 0,000100 |

δ minimal non masquable dans une fenêtre courte unique à 10^7
(excès > déficit + 2σ_variance brouillé = 0,017658) : δ > 0,051 à
T=14,13 ; 0,116 à T=50 ; 0,157 à T=100 ; 0,255 à T=500 ; 0,339 à
T=2000. Une fenêtre courte seule ne voit presque rien en OFF — même
conclusion que l'absorption au raccord des audits, ici chiffrée en
fenêtre. Le levier est la longueur L (σ ∝ 1/L) et la croissance en X :
pente prédite dV/dlog X = 2δ × terme croissant, ex. 0,00020 par log X
pour β=0,55/T=50, 0,00050 pour β=0,60/T=100. Pente mesurée premiers
seuls sur fenêtres glissantes : −0,00029 par log X (fenêtres corrélées,
ordre de grandeur seulement) — aucun signal de croissance, signe
opposé. Variante quadruplet OFF complet : terme croissant doublé,
δ_min plus petit ; convention paire miroir gardée pour rester aligné
audits.

## 5. Hypothèses, contrôles, falsifications

| hypothèse | prédiction | contrôle | verdict |
|---|---|---|---|
| H1 troncature famille N_eff≈741 | mesuré toujours < identifié, écart ~fixe en X | 45,9 % fenêtres > identifié ; 0,215273 à 10^6 | réfutée comme explication unique |
| H2 fluctuation fenêtre finie | signe variable, σ_RMS≈0,012/L, moyenne = budget | σ premiers 0,0155 vs brouillé 0,0188 ; var. moyenne +0,36 % ; L=7,6 écart 0,000124 | compatible, suffit à expliquer l'écart |
| H3 déficit sélection/amplitude fixe (−1,93 % uniforme) | écart même signe, même taille, toutes fenêtres et longueurs | signe change ; fenêtre longue écart ÷ 33 | réfutée comme explication unique |
| H4 OFF masqué par déficit+fenêtre | excès croissant en X, pente > 0 | pente mesurée −0,00029 ; δ_min table §4 | non vu ; borné seulement au niveau δ_min fenêtre courte |
| H5 cap exact 0,210 entre Tours | égalité géométrique première/suivantes | audit enroulement : autres/première RMS 1,903, aucune égalité | réfutée (audit wrap) |

Ce qui falsifierait H2 : fenêtre longue (L ≥ 7) restant ≥ 0,004 sous
l'identifié quand X grandit, σ ne décroissant pas en 1/L, ou moyenne de
variance sur fenêtres disjointes s'écartant du budget de plus que
~0,012/L/√n_fenêtres. Ce qui rouvrirait H4 : pente de variance positive
stable sur fenêtres disjointes, au niveau 2δ × excès.

## Limites

Identifié 0,214944 conditionnel (zéros en ligne) ; pseudo-queue du
contrôle brouillé (400 hauteurs tirées densité queue, poids total exact) ;
phases brouillées ≠ phases réelles, mais échelle confirmée côté premiers
seuls et famille déterministe ; fenêtres glissantes corrélées ; mesure
premiers seuls limitée à 2·10^7 par le crible. Manquant inchangé des
audits : borne indépendante sélection porteurs / somme des autres Tours
au même raccord, sans supposer la ligne. Ici on a seulement établi que
l'écart 0,004145 ne porte, à lui seul, aucune information de ce type :
il est environ 4 fois plus petit que le bruit de sa propre fenêtre.

## Fichiers

- `family_tail.py` + `results.json` (+ `zeros200.json`, cache hauteurs)
- `lean/FamilyTailBookkeeping.lean` — compilé Lean 4.15.0, sans sorry :
  décomposition déficit, attribution non unique, troncature jamais
  au-dessus, masquage/visibilité OFF, mesuré entre autres et total.
