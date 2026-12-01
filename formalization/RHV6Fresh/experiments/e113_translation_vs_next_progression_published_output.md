# E113 — translation miroir δ_β contre progression continue du PROCHAIN événement premier ΔΘ_{n+1} = T·log(p_{n+2}/p_{n+1}) (Odlyzko zeros1, 300 hauteurs publiées ; β synthétique 0,4/0,6/0,8 étiqueté)

Objet : R_n(β,T) = δ_β(T) / ΔΘ_{n+1}(T), avec δ_β = φ(β,T)−φ(1−β,T) (`mirror_translation_lt`) et ΔΘ_{n+1} = T·log(p_{n+2}/p_{n+1}) (`phase_increment_eq_pi_span`). Borne compilable, composition triviale : R_n < (1−2β)/(T²·log(p_{n+2}/p_{n+1})). Question : R_n reste-t-il < 1 (translation toujours dominée par la progression suivante) ? Comportement particulier sur les arêtes jumelles (g_{n+1}=2) ?

## A. R_n pour les trois paires β synthétiques, sur les 299 arêtes suivantes disponibles

| β (paire) | max R_n | min R_n | R_n ≥ 1 (translation ≥ progression suivante) | R_n < borne compilée (contrôle) |
|---|---|---|---|---|
| 0.4 ↔ 0.6 | 1.957187e-03 | 4.467839e-05 | 0/299 | 299/299 |
| 0.2 ↔ 0.8 | 5.870782e-03 | 1.340352e-04 | 0/299 | 299/299 |

Lecture : la borne compilée (colonne 4) tient partout par construction (composition d'inégalités déjà prouvées) — ceci est un simple contrôle de cohérence, pas un résultat. La colonne intéressante est « R_n ≥ 1 » : si toujours 0, la translation miroir reste, sur ces 299 arêtes réelles, structurellement dominée par la progression suivante — β ne peut jamais rattraper l'écart imposé par l'événement premier.

## B. Focus sur les arêtes jumelles suivantes (g_{n+1} = 2), là où E112 place les minima de ΔΘ

- arêtes suivantes jumelles (g_{n+1}=2) : 60/299
- β=0.4 : R_n moyen sur jumelles = 9.684139e-04 ; R_n moyen ailleurs = 2.924166e-04 ; ratio (jumelles/ailleurs) = 3.3118 ; max R_n sur jumelles = 1.957187e-03 (à comparer au max global 1.957187e-03)
- β=0.2 : R_n moyen sur jumelles = 2.905218e-03 ; R_n moyen ailleurs = 8.772482e-04 ; ratio (jumelles/ailleurs) = 3.3117 ; max R_n sur jumelles = 5.870782e-03 (à comparer au max global 5.870782e-03)

Lecture : si le ratio ci-dessus croît avec le rang (voir §C), les jumelles concentrent le rapprochement entre translation et progression, sans jamais l'atteindre sur ces données.

## C. Tendance en rang : R_n croît-il vers 1 (rapprochement) ou décroît-il ?

| bloc | β=0,4 : max R_n | β=0,4 : moyenne R_n | β=0,2 (0,8 côté haut) : max R_n |
|---|---|---|---|
| j=1..50 | 1.9572e-03 | 7.4247e-04 | 5.8708e-03 |
| j=51..100 | 1.1259e-03 | 4.7008e-04 | 3.3776e-03 |
| j=101..150 | 9.8098e-04 | 4.0150e-04 | 2.9429e-03 |
| j=151..200 | 8.5511e-04 | 3.4117e-04 | 2.5653e-03 |
| j=201..250 | 7.8209e-04 | 3.1738e-04 | 2.3463e-03 |
| j=251..299 | 7.1619e-04 | 2.9312e-04 | 2.1486e-03 |

## D. Verdict

NON RÉFUTÉ (indicatif) : sur ces 299 arêtes réelles et les trois paires β testées, R_n < 1 partout (0/598 violations) — la translation miroir ne rattrape jamais, en amplitude, la progression continue de l'événement premier suivant, à ces hauteurs. Ceci n'est PAS une asymptotique (aucune extrapolation au-delà des données) et ne distingue rien : R_n décroît avec T à g_{n+1} fixé (dénominateur `(1−2β)/T` décroît en 1/T, tandis que ΔΘ_{n+1} croît avec T pour g_{n+1} fixé) — c'est la MÊME raison structurelle que la borne `mirror_translation_lt` (translation en O(1/T)) déjà compilée, pas un fait nouveau sur les premiers.
BORNÉ : R_n < (1−2β)/(T²·log(p_{n+2}/p_{n+1})) partout (composition triviale des deux théorèmes déjà compilés, vérifiée colonne 4 §A) ; aucune borne inférieure positive sur R_n n'est établie ni recherchée ici.
NON DÉMONTRÉ : que ce rapport ait un lien avec une contradiction OFF/ON ; R_n est, comme ΔΘ_n (E112) et δ_β (E111), une fonction de (β,T,n) évaluée sur une formule, jamais sur un zéro OFF réel.
SÉLECTIONS : Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), Terminal/TranslationVsProgression.lean (`mirror_translation_lt`), E111/E112 (cités, non rejoués). RH_FOUND=FALSE.
