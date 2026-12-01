# E353 — Conservation exacte des transitions et obstacle des poids

Date : 2026-10-22. Statut : identité démontrée / contre-exemple abstrait / obligation ouverte.

## Identité universelle (aucune hypothèse sur les premiers)

Pour une suite finie d'états binaires s_0,...,s_m, noter N_{a→b} le nombre de passages s_i=a, s_{i+1}=b.
Poser X_i = 1 si s_i=5, 0 si s_i=1. Alors
1_{1→5}(i)-1_{5→1}(i)=X_{i+1}-X_i.
En sommant :
N_{1→5}-N_{5→1}=X_m-X_0 ∈ {-1,0,1}.

Cette identité explique le déséquilibre 1489 contre 1490 d'E352 : l'écart d'une unité n'est pas une loi empirique de stabilité, mais un télescopage tautologique. Elle vaut sur toute fenêtre et sur toute suite artificielle d'états.

## Contre-exemple au passage « transitions équilibrées ⇒ masse pondérée stable »

Considérer les états alternés 1,5,1,5,...,1 (2k transitions). Chaque bloc de deux transitions comporte exactement une transition dans chaque sens. Affecter au passage 1→5 un poids 2j et au passage 5→1 un poids j pour la j-ième paire (j=1,...,k). Le déséquilibre signé pondéré après k blocs vaut Σ_{j=1}^k j = k(k+1)/2, bien que chaque bloc et la suite entière satisfassent la conservation non pondérée.

C'est un contre-exemple **à l'inférence logique depuis les seules règles d'états**. Ce n'est pas un contre-exemple arithmétique construit à partir de véritables nombres premiers : les poids choisis sont artificiels. Une propriété supplémentaire spécifique aux premiers reste donc possible, mais doit être démontrée.

## Défaut méthodologique E352

Le script e352_window_grammar_stability.py n'examine que les 5000 premiers écarts (préfixes emboîtés de 256 à 5000), avec huit permutations par taille. Il ne mesure ni changement de régime après 5000, ni répétabilité à d'autres rangs, ni stabilité inter-fenêtres, ni seuil de rupture statistiquement certifié. La différence de pic spectral (5.66 vs 3.49) est descriptive.

## Hypothèse indépendante à tester (non démontrée)

Pour chaque fenêtre [a,b), décomposer exactement la masse arithmétique en contributions par types de transition et en correction de bord. Chercher un potentiel explicite F et un résidu signé e_i tels que
w_i = F(s_{i+1})-F(s_i)+e_i
avec w_i la contribution *réelle* au reste arithmétique, non un poids inventé.

Alors Σ_{i=a}^{b-1} w_i = F(s_b)-F(s_a)+Σ e_i.
La partie télescopique est bornée si F est borné, mais **aucune borne sur Σe_i n'en résulte**. Prouver une majoration uniforme sur les sommes de e_i est l'obligation indépendante, et non la simple identité.

## Programme E354

1. Reproduire E352 sur des segments disjoints à plusieurs rangs premiers et des fenêtres de 512, 1024, 2048, 4096, 5000, 8192, 16384 écarts.
2. Mesurer la variation des pics et leur position en fréquence; comparer 1000 permutations, des permutations par blocs et des témoins qui préservent les corrélations courtes.
3. Mesurer séparément le déséquilibre non pondéré (identité ci-dessus) et les déséquilibres pondérés par les véritables écarts, log p et Λ.
4. Calculer le résidu exact, la contribution des puissances de premiers et les corrections de bord; ne pas confondre le nombre d'écarts avec l'abscisse arithmétique N.
5. Formaliser dans Lean le télescopage binaire et la décomposition pondérée; tester un modèle artificiel satisfaisant toutes les règles locales mais violant le contrôle pondéré.
6. Tester des bornes nouvelles sur les sommes des e_i, puis vérifier explicitement si elles sont équivalentes à RH ou seulement locales.
7. Ne pas déclarer de contradiction RH sans borne globale démontrée sur le reste lissé et sans build terminal sans sorryAx.

## Verdict

La conservation non pondérée est une identité exacte. Elle ne fournit pas la borne N^(3/2) manquante dans TDD_ArithmeticRefinement.lean. Le véritable candidat est une contrainte de compensation **pondérée et uniforme** portant sur la masse première authentique.
