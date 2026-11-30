# Besoin obligatoire de fréquences — audit causal

## La direction correcte : premiers → nécessité spectrale

La question n'est pas « pourquoi un ordre croît », mais « pourquoi le signal imposé par les premiers ne peut pas être reconstruit avec les seules fréquences déjà disponibles ». Distinguer trois exigences :

1. Des fréquences arbitrairement grandes sont nécessaires au signal complet.
2. Un passage donné exige une fréquence distincte plutôt qu'un autre membre à fréquence égale.
3. Cette nouvelle fréquence est compatible avec ON et avec une loi quantitative de succession.

La première est désormais raccordée par `TDD_ArithmeticFrequencyNecessity.lean`. Les deux suivantes restent ouvertes dans la forme recherchée.

## Cause exacte retrouvée, et non analogie

`CanonicalEnumeration.lean:51`, `explicitIndex_infinite`, procède par contradiction avec un support spectral fini. Le prolongement `finiteSpectralExtension` serait holomorphe sur le demi-plan Re z>3/2. La somme lissée de Mangoldt est exactement nulle sur ]3/2,2[, donc l'identité analytique forcerait le prolongement nul partout dans ce domaine. À 5/2, la contribution du premier 2 le rend non nul. Contradiction.

Il ne s'agit ni de comptage numérique des zéros, ni d'une fenêtre statistique : l'identité globale et le théorème d'identité rendent un événement arithmétique incompatible avec une représentation **finie**. Les constantes dans cette preuve sont des témoins exacts, pas des paramètres d'échantillonnage. Luna doit conserver ce résultat. Pour une présentation générique, elle peut ensuite établir la rupture de régularité au droit d'un premier arbitraire ; ne pas refaire la preuve globale uniquement pour changer les témoins.

La finitude analytique `nontrivialZetaZerosByHeight_finite` interdit de loger cette infinité de points dans une bande de hauteur bornée. L'unicité spectrale impose ensuite ces fréquences dans **toute représentation admissible du même reste**. Le nouveau théorème prouve : pour tout B réel, il existe T>B tel que `ArithmeticFrequency T`.

La cause arithmétique est donc la structure événementielle exacte de Mangoldt, reliée à la reconstruction globale ; la discrétion analytique empêche un support infini borné. La grammaire modulo 6 n'est pas utilisée dans cette preuve et ne doit pas s'en attribuer le résultat.

## Ce que cette preuve ne dit pas

Les modes sont simultanément présents dans la formule explicite. L'apparition d'un nouveau premier n'est pas un mécanisme temporel démontré qui « crée le prochain zéro ». Un mode peut contribuer sur tous les écarts. Une nouvelle fréquence globale nécessaire n'implique pas une fréquence strictement nouvelle à chaque rang de membre. Les multiplicités sont des poids ; l'énumération canonique compte des points.

L'infinitude ne donne pas de borne supérieure des sauts. Contre-modèle abstrait universel : pour toute suite b_n≥0, poser T_0=1 et T_(n+1)=T_n+b_n+1. La suite est strictement croissante et non bornée, avec chaque saut supérieur à b_n. Ce n'est pas un modèle des zéros authentiques, mais une réfutation exacte de l'argument « infinité donc sauts modérés ».

## Budget de cellules : déduction exacte, obligation indépendante

Avec r=log(p'/p)>0, v=π/T>0, d=j(p')−j(p), la relation r/v=d+η'−η et 0<η,η'≤1 donne :

`(d−1)v < r < (d+1)v`, donc `π(d−1)/r < T < π(d+1)/r`.

La première forme est compilée dans `cell_span_bounds`. Le transport vers de vraies cellules doit utiliser leurs définitions exactes. Ces inégalités ne sont une borne arithmétique que si d est encadré indépendamment de T et β. Calculer d depuis T puis employer la borne pour expliquer T serait circulaire.

La « place » n'est pas une quantité consommée par les modes : ils se superposent. Toute exclusion d'incidences ou capacité de cellule doit avoir son théorème propre. `TowerRoomAtInfinity` ne donne pas cette exclusion ; sa preuve traite aussi la même hauteur.

## Priorité suivante

Construire un certificat arithmétique de besoin spectral (résidu non représentable par un support donné, ou observable imposant une incidence) avec les poids et le complément complets. Un simple résidu non nul ne suffit pas : il faut exclure sa représentation avec les mêmes fréquences et d'autres paramètres radiaux. Publier séparément : besoin de support supplémentaire, besoin de fréquence supplémentaire, puis sélection ON. Ne jamais fusionner ces trois étapes.
