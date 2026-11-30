# E039 / Tour 10BL — sensibilité de l'instrument spectral premier à la rigidité radiale

Cette expérience ne prouve aucune égalité prime-side. Elle mesure si le dispositif spectral historique
serait sensible à la transformation radiale identifiée en E037/E038.

## Contrôle de masse
La fibre cible porte toujours masse 2 :
- ON: multiplicité 2 à beta=1/2;
- OFF: deux membres réfléchis beta=1/2±delta.
La densité brute ne peut donc pas distinguer les deux contrôles.

## Signal
100 fréquences sont simulées simultanément avec le terme Perron exact c(rho)=-1/(rho(rho+1)).
Les 99 autres fibres restent critiques. La fibre cible est ajustée sur les trois fenêtres logarithmiques
du Stage 11, par régression simultanée des 100 fréquences.

Résultat: le cas delta=0 a une enveloppe stationnaire; tout delta non nul produit une enveloppe
non stationnaire et donc une dérive inter-fenêtres dans le signal synthétique exact.

Mais les mesures Stage 11 sur les vrais premiers sont des estimations de fenêtre avec fuite spectrale
et résolution finie. Elles ne satisfont pas une identité exacte de Hankel; elles ne peuvent donc pas
être utilisées pour affirmer A_gamma(a)=A_gamma(0).

## Verdict
La géométrie radiale est observable en principe par l'instrument spectral, mais l'instrument historique
n'est pas une preuve du zéro de la courbure. Le verrou est l'extraction EXACTE de la fibre depuis
l'histoire première, pas la sensibilité numérique.
