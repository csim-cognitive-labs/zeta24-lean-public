# Verdict final E371–E376

E371 corrige le défaut d’E366 : les points adjacents d’une grille ne sont plus
présentés comme des zéros distincts. Les pics sont détectés, regroupés selon la
résolution logarithmique, puis raffinés par un ajustement joint des fréquences
et coefficients. La calibration synthétique E373 mesure le biais de cette
procédure, mais ne transforme pas sa dispersion en borne certifiée.

E372 apparie sans forcer les estimations aux 12, 24 ou 36 références. Une
estimation non appariée n’est pas un nouveau zéro. E374 vérifie l’inversion des
contacts et sa sensibilité dans le contrôle direct seulement. E375 utilise le
quartet complet dans des scénarios beta synthétiques ; il ne représente pas une
constellation OFF authentifiée de zêta.

Les identités Lean nouvelles sont sans `sorryAx` : signal fixe, inversion
algébrique du contact sous hypothèses de branche, et prédicat explicite de
compatibilité ON. Elles ne fournissent aucune preuve d’identifiabilité depuis
les premiers.

Conclusion mathématique : aucune contrainte arithmétique indépendante nouvelle
sur le reste collectif n’a été obtenue. La borne critique de l’exposant reste
ouverte, le but historique `DemonstrationChain.lean:854` reste séparé et RH
n’est pas démontrée.
