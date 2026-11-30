# Audit de méthode des dernières expériences (E334 → E342) — 2026-10-18

Cadre fixé par l'auteur : une seule vérité. Trois zéros certifiés ; leurs courbes dans le plan du comptage autour de li
(fréquences, amplitudes, points de rencontre) corrigent partiellement les écarts des premiers sur tout l'horizon ; le chemin
inverse, depuis les écarts, doit retrouver T et β sans les fixer à l'avance ; seuls les arrondis sont tolérés.

Grille de lecture : pour chaque expérience, (a) quelles entrées le producteur reçoit en plus des premiers, (b) le modèle a-t-il
une amplitude libre, (c) la conclusion annoncée, (d) verdict de méthode.

| Expérience | Entrées autres que les premiers | Amplitude libre | Conclusion annoncée | Verdict de méthode |
|---|---|---|---|---|
| E334 (reconstruction spectrale inverse, X = 10⁸) | aucune dans le producteur ; mais choix de fenêtre et méthode « v2 » décidés après lecture des résultats (requalification E336) | non | β̂ = 1/2 à 1e−8 sur 100 hauteurs | mesure valide des fréquences et exposants ; critères a posteriori (E336 §1–2) ; précision présentée comme vérification d'identité, pas comme preuve : correct |
| E335 (ancre arithmétique, trois arrivées, rupture hypothétique) | aucune dans le producteur | non | 49 PASS / 5 FAIL ; « aucune contrainte indépendante » | la partie « rupture hypothétique » place un zéro fabriqué : ses conclusions ne portent pas sur zêta (règle de l'auteur, 2026-10-15) ; la partie reconstruction est valide |
| E336 (matrice locale–globale) | aucune | non | identités, « aucune contrainte indépendante » | identités exactes, vraies pour toute position : elles ne peuvent ni confirmer ni infirmer la position ; conclusion négative hors sujet pour le chemin inverse |
| E337 (plan du comptage, x ≤ 100) | les trois hauteurs certifiées en entrée | non | diagnostic ; contacts Ei ≠ contacts tangentiels | contrôle direct, pas une inversion ; correct dans son statut déclaré |
| E338 (premiers → fréquences → comptage, x ≤ 2000) | aucune | **OUI** (coefficient a_j libre par mode) | « le programme n'identifie pas correctement β dans le plan du comptage » | **ERREUR DE MÉTHODE** : l'amplitude d'une courbe est fixée par (T, β) seuls, 2x^β/(\|ρ\| log x) (multiplicité 1). Un coefficient libre rend β et a_j dégénérés sur une fenêtre courte : les β de 0,41–0,54 et les a_j de 0,91–1,37 sont l'effet de cette dégénérescence, pas une limite du plan du comptage. La conclusion négative est fausse (voir E343 : sans coefficient libre, β est retrouvé) |
| E340 (fenêtre 36 écarts, contrôle direct) | les trois hauteurs certifiées | non | résidu R_n après trois courbes ; « d1 > d2 sur 20/36 » | contrôle direct, pas une inversion ; correct dans son statut |
| E341 / E342-A (inversion spectrale, fenêtres grammaticales) | bande de recherche ]5, coupure[, comptage Lean N(28) = 3 ou N(30) = 3 dans la borne du complément et la pondération | non | T et β retrouvés à 1e−9 / 1e−11 | **PRIOR PARTIEL** : le nombre de modes sous la coupure et la bande de fréquences sont pris du comptage certifié ; le résultat est une inversion « à nombre de zéros connu », pas une inversion aveugle au sens de l'auteur. L'objet mesuré (fonctionnelle lisse P(ω)) n'est pas la courbe des écarts autour de li. La précision est réelle mais la méthode fixe à l'avance une partie de ce qu'elle retrouve |
| E342_OnAmplitudeCheck | hypothèse RH | — | « sous RH, amplitude propre constante » | conditionnel à RH : ne porte rien sur le chemin inverse |
| Bloc ÉTAT « pourquoi aucune avancée » (a0c97ede) | — | — | « toute expérience sur fenêtre finie laisse le but intact » | énoncé sur la preuve Lean, pas sur la mesure ; il ne contredit pas le chemin inverse et ne le remplace pas |

Erreurs de méthode retenues :

1. **Coefficient d'amplitude libre (E338)** : interdit par la règle de la courbe (amplitude = fonction de (T, β)). C'est la source
   de la conclusion fausse « β non identifiable dans le plan du comptage ».
2. **Prior de comptage et de bande (E341, E342-A)** : le nombre de zéros sous la coupure et la bande ]5, coupure[ ont été pris
   du comptage certifié. Le chemin inverse demandé ne les connaît pas.
3. **Zéros fabriqués (E335 partie X, et toute expérience antérieure à remplacement ou insertion)** : hors sujet pour zêta.
4. **Échantillon dispersé (première version d'E343, écartée)** : 36 écarts répartis sur six décades donnent 36 nombres pour
   environ 45 composantes d'amplitude supérieure à 10 % de la première : repliement, fréquences fausses (8,2 ; 40,5).
   Un écart n'apporte qu'un nombre (le niveau de J0 − F ; la forme intérieure est celle de −li). L'échantillon doit être
   dense en log x : écarts consécutifs.

5. **Erreur quadratique non pondérée sur des écarts consécutifs (deuxième version d'E343, écartée)** : la croissance en
   √x concentre l'erreur sur les plus grands x, et la densité des premiers (e^u/u par unité de u) concentre les points
   sur la dernière décade ; la fenêtre effective se réduit à une fraction d'unité de log x, les fréquences 14, 21, 25 se
   fondent en un pic vers 20. Correction : poids de quadrature (longueur de l'écart en u) et poids d'échelle (log x/√x)
   sur les résidus ; le modèle, lui, n'est pas normalisé et garde son amplitude x^β.

6. **Sous-échantillonnage du balayage de fréquences (troisième version d'E343, écartée)** : garder un point sur onze
   pour accélérer le balayage repliait les fréquences (pics parasites 20,3 ; 9,7 ; 7,3 sur l'échantillon x ≤ 10⁵) ; le
   balayage complet donne, dans l'ordre de leur poids, 14,15 ; 21,0 ; 25,0 ; 32,9 ; 37,55 ; 30,45 ; 48,0 ; 40,9 ; 56,45 ;
   59,35 — les dix premières hauteurs de zêta, depuis les seuls premiers.

Ce que E343 corrige : modèle sans amplitude libre, aucune entrée autre que les premiers, échantillons d'écarts consécutifs,
β libre dans ]0, 1[, extraction progressive des modes, règles des courbes relues sur les courbes reconstruites.
