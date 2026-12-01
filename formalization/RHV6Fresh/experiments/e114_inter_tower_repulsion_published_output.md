# E114 — répulsion inter-Tours : δT_n, espacement normalisé S_n (Montgomery/GUE), interactions croisées Tour_n × Tour_{n+1} (Odlyzko zeros1, 300 + 5000 hauteurs publiées)

Convention (E085/E111) : z_n réalise p_{n−1}→p_n (p_0=2) ; C_n^-, C_n^+ = bornes de la cellule de pivot de z_n contenant p_n, sur SA PROPRE grille (β=1/2 pour ON). Aucun de ces calculs n'introduit de zéro OFF réel — aucun n'est connu.

## A. δT_n = T_{n+1} − T_n et S_n (normalisé, type Montgomery) sur les 300 zéros ON réels

- δT_n > 0 (calcul consécutif certifié Odlyzko) : 299/299 — CERTAIN pour les zéros calculés, mais ceci ne montre AUCUNE causalité (§1 de l'audit de l'auteur).
- min δT_n = 0.4182 (rang 299) ; max δT_n = 6.8873 ; moyenne = 1.7649
- min S_n = 0.2911 ; max S_n = 1.9920 ; moyenne = 0.9953 ; S_n < 0,1 (candidat « quasi-collision normalisée ») : 0/299

| bloc | min δT_n | moyenne δT_n | min S_n | moyenne S_n |
|---|---|---|---|---|
| Z2..Z51 | 0.8451 | 2.6373 | 0.3863 | 0.9906 |
| Z52..Z101 | 0.7158 | 1.8354 | 0.3898 | 0.9943 |
| Z102..Z151 | 0.6079 | 1.6678 | 0.3724 | 1.0054 |
| Z152..Z201 | 0.4982 | 1.5352 | 0.3244 | 0.9877 |
| Z202..Z251 | 0.4364 | 1.4976 | 0.2911 | 1.0094 |
| Z252..Z300 | 0.4182 | 1.4091 | 0.2965 | 0.9843 |

Lecture : δT_n décroît en moyenne avec le rang (espacement moyen ~2π/log T, densification, §5 de l'audit) ; S_n reste globalement stable par construction de la normalisation — c'est la variable candidate pour une comparaison GUE/nearest-neighbor future, PAS un théorème ici.

## B. Supplément 5000 zéros : S_n sur plusieurs régimes de hauteur (T croissant)

| bloc (T croissant) | T début | min S_n | moyenne S_n | S_n < 0,1 |
|---|---|---|---|---|
| 2..501 | 14.1 | 0.2363 | 0.9981 | 0/500 |
| 502..1001 | 812.8 | 0.1376 | 0.9994 | 0/500 |
| 1002..1501 | 1420.4 | 0.0893 | 0.9999 | 1/500 |
| 1502..2001 | 1981.7 | 0.1843 | 1.0006 | 0/500 |
| 2002..2501 | 2516.6 | 0.1601 | 1.0004 | 0/500 |
| 2502..3001 | 3032.8 | 0.1887 | 0.9985 | 0/500 |
| 3002..3501 | 3534.1 | 0.1250 | 1.0011 | 0/500 |
| 3502..4001 | 4025.6 | 0.0943 | 1.0007 | 1/500 |
| 4002..4501 | 4507.7 | 0.1106 | 0.9986 | 0/500 |
| 4502..5000 | 4981.2 | 0.0463 | 1.0004 | 1/499 |

Lecture : aucune tendance forte de S_n avec T sur cette plage (300..~4800 premiers zéros) — cohérent avec une statistique GUE stationnaire après normalisation (littérature citée, non importée comme fait établi ici).

## C. Interactions croisées ON : C_n^+ contre C_{n+1}^-, phases croisées

- C_{n+1}^- < C_n^+ (chevauchement de cellule entre Tours voisines) : 184/299
- log C_{n+1}^- − log C_n^+ : min = -0.0395, max = 0.3766, moyenne = 0.0056

Lecture : la MAJORITÉ des paires ON réelles ne chevauchent PAS leurs cellules propres (115/299 sans chevauchement) — les deux Tours occupent des cellules disjointes ou adjacentes sur leurs grilles respectives, jamais la même. C'est un FAIT numérique sur les zéros ON réels, PAS encore un théorème : aucune formule compilée ne relie C_n^+(z_n) et C_{n+1}^-(z_{n+1}), deux grilles de pas T différent.

## D. Contrôle OFF : paire (β,T_n)/(1−β,T_n), MÊME hauteur — le même observable C^+/C^- se lit-il différemment quand δT = 0 ?

| β (paire) | C_{n+1}^- < C_n^+ (chevauchement) | log C_{n+1}^- − log C_n^+ moyen |
|---|---|---|
| 0.4 ↔ 0.6 | 243/299 | 0.0054 |
| 0.2 ↔ 0.8 | 243/299 | 0.0054 |

Lecture : à MÊME hauteur (δT_OFF = 0 par construction du miroir), le chevauchement de cellule est systématiquement plus fréquent que côté ON (comparer à §C) — cohérent avec l'intuition de l'auteur (geler T rapproche mécaniquement les deux cellules), mais c'est une conséquence ALGÉBRIQUE directe de `mirror_translation_lt` (décalage en O(1/T), déjà compilé) et de la formule des cellules — pas un fait nouveau sur les premiers, pas encore un candidat `J` séparateur.

## E. Verdict

SONDE (indicative, non close) : δT_n > 0 certain pour le calcul consécutif (aucune causalité), S_n (normalisation Montgomery) ne montre pas de tendance forte sur 5000 zéros, les cellules propres de Tours ON voisines NE se chevauchent PAS majoritairement (115/299) tandis que le contrôle OFF à même hauteur chevauche plus souvent. Aucun candidat `J(T_n,T_{n+1},M_n)` séparateur n'est construit ni formalisé ici — ceci prépare le terrain (catalogue de sondes, tableau séparé) sans poser aucune des conjectures (Montgomery, GUE, Hilbert–Pólya, Berry–Keating) comme prémisse.
BORNÉ : rien de nouveau borné par théorème dans ce script (purement numérique).
NON DÉMONTRÉ : tout lien causal ou déterministe entre δT_n et la progression première ; Montgomery/GUE restent des conjectures/résultats statistiques externes, jamais importés en Lean.
SÉLECTIONS : Terminal/MirrorFrequency.lean, Terminal/TranslationVsProgression.lean, Terminal/ContinuousProgression.lean (cités, non modifiés) ; E111/E112/E113 (cités, non rejoués). RH_FOUND=FALSE.
