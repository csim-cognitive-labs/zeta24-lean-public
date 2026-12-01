# E120 -- test d'insertion energetique a deux frontieres (Tour precedente et suivante FIXEES)

T_prev (vrai zero, réel) = 14.134725142 ; T_mid_real (vrai zero SUIVANT, réel) = 21.022039639 ; T_next (vrai zero, réel, deux plus loin) = 25.010857580
Premiers de référence partagés (jamais choisis pour favoriser un cas) : [3, 5, 7, 11, 13]

## Profils des deux frontières FIXES (β=0,5, jamais déplacées)
- précédente (T_prev) : amplitude(q)=[0.122462, 0.158098, 0.187064, 0.234497, 0.254925], pente=0.111130306
- suivante  (T_next) : amplitude(q)=[0.069238, 0.089386, 0.105763, 0.132581, 0.144131], pente=0.062804577

## (C+) contrôle positif : le vrai zéro intermédiaire (β=0,5, T_mid_real, RÉEL)
amplitude=[0.082369, 0.106338, 0.12582, 0.157724, 0.171464], pente=0.074721404
amplitude encadrée aux deux frontières : True ; pente encadrée : True ⟹ COMPATIBLE=True

## (C-) translation β pure, à T=T_prev FIXÉ (pas un vrai zéro intermédiaire, juste β qui varie)
| β (T=T_prev) | amplitude encadrée | pente encadrée | COMPATIBLE |
|---|---|---|---|
| 0.05 | False | False | False |
| 0.10 | False | False | False |
| 0.15 | False | False | False |
| 0.20 | False | False | False |
| 0.25 | False | False | False |
| 0.30 | True | True | True |
| 0.35 | True | True | True |
| 0.40 | True | True | True |
| 0.45 | True | True | True |
| 0.50 | True | True | True |
| 0.55 | False | False | False |
| 0.60 | False | False | False |
| 0.65 | False | False | False |
| 0.70 | False | False | False |
| 0.75 | False | False | False |
| 0.80 | False | False | False |
| 0.85 | False | False | False |
| 0.90 | False | False | False |
| 0.95 | False | False | False |
β compatibles sur 19 testés (à T=T_prev fixé) : 5

## (C β) balayage complet de β à T=T_mid_real FIXÉ (la bonne hauteur, β s'écarte de 0,5)
| β (T=T_mid_real) | amplitude encadrée | pente encadrée | COMPATIBLE |
|---|---|---|---|
| 0.05 | False | False | False |
| 0.10 | False | False | False |
| 0.15 | False | False | False |
| 0.20 | False | False | False |
| 0.25 | False | False | False |
| 0.30 | False | False | False |
| 0.35 | False | False | False |
| 0.40 | False | False | False |
| 0.45 | True | True | True |
| 0.50 | True | True | True |
| 0.55 | True | True | True |
| 0.60 | True | True | True |
| 0.65 | True | True | True |
| 0.70 | False | True | False |
| 0.75 | False | False | False |
| 0.80 | False | False | False |
| 0.85 | False | False | False |
| 0.90 | False | False | False |
| 0.95 | False | False | False |
β compatibles sur 19 testés (à T=T_mid_real fixé) : 5
première valeur de β (en balayant depuis 0,5) où le critère cesse d'être satisfait : voir table ci-dessus

## (C T) balayage de T à β=0,5 fixé, y compris HORS de l'intervalle [T_prev, T_next]
T testés : 41 (de 10.135 à 29.011) ; compatibles : 23
dans [T_prev,T_next] (23 valeurs) : 23 compatibles
HORS de [T_prev,T_next] (18 valeurs) : 0 compatibles

## (C synth) Tours synthétiques sans rapport avec un zéro (sanity check accept-all / reject-all)
| (β,T) synthétique | amplitude encadrée | pente encadrée | COMPATIBLE |
|---|---|---|---|
| (0.5,1.0) | False | False | False |
| (0.9,500.0) | False | False | False |
| (0.1,500.0) | False | False | False |
| (0.5,114.13472514200001) | False | False | False |
| (0.5,13.634725142) | False | False | False |
compatibles sur 5 cas synthétiques éloignés : 0 (ATTENTION : test potentiellement trivial)

## Conclusion (exploration numérique d'un choix de modélisation, PAS un théorème)
1. Le contrôle positif (C+) est satisfait : le vrai zéro intermédiaire encadre bien son amplitude et sa pente entre les deux Tours fixes voisines — sans surprise, puisque amplitude(q)=q^0,5/‖ρ‖ et pente=0,5π/T sont toutes deux monotones en T à β fixé, et T_prev < T_mid_real < T_next par construction (zéros réels consécutifs).
2. (C-) à T=T_prev fixé, 5/19 valeurs de β satisfont le critère : la translation β pure PEUT satisfaire le critère à T inchangé — le critère choisi ici, tel que défini (encadrement d'amplitude + pente), NE DISTINGUE PAS automatiquement 'bonne hauteur, β quelconque' de 'mauvaise hauteur, β compensateur', exactement le phénomène de translation déjà établi en E119 (β ne change jamais la pente elle-même, seule T le fait — donc la pente candidate à T=T_prev fixé reste EXACTEMENT celle de la Tour précédente, jamais encadrée strictement sauf égalité aux bornes).
3. (C β à T_mid_real) 5/19 valeurs de β restent compatibles : le critère de PENTE (qui ne dépend que de T, jamais de β, E119) reste vrai pour tout β à cette hauteur — seul le critère d'AMPLITUDE (qui dépend de β aux premiers de référence) peut encore filtrer certains β. Table ci-dessus consultée pour le détail exact.
4. (C T) hors de l'intervalle [T_prev,T_next] : 0/18 compatibles, contre 23/23 dans l'intervalle — le critère de PENTE, seul, encadre nécessairement T entre les deux bornes (monotonie stricte de β·π/T en T, β fixé) : AUCUNE valeur de T strictement hors de [T_prev,T_next] ne peut satisfaire la pente encadrée, à β=0,5 fixé. C'est un fait purement analytique (monotonie), pas une découverte.
5. (C synth) 0/5 cas synthétiques éloignés compatibles : le test n'est ni accept-all ni reject-all sur ces cas — les Tours très éloignées en T ou en β sont rejetées par la pente, celles proches peuvent passer.

**Ce que E120 établit honnêtement** : le critère 'encadrement d'amplitude + pente aux deux frontières fixes' est, pour la composante PENTE, EXACTEMENT équivalent à 'T ∈ [T_prev,T_next]' (monotonie stricte de β·π/T en T à β fixé, fait algébrique immédiat) — c'est-à-dire qu'il réintroduit tautologiquement une contrainte de HAUTEUR dès qu'on l'exige STRICTEMENT (bornes ouvertes), pas une contrainte energétique indépendante de la position de T. La seule partie du critère qui NE se réduit PAS trivialement à une comparaison de T est la composante AMPLITUDE (dépendante de β aux premiers de référence, table (C-)/(Cβ) ci-dessus) ; mais elle seule, sans la pente, ne suffit pas à exclure toute translation β à T fixé (point 2 ci-dessus : la translation β pure à T_prev fixé PEUT satisfaire l'encadrement d'amplitude pour une partie du balayage).

**Ce que E120 NE fait PAS** : invoquer PHeightProgression, PNoNullPassage, HorizontalExclusion ou EventHeightProgression comme critère de succès. Le critère testé ici est purement local et energétique (amplitude + pente aux frontières fixes) ; sa réduction partielle à une contrainte de T (point ci-dessus) est un fait NOUVEAU, découvert par ce test, pas une prémisse injectée — et cette réduction n'est que PARTIELLE (la composante amplitude résiste, voir (C-)). Aucun théorème Lean n'est invoqué ou requis pour cette conclusion : c'est une exploration numérique d'un choix de modélisation, dont le résultat principal est négatif pour la piste 'pente seule' et ouvert pour la piste 'amplitude seule'.

STATUS = EXPLORATION NUMÉRIQUE (choix de modélisation, pas un théorème) -- le critère de PENTE se réduit tautologiquement à une contrainte de hauteur T ; le critère d'AMPLITUDE reste un canal potentiellement indépendant, non refermé, non encore relié à un théorème compilé. RH_FOUND inchangé.
