# Audit causal : transitions, écarts et phases — 2026-10-24

## Provenance et statut
Analyse indépendante des 5 000 écarts consécutifs à partir de p=5 (5 001 premiers, dernier 48 647). Les nombres ci-dessous ont été recroisés avec le CSV local de l'expérience; le script autonome `causal_phase_transition_scan_20261024.py` régénère les données à partir d'un crible. Ce document ne prétend ni à une preuve de RH ni à une compilation Lean. Les minima de fenêtres sont des sélections rétrospectives, non des prédictions.

## Comptages et sommes exacts
| transition | effectif | somme des écarts |
|---|---:|---:|
| 1→1 | 994 | 11046 |
| 1→5 | 1490 | 14522 |
| 5→1 | 1490 | 11800 |
| 5→5 | 1026 | 11274 |
| total | 5000 | 48642 |

La compensation des **effectifs orientés** est télescopique : N(1→5)−N(5→1)=(s_final−s_initial)/2 selon la convention des signes, et vaut zéro ici. L'écart des sommes croisées vaut 2722, pas zéro. Pour les croisements, g(1→5)=6k+4 et g(5→1)=6k+2, donc avec effectifs égaux, S15−S51=6(Σk15−Σk51)+2N15. Ici (2722−2980)/6=−43. Le résidu de cellules −43 est une information distincte de l'effet modulo 6; ne pas appeler la différence brute « compensation de phase ».

## Phase : identité exacte et limites
Pour tout T réel et toute paire de premiers consécutifs p<q, Δθ(T)=T log(q/p)>0 pour T>0; somme de toutes les arêtes jusqu'à N : T log(p_N/5). Pour un même préfixe, toute somme **linéaire** d'incréments Δθ avec coefficients grammaticaux indépendants de T est proportionnelle à T. Donc un ratio de telles sommes est identique pour Z1,Z2,Z3 **par construction** : cela ne démontre aucune synchronisation des zéros. Les contributions oscillatoires exp(iT log p) ne sont pas linéaires en T; tester leurs phases et coefficients exacts séparément. Le terme normalisé p^(β−1/2) exp(iT log p) est un diagnostic modal, non à lui seul le canal exact de comptage. L'identité d'inversion des contacts ne sélectionne pas β=1/2.

## Causalité et objections
- Grammaire modulo 6 : autorise les transitions et contraint leur ordre, pas les tailles des écarts.
- Consécutivité : tout candidat intermédiaire est composite; partition par plus petit facteur premier; pas de budget de compensation démontré.
- G4 et T1 : l'orientation bornée donne une variation pondérée et un canal H holomorphe pour Re z>0. Cela vaut pour des suites abstraites à deux états; ne contrôle pas le canal commun C.
- T2 : les puissances k≥2 donnent Q holomorphe pour Re z>1/2; les singularités possibles restent dans le canal commun.
- Les coordonnées C,S,T,P se réduisent à C,K,S,H, avec K=D15+D51, H=D15−D51; S=Σχ₃(p) log p/p^z, lié au caractère modulo 3. Identités dans Re z>1; prolongements avec leurs domaines propres. La différence S−T=2H n'implique pas la régularité de C.
- Les excursions nécessitent masse δ et moment μ : leur effet intégré est Xδ−μ. Une compensation de masse seule n'est pas une compensation du reste.
- Le transport Mellin de E(X)=ΣΛ(n)(X−n)_+−X²/2 est conditionnel à une **borne indépendante**. Ne pas compter une reformulation de E comme nouvelle cause.

## Hypothèses falsifiables pour Fable
H1 : le résidu de cellules des croisements présente des retours ou une borne après correction du terme +2N15; comparer à chemins abstraits admissibles et modèles de candidats filtrés. Aucun retour fini ne prouve une borne infinie.
H2 : les excursions authentiques induisent des contraintes signées conjointes sur δ et μ non impliquées par l'alphabet; calculer le résidu exact et les contre-modèles.
H3 : la mesure de phase log(q/p) pondérée par les transitions se rapproche d'un équilibre plus fort que celui d'un automate à deux états avec mêmes marges; utiliser contrôles et ne pas confondre ratio normalisé et décroissance absolue.
H4 : le filtrage par plus petit facteur premier et la position entre voisins p⁻,p⁺ produit une identité de corrélation non tautologique qui améliore un majorant du canal commun. Exiger une borne quantitative prouvée.
H5 : examiner une énergie intégrée du reste et ses termes croisés, sans postuler sa finitude; la finitude à tous σ>1/2 serait de force RH.

## Règles de validation
Reproduire toutes les lignes; vérifier 5000 arêtes=5001 premiers; tester les extrémités et les fenêtres; calculer des mesures absolues et relatives; sélectionner les fenêtres sur une portion et évaluer hors échantillon; ne jamais inférer une loi à l'infini depuis 5000 écarts. Auditer les théorèmes Lean existants, distinguer preuve inconditionnelle, identité définitionnelle, conditionnel RH, compilation ciblée et build global. Aucun nouveau gain sur le canal commun ni conservation ON n'est démontré ici.
