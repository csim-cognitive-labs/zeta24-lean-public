# LUNA — protocole d'exécution causal Premiers → Zéros

Ce protocole complète `LUNA_ROOT_CAUSE_EXECUTION_20261023.md` et le plan global. Il interdit les campagnes finies, les ajustements numériques et les extrapolations depuis des zéros connus. Les sommes finies sont admises seulement comme identités symboliques valables pour tout indice et reliées rigoureusement à l'objet arithmétique complet.

## Contrat de preuve A → B → C → D

Pour chaque propriété, Luna doit produire quatre artefacts :

* **A — source** : définition utilisant seulement Λ, ψ, les premiers consécutifs, les puissances et les identités de diviseurs ;
* **B — contrainte** : égalité, inégalité, unicité ou impossibilité qui ne mentionne aucun zéro choisi ;
* **C — transport** : théorème Lean reliant cette contrainte au reste, à une représentation spectrale complète ou à une coordonnée de Tour ;
* **D — réduction** : comportement admissible effectivement exclu, avec contre-modèle si D échoue.

Une preuve qui s'arrête en C est une obligation documentée, pas une root cause.

## Ordre obligatoire des investigations

### 1. Fréquences nécessaires

Réutiliser `arithmetic_frequencies_unbounded`. Établir séparément les trois propositions suivantes :

* le support ne peut pas être fini ;
* le support ne peut pas être contenu dans une bande de fréquences bornée ;
* un événement local ne peut pas être reproduit par les fréquences déjà présentes.

La première est acquise. La deuxième est acquise dans la formulation « toute représentation admissible porte une fréquence au-delà de tout seuil ». La troisième est ouverte. Elle exige une observable arithmétique qui distingue un nouveau point d'un nouveau poids sur une fréquence existante, sans affecter un écart à un zéro.

### 2. Fréquence et espace d'incidence

Partir de `r = log(p'/p)` et de la décomposition grammaticale de l'écart. Utiliser la cellule seulement après avoir défini depuis les premiers le nombre entier d'incidences. Une valeur ou une borne indépendante `a ≤ d ≤ b` donnerait immédiatement une contrainte sur T ; sans elle, `cell_span_bounds` reste une identité conditionnelle.

Tester existence, unicité, compatibilité des successeurs et prolongement infini. Une famille d'intervalles localement non vides n'est pas encore une chaîne infinie.

### 3. Masse commune

Conserver G1–G3 comme résultat du canal orienté. Construire ensuite la décomposition de l'aire et des excursions en incluant puissances, bords et termes de diviseurs. Le but n'est pas de rebaptiser `ψ(x)-x`, mais d'obtenir un gain nouveau sur le canal commun. Transporter uniquement l'exposant effectivement obtenu vers `remainderExponent`.

### 4. Phase et miroir

La cible locale est `J_E = 0 → J_L = 0`. Le schéma abstrait point fixe + équivariance + sortie unique est déjà prouvé. Pour l'instancier, vérifier séparément : conservation des données arithmétiques par miroir, préservation de l'ordre, préservation du successeur, fibres à même hauteur, multiplicité et couverture. L'admissibilité réfléchie ne doit pas être ajoutée comme prémisse : elle est exactement la conclusion ON locale dans le TDD existant.

## Registre de décision pour chaque tentative

Luna doit remplir dans `ROOT_CAUSE_MASTER_MATRIX.md` : définition source, hypothèses, théorème composé, degré de liberté supprimé, contre-modèle, axiomes, résultat de compilation, et statut parmi `CAUSE DÉMONTRÉE`, `MÉCANISME PARTIEL`, `IDENTITÉ DÉFINITIONNELLE`, `CAUSE OUVERTE`, `ÉQUIVALENT À RH`.

Si deux essais ont la même source et la même conclusion, conserver un seul nom et fusionner les obligations. Si un candidat réintroduit `hDom`, une domination universelle, `θ*≤1/2` ou une loi de rencontre équivalente à RH, le classer immédiatement `ÉQUIVALENT À RH`.

## Livrables et vérification

Compiler les TDD nouveaux individuellement avec `lake env lean`. Contrôler `#print axioms` et rechercher `sorryAx`. Exécuter ensuite `lake build RHV6Fresh`, en conservant l'erreur terminale historique séparée. Publier les logs et le code retour réel. Ne pas présenter le lemme abstrait de miroir comme une cause arithmétique tant que son instanciation n'est pas prouvée.

## Verdict de cette extension

La cause arithmétique globale du renouvellement spectral est établie. La cause locale du choix de la fréquence suivante, la loi d'incidence, la sélection de la phase absolue et la conservation ON restent ouvertes. La prochaine preuve utile doit éliminer l'un de ces degrés de liberté à partir des premiers, plutôt que produire une nouvelle caractérisation de β = 1/2.


## Extension critique — audit de suffisance et protocole de recherche structurelle (23 octobre)

Cette extension complète sans supprimer les sections antérieures. Interdiction inchangée : aucune fenêtre empirique, aucun échantillon, aucune extrapolation.

### A. Corriger le classement des causes

Ne pas confondre : (i) cause arithmétique d'une propriété spectrale ; (ii) théorème arithmétique interne ; (iii) unicité ou identité géométrique ; (iv) implication conditionnelle. Pour chaque ligne de la matrice, nommer **le degré de liberté spectral précis** éliminé. La cause globale de support fréquentiel non borné ne sélectionne ni une hauteur suivante ni une partie réelle. L'unicité d'un successeur ordonné n'est pas l'unicité de sa détermination à partir des premiers.

### B. Examiner la chaîne de reconstruction comme opérateur, pas seulement comme correspondance

Définir explicitement l'application analytique complète `S : spectre admissible -> reste arithmétique` et les classes de spectres autorisées (convergence, multiplicité, symétries, coefficients). Distinguer :

1. **Injectivité globale** : `S(Z₁)=S(Z₂) -> Z₁=Z₂` sous hypothèses vérifiées.
2. **Identifiabilité locale** : une contrainte arithmétique partielle sélectionne le prochain `(β,T)`.
3. **Stabilité/rigidité** : l'identifiabilité locale préserve `β=1/2`.

La propriété 1 n'implique ni 2 ni 3. Rechercher le théorème exact de reconstruction spectrale qui autorise le passage à 2, et isoler la donnée manquante si aucun théorème ne l'autorise. Attention : le reste complet détermine certes le spectre sous unicité, mais utiliser cette unicité pour déduire ON serait circulaire si aucune propriété indépendante de ce reste n'exclut les pôles OFF.

### C. Première voie mathématique : singularités de la transformée arithmétique

Partir de `Λ(n)` et de l'identité de Dirichlet, dans son domaine de convergence absolue :

`D(s)=Σ_{n≥1} Λ(n)n^{-s}=-ζ'(s)/ζ(s)`, pour `Re(s)>1`.

La prolongation méromorphe relie les pôles de `D` aux zéros non triviaux de ζ, avec leurs multiplicités. Cette route fournit une détermination **globale exacte** des fréquences et positions radiales par la donnée arithmétique entière, mais **ne démontre pas leur alignement**. La question indépendante devient : quelle propriété démontrable de `Λ` ou de `ψ` interdit les pôles de `D` pour `Re(s)>1/2` ? Identifier précisément le majorant de reste requis et le classer s'il est équivalent à RH.

Ne pas présenter le prolongement méromorphe comme une nouvelle preuve de ON. Vérifier dans Lean les théorèmes disponibles avant toute formalisation.

### D. Deuxième voie mathématique : différences arithmétiques et obstruction au canal commun

Conserver `A(N)=Σ_{n<N} Λ(n)(N-n)` et `E(N)=A(N)-N²/2`. L'identité universelle `Δ²E(N)=Λ(N+1)-1` signifie que le canal commun ne peut être arbitrairement choisi indépendamment des poids premiers. Mais elle ne donne aucune majoration globale d'E : la double sommation peut accumuler des erreurs. Rechercher une **inégalité nouvelle** sur les sommes corrélées ou les termes croisés, avec une preuve multiplicative indépendante. Tester formellement la possibilité de dériver la borne candidate des seuls résultats G1–G3 ; si un modèle symbolique satisfait G1–G3 avec canal commun non borné, publier le contre-modèle et identifier l'hypothèse manquante.

### E. Troisième voie mathématique : impossibilité d'un budget d'incidences purement grammatical

La donnée `r_n=log(p_{n+1}/p_n)` ne détermine pas l'entier de traversées `d_n` lorsque `v=π/T` est libre. Pour un même `r_n>0`, varier `T>0` fait varier `r_n/v=r_n T/π` sans borne. **Contre-modèle structurel** : les seuls écarts et classes modulo 6 ne bornent pas `d_n`. Chercher donc un invariant supplémentaire tiré du **reste arithmétique global**, non une fonction rebaptisée du nombre de cellules. Exiger que sa définition et sa preuve n'utilisent ni `T`, ni `β`, ni les contacts. Si aucune telle observable n'est construite, déclasser la route du budget d'incidences et poursuivre la voie transformée/canal commun.

### F. Quatrième voie : phase et normalisation

Pour les contacts `log C_j=u+jv`, la donnée des différences détermine au mieux `v` et une classe de phase `u mod v`, non automatiquement `u` absolu ni `β`. Identifier les symétries de reparamétrisation `(u,j) -> (u+kv,j-k)` et la convention de branche qui les élimine. Vérifier si la prétendue observable de phase n'est pas simplement une coordonnée dérivée des contacts du zéro. Rechercher une normalisation imposée par une singularité ou une condition analytique globale, puis prouver qu'elle est arithmétique et indépendante.

### G. Cinquième voie : impossibilité d'une induction ON sans couverture

Une preuve `J_E=0 -> J_L=0` ne ferme RH que si la relation de succession couvre tous les zéros non triviaux, y compris fibres de même hauteur, multiplicités, symétries et éventuelles composantes non atteintes depuis l'ancre. Formaliser un théorème séparé de couverture avant d'annoncer une induction. Vérifier la compatibilité entre l'ordre canonique et le miroir : celui-ci renverse l'ordre radial sur les fibres. Ne pas utiliser l'unicité de l'ordre pour conclure à l'équivariance.

### H. Contrat d'exécution et de publication

Pour chaque voie, publier : théorème source exact, hypothèses, calcul symbolique, test de suffisance logique, contre-modèle si nécessaire, obligation Lean minimale, axiomes, et gain réel sur le verrou terminal. Reclasser les entrées de `ROOT_CAUSE_MASTER_MATRIX.md` selon la propriété spectrale effectivement déterminée. Ne pas compter plusieurs fois la même cause globale sous ses lemmes intermédiaires. Poursuivre les quatre priorités d'Astra, sans échantillons ni fenêtres expérimentales. Ne jamais annoncer un build réussi avant exécution et contrôle des journaux.
