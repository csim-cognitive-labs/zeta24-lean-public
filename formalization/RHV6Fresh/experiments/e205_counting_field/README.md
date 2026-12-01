# E205 — Champ de comptage, sources, contacts et troncature

Expérience numérique du 12 octobre 2026. **12/12 contrôles PASS.**
Base inspectée : `cb6bb99536a391e4327d5e6dd3cfc2da6fe7e65f`.
Aucun fichier Lean modifié, aucun build Lean exécuté, aucune preuve de RH revendiquée.

## Articulation avec E204

Pendant cette exécution, `main` a avancé vers `09289c41d3964ebdea181e3236f2a6e136c22553`, qui contient déjà [E204 — trois Tours dans le canal J](../e204_three_towers_li_field.py). E205 est ajouté séparément, sans écraser E204. Son apport distinct est la reconstruction dans le canal π par Möbius, sur x≤100, avec complément spectral 4..300 et résidu séparé.

## Correction des graphiques de la discussion

Les premières vues montraient seulement des contributions individuelles du canal J autour de li et un signal complexe ancré par translation. Elles ne constituaient pas la reconstruction collective du comptage premier demandée. E205 les distingue explicitement et ajoute le canal π, les ajouts successifs, le crible indépendant, un complément spectral fini et le résidu.

Toutes les figures de comptage utilisent **x positif horizontalement, en échelle linéaire, et des unités de comptage verticalement**. Aucun terme brut `x^ρ/ρ`, aucun terme lissé, aucune normalisation d'amplitude n'est ajouté à li dans la reconstruction. Les sommes finies affichées servent exclusivement à la reconstruction demandée, sans lissage ni usage comme preuve.

## 1. Reconstruction successive

![Fond li, reconstruction après un, deux et trois zéros, et comptage exact](fig1_reconstruction_successive.svg)

Le fond li est affiché avec le fond corrigé B_M. Les trois courbes sont cumulatives : Π₁, Π₂, Π₃. L'escalier noir π(x) provient d'un crible indépendant ; les cercles indiquent π₀ aux premiers (valeur de demi-saut).

## 2. Contributions individuelles et erreurs

![Contributions individuelles dans le canal π et erreurs successives](fig2_signaux_erreurs.svg)

Les contributions a₁, a₂, a₃ sont celles du canal π après inversion de Möbius, et non les termes complexes bruts. Les erreurs sont π₀ − Π_N.

## 3. Complément et troncature

![Correction structurelle, complément spectral et résidu](fig3_complement_troncature.svg)

- Correction structurelle : K_M = B_M − li, calculée sans le crible.
- Complément spectral : A₄:₃₀₀ = Π₃₀₀ − Π₃, calculé directement à partir des zéros 4 à 300, sans ajustement au comptage.
- Résidu : E₃₀₀ = π₀ − Π₃₀₀, **mesuré par différence**. Ce n'est ni une estimation indépendante des zéros omis ni une borne certifiée.
- Identité vérifiée : E₃ = A₄:₃₀₀ + E₃₀₀.

Les pointes proches des premiers sont conservées. Une troncature finie n'est pas uniformément précise de part et d'autre d'un saut. La grille de métriques est séparée de la grille de dessin, pour ne pas surpondérer ces voisinages.

## 4. Où sont les zéros et d'où part le signal ?

![Zéros sources, signal ancré, canal J et canal π](fig4_sources_signaux_canaux.svg)

Le panneau des sources place les trois couples (β,T). Le panneau 3D déploie Z₁ et montre le départ exactement au zéro grâce à une **translation de représentation explicitement choisie** :

$$q_\rho(x)=x^\rho/\rho,\qquad \Gamma_\rho(x)=\rho+q_\rho(x)-q_\rho(1),\qquad \Gamma_\rho(1)=\rho.$$

Les axes 3D portent x, Re Γ et Im Γ. Cette translation n'est pas un théorème disant que le zéro se déplace, ni un phénomène de propagation physique. Les échelles des trois axes sont différentes et indiquées. La relation analytique vers le canal de comptage est :

$$\frac{d}{dx}\operatorname{Ei}(\rho\log x)=\frac{\rho q_\rho(x)}{x\log x}.$$

Le signal q a une valeur initiale finie 1/ρ à x=1. La contribution logarithmique diverge à x→1⁺ ; son dessin commence à 1,005. Les vues individuelles autour de li dans cette figure appartiennent au canal J, et ne sont pas étiquetées comme un comptage premier reconstruit.

## 5. Contacts et limites de leur interprétation

![Contacts de phase et intersections avec li](fig5_contacts_distincts.svg)

Cette figure est un zoom vertical déclaré sur [−1,1] ; la divergence à x=1 n'est pas représentée à hauteur finie. Tous les contacts calculés sur 1<x≤30 sont dans [contacts.csv](contacts.csv), y compris ceux masqués par le zoom.

Pour β>0, T>0, les contacts de phase vérifient Im q(C_k)=0 :

$$\phi=\arctan(T/\beta),\quad C_k=\exp((\phi+k\pi)/T),\quad k\ge0.$$

L'indice k est un numéro dérivé des demi-tours, jamais une donnée indépendante de la Tour. Deux contacts **consécutifs et du même signal** donnent :

$$T=\frac{\pi}{\log(C_{k+1}/C_k)},\qquad \beta=T\cot(T\log C_k).$$

Le rayon vaut C_k^β/|ρ|, et son rapport entre deux contacts successifs est exp(βπ/T). Des contacts non consécutifs sans connaissance du nombre de demi-tours ne permettent pas la même inversion. Les intersections du canal J avec li vérifient au contraire Re Ei(ρ log x)=0 : elles ne suivent pas cette grille exacte. Une résolution numérique locale sur les deux premières intersections retrouve β,T pour les trois signaux ; aucune unicité globale n'est déduite de ce test.

L'amplitude du signal brut vaut exactement x^β/|ρ|. Pour un zéro fixé, la contribution de comptage J a une enveloppe asymptotique de premier ordre 2x^β/(|ρ| log x), qui n'est pas une borne uniforme près de x=1. Retrouver les paramètres d'un signal ne prouve pas à soi seul ζ(ρ)=0.

## 6. Contrôle des canaux et de la coupure de Möbius

![J versus π, et seuils de la coupure finie](fig6_canaux_coupure.svg)

Les seuils x=2^m sont explicitement affichés : le nombre de termes de l'inversion finie change. Avec J exact, les annulations arithmétiques donnent π₀. Avec J_N tronqué, des petits sauts artificiels peuvent subsister à ces seuils. Ils ne sont pas attribués à de nouveaux premiers ni à une propriété des Tours.

## Définitions exécutées

La convention li(x)=Ei(log x) est employée, sans soustraction de li(2). Les membres ρ_j=1/2+iT_j sont les valeurs numériques du fichier Odlyzko déjà présent dans le dépôt ; chaque contribution inclut le conjugué. La fonction complexe est évaluée comme Ei(ρ log x), **pas** en réappliquant le logarithme principal à x^ρ.

$$J_0(x)=\sum_{p^k<x}\frac1k+\frac12\sum_{p^k=x}\frac1k,$$

$$C(x)=-\log2+\int_x^\infty\frac{dt}{t(t^2-1)\log t},$$

$$b_j(x)=-2\Re\operatorname{Ei}(\rho_j\log x),\qquad J_N(x)=\operatorname{li}(x)+C(x)+\sum_{j=1}^N b_j(x).$$

Pour x≥2, M(x)=⌊log x/log 2⌋ :

$$B_M(x)=\sum_{m=1}^{M(x)}\frac{\mu(m)}m[\operatorname{li}(x^{1/m})+C(x^{1/m})],$$

$$a_j(x)=\sum_{m=1}^{M(x)}\frac{\mu(m)}m b_j(x^{1/m}),\qquad \Pi_N(x)=B_M(x)+\sum_{j=1}^N a_j(x).$$

La convention de comparaison est π₀(p)=π(p)−1/2 aux nombres premiers, π₀(x)=π(x) ailleurs. Aucun premier n'entre dans la production de B_M, a_j ou Π_N ; les premiers servent uniquement au comptage de référence et à l'évaluation des erreurs.

La correction intégrale est évaluée par la série Σ E₁(2k log x), k=1..48. Pour x≥2, le reste est inférieur à
`2^(-98)/(98 log(2) (1−2^(-2)))`, donc inférieur à 7e−32 ; ce n'est pas la précision du calcul flottant. Un contrôle indépendant par quadrature mesure l'accord numérique. Les zéros d'entrée sont arrondis à neuf décimales et les résultats sont en double précision.

## Exécution et données

Depuis le dépôt :

```bash
python formalization/RHV6Fresh/experiments/e205_counting_field.py
```

Dépendances : Python 3, NumPy, SciPy, Matplotlib. Les versions effectivement utilisées figurent dans [results.json](results.json). Le script produit SVG, PNG, CSV et JSON à côté de ce rapport ; les SVG sont publiés ici sans dépendance à un CDN.

- [Code exécutable](../e205_counting_field.py)
- [Grille de calcul](counting_grid.csv)
- [Contacts et inversions](contacts.csv)
- [Contrôles, métriques et provenance](results.json)
- Source : `../data/odlyzko_zeros1_first300.txt`, blob Git `46a9e82a638fb4d0c23bfbfec5cfd8ca6e88bfad`.

Les scripts E150, E201 et E203 ont été consultés pour respecter la séparation des canaux et les conventions de contact du dépôt. Ils ne sont pas modifiés. Aucun statut de certification Lean n'est ajouté par cette expérience.

Références analytiques : [DLMF 6.6](https://dlmf.nist.gov/6.6), [DLMF 6.12](https://dlmf.nist.gov/6.12), [DLMF 6.16](https://dlmf.nist.gov/6.16), [formule explicite et inversion de Möbius, NTIC](https://www.math.gordon.edu/ntic/ntic2021/section-riemann-formula.html).

## Résultats mesurés

Grille dédiée : x=n+0,371, n=2,…,99. Les valeurs ci-dessous ne sont pas des bornes globales sur l'intervalle.

| Zéros retenus | RMS de π₀−Π_N | Maximum absolu sur cette grille |
|---:|---:|---:|
| 1 | 0,340054 | 0,895187 |
| 2 | 0,311220 | 0,817944 |
| 3 | 0,301615 | 0,897813 |
| 300 | 0,036212 | 0,130395 |

Le RMS diminue sur ces quatre configurations ; le maximum augmente entre deux et trois zéros. Aucun principe de diminution point par point n'est établi. L'identité finale avec le résidu est une décomposition vérifiée, pas une validation indépendante de la queue infinie.
