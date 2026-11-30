# Rigidité radiale : preuve finie et raccord infini manquant

24 octobre 2026. Preuve mathématique ; ne pas présenter cette section comme une nouvelle loi arithmétique ou un théorème Lean déjà compilé.

## Z1 — Théorème fini, avec sa cause réelle

Soit `F(u)=Σ_{j=1}^m c_j exp((α_j+iT_j)u)` pour u≥0. Regrouper les termes ayant le même couple (α,T), puis retirer ceux de coefficient regroupé nul. Si F est bornée, alors tous les α_j≤0.

Preuve. Supposer α=max α_j>0. Après multiplication par exp(−αu), la somme des termes de croissance maximale est un polynôme trigonométrique P(u) ; les autres termes tendent vers zéro. La bornitude de F impose donc P(u)→0. Mais

`lim_{L→∞}(1/L)∫₀ᴸ |P(u)|²du = Σ_{α_j=α}|c_j|²>0`.

Les termes diagonaux donnent cette somme ; pour T_j≠T_k, la moyenne de exp(i(T_j−T_k)u) est `(exp(i(T_j−T_k)L)−1)/(i(T_j−T_k)L)→0`. Comme P est borné et tend vers zéro, sa moyenne quadratique doit tendre vers zéro : contradiction.

La cause est l'orthogonalité moyenne des fréquences distinctes à croissance maximale. Ni l'alphabet modulo 6 ni une hypothèse de stabilité première n'interviennent dans cette preuve. La bornitude de F doit être obtenue ailleurs.

Avec α_j=β_j−1/2, le théorème exclut les modes à droite SI cette borne indépendante existe pour le signal concerné. Les miroirs d'un point de gauche fournissent un point de droite seulement pour un spectre où la symétrie de zêta a été établie.

## Z2 — Pourquoi ne pas demander inutilement une amplitude normalisée bornée

La bornitude uniforme du reste normalisé par x^(1/2) n'est pas un acquis, ni une conséquence automatiquement disponible de RH. La cible du projet autorise x^ε et/ou des logarithmes. Il faut transporter exactement le type de borne réellement démontré, plutôt que durcir le but en demandant une amplitude constante du signal collectif.

Pour une série infinie, il peut ne pas y avoir d'exposant maximal atteint, et les échanges de limite/projection exigent un contrôle du complément. Utiliser les théorèmes de Mellin et `SpectralRepresentation` du projet, avec leurs hypothèses de sommabilité et finitude locale. Ne pas appliquer Z1 à chaque troncature comme si la borne de la somme infinie bornait toutes ses troncatures.

## Z3 — Transport analytique exact à fournir à Luna

Avec `A(X)=Σ_{n<X}Λ(n)(X−n)` et `E(X)=A(X)−X²/2`, dans Re z>1 :

`∫₁^∞E(X)X^(−z−2)dX = (−ζ'/ζ)(z)/(z(z+1))−1/(2(z−1))`.

En effet, pour n≥2,

`∫_n^∞(X−n)X^(−z−2)dX=n^(−z)/(z(z+1))`.

La convergence absolue de la série de Mangoldt justifie l'interversion ; l'intégrale du fond est `1/(2(z−1))`. Au voisinage d'un zéro non trivial ρ de multiplicité m, le résidu du membre droit est `−m/(ρ(ρ+1))`, non nul.

Une borne indépendante `|E(X)|≤C X^(1+θ)` rendrait l'intégrale holomorphe pour Re z>θ par domination sur les compacts. Un zéro dans ce domaine contredirait alors le résidu non nul. Pour une famille de bornes avec θ=1/2+ε pour chaque ε>0, tous les zéros de partie réelle >1/2 seraient exclus. Le miroir `ρ↦1−conj(ρ)` exclurait ensuite ceux à gauche.

Ce transport est une implication conditionnelle légitime, pas la preuve de sa prémisse. L'inégalité sur E reste la cause arithmétique manquante. Une fois l'exclusion globale établie, la conservation ON locale suit sans avoir à inventer un mécanisme de création d'un zéro par écart premier.
