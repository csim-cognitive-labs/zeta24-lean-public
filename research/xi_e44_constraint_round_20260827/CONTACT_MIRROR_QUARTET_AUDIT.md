# X30 — expérience logique sur le même quartet OFF et les contacts E44

Date : 2026-08-27

## Objet fixé

On ne change pas d'objet pendant l'expérience.

Quartet de contrôle :

```text
0.4 + i gamma
0.6 + i gamma
0.4 - i gamma
0.6 - i gamma
```

avec

```text
gamma = 14.134725141734693790457251983562470270784257115699.
```

Le point central de contrôle est `0.5 + i gamma`.

IMPORTANT : les membres `0.4/0.6` sont les contrôles OFF synthétiques déjà présents dans la base E44. Ils ne sont pas des zéros de zêta. Le point central est numériquement un zéro parce que gamma a été choisi comme première ordonnée non triviale connue. Cette sélection ne doit jamais être utilisée comme preuve d'une implication OFF -> centre.

## Question

Quelles informations sont réellement portées par les deux contacts E44 ?

On veut distinguer sans approximation :

1. l'information de hauteur ;
2. l'information radiale ;
3. ce que la symétrie miroir annule ;
4. ce qu'elle conserve ;
5. ce qui relève seulement des coordonnées E44 ;
6. ce qui relève réellement de l'annulation de zêta/xi.

## Décomposition exacte

Pour un étage `m`, poser

```text
q_m = gamma/(m*pi)
delta_m = log(R/L) = m*pi/gamma
theta = pi*q_m*log(L).
```

La formule E44 donne exactement

```text
beta = gamma*cot(theta).
```

Conséquence 1 : à hauteur et étage fixés, `delta_m` est indépendant de beta. La largeur `log(R/L)` porte donc la hauteur, pas la position radiale.

Conséquence 2 : la position radiale est portée par `theta`, c'est-à-dire par la position du contact gauche dans la largeur.

## Décodeur miroir exact

Pour la paire miroir `beta` et `1-beta`, avec phases de contact `theta_L` et `theta_R` :

```text
gamma*cot(theta_L) = beta
gamma*cot(theta_R) = 1-beta.
```

Donc :

```text
gamma*(cot(theta_L)+cot(theta_R))/2 = 1/2,
```

et

```text
gamma*(cot(theta_R)-cot(theta_L))/2 = 1/2-beta
```

à un signe d'orientation près selon le membre nommé gauche/droit.

Pour le quartet `0.4/0.6` :

```text
centre reconstruit = 0.5
écart radial absolu = 0.1
y = écart^2 = 0.01
second moment radial du quartet = 4*y = 0.04.
```

Ceci est une identité de coordonnées, pas une observation statistique.

## Test multi-étage sur le même quartet

L'expérience a été répétée pour `m=1..10`, sans changer beta ni gamma.

Sur la branche E44 utilisée par les données actives :

```text
theta_m = theta_1
L_m = L_1^m
R_m = R_1^m.
```

La largeur brute augmente avec m, les valeurs brutes L et R changent fortement, mais les quantités décodées restent exactement :

```text
centre = 0.5
x = 0.1
y = 0.01
4*y = 0.04.
```

Conclusion : le transport dans les étages ne détruit pas le défaut radial. Il le réencode dans des contacts différents tout en conservant la phase canonique.

## Contrôle numérique m=1

```text
beta=.4 : L=1.11530592815357339289576148101
            R=1.39290201846163803270992560019

beta=.5 : L=1.11474839725797217184525667300
            R=1.39220571990333723556912003550

beta=.6 : L=1.11419142348808360849271850327
            R=1.39151011713756305264249074900
```

La reconstruction canonique du contact central depuis les deux phases miroir donne une erreur nulle à la précision de travail.

En revanche, prendre naïvement la moyenne ou moyenne géométrique des contacts bruts n'est pas exact. Dès `m=1`, la moyenne géométrique de L diffère du contact central d'environ `1.39e-7`; à `m=10`, l'écart atteint environ `3.70e-6` pour L et `3.42e-5` pour R.

Règle méthodologique : ne jamais moyenner L/R bruts pour tirer une conclusion miroir. Passer par la coordonnée canonique `theta`, puis par `gamma*cot(theta)`.

## Contrôle xi/zêta au même gamma

À cette hauteur :

```text
beta=.4 : |zeta| ~ 8.262e-2
beta=.6 : |zeta| ~ 7.619e-2
beta=.5 : |zeta| ~ 1.93e-49  (précision de travail)
```

Les deux contrôles OFF ne sont donc pas des zéros.

Dans la décomposition centrée xi :

```text
A(.01,gamma) ~ -8.012684e-6
G(.01,gamma) ~  1.380864e-3
```

pour les deux membres miroir après quotient radial. Les signes imaginaires de xi sont opposés avant division par x, comme imposé par la symétrie.

Ainsi les contacts peuvent reconstruire exactement `y=.01`, mais ils ne provoquent pas `A=G=0`.

## Expérience logique sur un véritable OFF hypothétique

Si l'on remplace le contrôle synthétique par un vrai zéro non trivial hypothétique

```text
rho = beta+i gamma, beta != 1/2,
```

alors son miroir à même hauteur est aussi un vrai zéro. Les mêmes identités de contacts donnent exactement :

```text
centre de la paire = 1/2
x = beta-1/2 != 0
y = x^2 > 0.
```

Et zerohood donne simultanément :

```text
A(y,gamma)=0
G(y,gamma)=0.
```

C'est une reformulation exacte du verrou A/G en coordonnées de contacts.

La symétrie des contacts n'envoie donc pas un OFF sur `y=0`. Elle annule seulement le signe de x et conserve exactement `y>0`.

## Hypothèses issues de X30

### H41 — séparation hauteur/radial dans les contacts

La largeur logarithmique porte la hauteur ; la phase canonique du contact porte beta.

Statut : `PAPER_PROVED_EXACT_FROM_E44`.

### H42 — décodeur miroir de contact

Le couple de contacts miroir reconstruit exactement le centre `1/2` et l'écart radial `x`, donc `y=x^2`.

Statut : `PAPER_PROVED_EXACT_FROM_E44`.

### H43 — invariance de la trace radiale sous les étages

Pour un même point `(beta,gamma)` sur la branche active, les étages modifient L/R mais conservent la phase de contact, beta, x et y ; `L_m=L_1^m`, `R_m=R_1^m`.

Statut : `PAPER_PROVED_EXACT_ON_ACTIVE_BRANCH / LEAN_CANDIDATE`.

### H44 — collapse des contacts implique zerohood central

Énoncé candidat : si les deux membres miroir d'un vrai OFF sont des zéros, la reconstruction centrale de leurs contacts forcerait aussi l'annulation au contact central.

X30 ne le prouve pas. Le fait que le centre soit un zéro dans ce contrôle vient du choix de gamma.

Statut : `OPEN / HIGH_CIRCULARITY_RISK / REQUIRES_ZETA_SPECIFIC_CAUSE`.

### H45 — pont contact radial vers A/G

Le contact donne déjà exactement `y`; le pont trivial vers A/G est seulement une substitution de coordonnées. Le progrès terminal exigerait une loi indépendante du type :

```text
true zerohood + contact structure -> impossibility of A(y,t)=G(y,t)=0 for y>0
```

sans supposer l'absence d'OFF.

Statut : `OPEN / PRIORITY_1`.

## Conclusion scientifique

X30 élimine une ambiguïté importante : la largeur n'est pas la variable qui force le centre. La hauteur fixe la largeur. La partie réelle est dans la phase interne des contacts.

La symétrie miroir fait exactement deux choses dans ces coordonnées :

```text
elle reconstruit le centre par la moyenne canonique ;
elle conserve le défaut radial par la différence canonique.
```

Donc l'information recherchée n'a pas disparu dans les contacts. Elle est au contraire conservée exactement et de manière indépendante de l'étage.

Le nouveau verrou expérimental devient plus local : trouver une propriété spécifique à zêta/xi qui agit sur cette différence de phase de contact et qui est incompatible avec zerohood lorsque cette différence est non nulle.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
