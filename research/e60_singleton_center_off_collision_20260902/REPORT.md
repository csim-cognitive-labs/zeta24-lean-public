# E60 — cellule singleton C1–C2 et collision OFF sur le même premier central

Date : 2026-09-02

## 1. Règle testée

On compte directement le contenu premier de la cellule formée par la paire de contacts :

\[
I=(C_-,C_+],\qquad
N_{\mathbb P}(I)=\pi(C_+)-\pi(C_-).
\]

Le même comptage peut être écrit directement sous forme von Mangoldt/Möbius :

\[
N_{\mathbb P}(I)
=\sum_{r\ge1}\frac{\mu(r)}r
\left[J(C_+^{1/r})-J(C_-^{1/r})\right].
\]

Il s'agit d'un seul comptage d'intervalle. Les valeurs aux deux bornes ne sont qu'une manière de calculer cette différence ; elles ne constituent pas deux sélecteurs indépendants.

Si

\[
N_{\mathbb P}(I)=1,
\]

alors il existe un unique premier dans la cellule. On peut donc définir sans choix supplémentaire

\[
C_3=\text{l'unique }p\in\mathbb P\text{ tel que }C_-<p\le C_+.
\]

## 2. Contrôle ON sur les quinze hauteurs E45

Pour les quinze cellules unitaires de référence :

```text
CELL_COUNT = 15
SINGLETON_CELL = 15/15
UNIQUE_PRIME_EQUALS_REFERENCE_CENTER = 15/15
CENTERS = 3,5,7,11,13,17,19,23,29,31,37,41,43,47,53
```

Ainsi, sur ce corpus, **C1–C2 + comptage d'intervalle suffit à produire un et un seul premier central**. Aucun comptage séparé utilisé comme sélecteur, midpoint, nearest-prime ou cellule à trois premiers n'est nécessaire.

## 3. Contrôle OFF miroir

Les valeurs OFF sont des contrôles radiaux contrefactuels ; elles ne sont pas déclarées zéros de zêta.

On reprend les 15 hauteurs, les 5 valeurs

\[
\beta\in\{0.10,0.25,0.40,0.45,0.49\}
\]

et le miroir \(1-\beta\), soit 75 paires.

À l'étage unitaire :

```text
PAIR_COUNT = 75
BOTH_MEMBER_AND_MIRROR_SINGLETON_SAME_REFERENCE_PRIME = 73/75
INDIVIDUAL_OFF_CELLS_SINGLETON_SAME_REFERENCE_PRIME = 148/150
```

Les deux exceptions se trouvent à la hauteur de Z3 pour les miroirs \(\beta=0.90\) et \(\beta=0.75\) : leur borne droite est respectivement environ 0.002844 et 0.001168 sous le premier 7.

Cependant, au **premier étage commun où le même axe/premier de référence est capturé par les deux cellules** :

```text
COMMON_STAGE_1 = 73/75
COMMON_STAGE_2 = 2/75
BOTH_CELLS_EXACTLY_SINGLETON_SAME_REFERENCE_PRIME = 75/75
CONTACT_CELLS_DISTINCT = 75/75
```

Donc le phénomène observé est :

\[
\boxed{
T_A=T_B,
\quad \beta_A\ne\beta_B,
\quad \mathcal C_A\ne\mathcal C_B,
\quad P_A=P_B.
}
\]

La cellule membre et la cellule miroir restent distinctes, mais leur image première centrale locale est la même dans les 75 contrôles au premier étage commun de capture.

## 4. Conséquence d'unicité

Il faut distinguer deux propriétés.

### Fonctionnalité

\[
\forall\rho,\ \exists!p,\ P(\rho)=p.
\]

C'est « un zéro donne un seul premier ».

La cellule singleton fournit exactement cette propriété **lorsque le théorème singleton est disponible pour la vraie cellule**.

### Injectivité / inverse gauche membre-sensible

\[
P(\rho_1)=P(\rho_2)\Longrightarrow\rho_1=\rho_2.
\]

Équivalent utile : il existe un inverse membre-sensible \(Inv\) sur l'image tel que

\[
Inv(P(\rho))=\rho.
\]

Cette deuxième propriété est plus forte que la fonctionnalité et ne découle pas du seul fait que chaque cellule contient un unique premier.

## 5. Deuxième route de contradiction OFF

Si la stratégie démontre simultanément :

1. la cellule vraie de chaque zéro produit un unique premier central \(P(\rho)\) ;
2. un passage miroir de même hauteur conserve le même événement premier central ;
3. cet événement premier possède un antécédent membre-sensible unique,

alors OFF est impossible.

En effet, pour

\[
\rho=\beta+iT,
\qquad
\rho^\star=(1-\beta)+iT,
\]

OFF donne \(\rho\ne\rho^\star\). Si la même hauteur donne le même événement central,

\[
P(\rho)=P(\rho^\star)=p,
\]

puis l'inverse gauche donne

\[
\rho=Inv(p)=\rho^\star,
\]

contradiction. Donc

\[
\beta=\frac12.
\]

Cette route ne passe pas par « deux zéros consécutifs donnent deux premiers consécutifs ». Elle est une **route d'unicité/collision** distincte.

## 6. Limite scientifique du contrôle

Le contrôle fini ne transforme pas automatiquement les trois propriétés ci-dessus en théorèmes universels. En particulier :

- la cellule singleton est confirmée 15/15 pour les cellules de référence ;
- les collisions OFF sur le même premier sont confirmées 75/75 au premier étage commun de capture ;
- la paire complète de contacts reste injective vers \((T,\beta)\), mais **la valeur du premier seule** n'est pas, par cette seule observation, un inverse de la paire de contacts.

Le théorème mathématique à isoler pour cette seconde route est donc exactement :

\[
\boxed{
\text{un même événement premier canonique ne peut avoir deux antécédents zéro distincts dans la correspondance membre-sensible.}
}
\]

C'est la forme opérationnelle de l'injectivité / inverse gauche nécessaire à la contradiction de collision.
