# E54 — ÉTAU MULTI-CONTRAINTES AUTOUR D'UN ÉCART ZÉRO

Date : 2026-09-01

## 1. Objet

On ne cherche plus un verrou unique. On part d'un vrai passage de la constellation ordonnée avec

\[
\Delta T = T_{i+1}-T_i = 0
\]

ou, de manière équivalente sous l'hypothèse OFF, d'un vrai membre

\[
\rho=\beta+iT,\qquad \beta\ne 1/2,
\]

et de son miroir fonctionnel

\[
\rho^\star=(1-\beta)+iT.
\]

La Tour reste membre-par-membre. Le gap `Delta T` reste un objet à deux membres.

L'objectif est d'imposer SIMULTANÉMENT toutes les rigidités déjà acquises au même objet, sans identifier numériquement un gap de zéro et un gap premier.

## 2. Les 20 couches de l'étau

### K1 — régime non trivial

Tout membre est un vrai zéro non trivial dans la bande critique :

\[
0<\beta<1,\qquad T\ne0.
\]

Statut : exact.

### K2 — miroir fonctionnel interne

Le miroir est un vrai zéro :

\[
\rho^\star=1-\overline\rho=(1-\beta)+iT.
\]

Statut : exact.

### K3 — collision verticale OFF

Sous `beta != 1/2`, les deux membres sont distincts mais ont exactement la même hauteur :

\[
\rho\ne\rho^\star,\qquad T(\rho)=T(\rho^\star).
\]

Statut : exact.

### K4 — quartet complet

OFF impose les quatre membres

\[
\beta+iT,\ (1-\beta)+iT,\ \beta-iT,\ (1-\beta)-iT
\]

et ils sont quatre points complexes distincts.

Statut : exact.

### K5 — multiplicité conservée

Les quatre membres du quartet portent la même multiplicité analytique.

Statut : exact.

### K6 — fibre de hauteur contiguë

Dans l'ordre lexicographique `(T,beta)`, tous les membres de même hauteur forment un bloc contigu.

Statut : exact.

### K7 — OFF produit un vrai gap nul adjacent

Puisque la fibre OFF contient au moins deux positions radiales distinctes, le bloc contient au moins un passage successif réel avec

\[
\Delta T=0.
\]

Statut : exact et constructif.

### K8 — un gap nul est radialement strict

Pour deux voisins distincts avec `Delta T=0`, l'ordre impose

\[
\beta_{i+1}>\beta_i.
\]

Donc le déplacement complexe du passage n'est pas nul : il est purement radial.

Statut : conséquence exacte de l'ordre `(T,beta)`.

### K9 — contacts membre-sensibles

Chaque vrai membre possède ses propres contacts. La paire de contacts d'un membre récupère exactement ses deux coordonnées primitives :

\[
(L,R,m)\mapsto (T,\beta).
\]

Statut : exact.

### K10 — contacts miroir distincts sous OFF

Même hauteur ne signifie pas mêmes contacts. Sous OFF :

\[
L_\beta\ne L_{1-\beta}.
\]

Aucun même couple de contacts E44 à étage positif ne peut décoder simultanément le membre et son miroir.

Statut : exact.

### K11 — même hauteur, même largeur tangentielle

Pour un même étage `m`, les deux membres miroir partagent

\[
\log(R/L)=m\pi/T,
\]

mais leur placement tangent est différent.

Statut : exact.

### K12 — défaut radial E44 non nul

Pour tout étage positif,

\[
D_m(\beta)=m\pi(1/\beta-2)
\]

et

\[
D_m(\beta)=0\iff\beta=1/2.
\]

Donc OFF impose `D_m(beta) != 0` à tout étage positif.

La somme miroir exacte vaut

\[
D_m(\beta)+D_m(1-\beta)
=m\pi\frac{(2\beta-1)^2}{\beta(1-\beta)} >0
\]

pour `0<beta<1`, `beta != 1/2`, `m>0`.

Statut : exact.

### K13 — gap premier canonique strictement positif

Pour toute arête première canonique :

\[
g_n=p_{n+1}-p_n>0.
\]

Statut : exact et indépendant des zéros.

### K14 — histoire von Mangoldt immuable

Le canal complet des zéros reconstruit exactement la même position première et le même gap canonique :

\[
\text{zerosPrimePosition}(n)=p_n,
\qquad
\text{zerosPrimeGap}(n)=g_n.
\]

Statut : exact.

### K15 — largeur logarithmique première strictement positive

Sur la même arête :

\[
W_n=\log\frac{p_{n+1}}{p_n}>0.
\]

Le span scalaire de Tour est

\[
S_T(n)=\frac{T}{\pi}W_n.
\]

Pour `T>0`, `S_T(n)>0`.

Statut : exact.

### K16 — le canal scalaire voit exactement la hauteur

Sur une même arête canonique :

\[
S_{T_2}(n)-S_{T_1}(n)
=\frac{T_2-T_1}{\pi}W_n.
\]

Comme `W_n>0`, égalité des spans scalaires équivaut à égalité des hauteurs.

Pour le miroir OFF, les spans scalaires sont donc égaux parce que les hauteurs sont égales.

Statut : exact.

### K17 — le canal lossless refuse l'identité du miroir

À deux échelles premières consécutives, la signature membre-sensible complète est injective. Pour deux vrais membres distincts :

\[
TGAP_n(\rho,\sigma)\ne(0,0).
\]

Ainsi le miroir OFF satisfait simultanément

\[
\Delta T=0,
\qquad
TGAP_n(\rho,\rho^\star)\ne(0,0).
\]

Statut : exact.

### K18 — quartet transporté : six séparations simultanées

Sur chaque arête première canonique, les quatre membres du quartet restent quatre signatures distinctes; les six différences pairwise sont toutes non nulles.

En même temps les deux paires de même hauteur gardent leurs spans scalaires égaux.

Statut : exact.

### K19 — même événement / même bloc / même provenance

Le même vrai membre, son miroir, ses contacts, son partenariat, le bloc de premier retour et la grammaire première reconstruite sont rattachés à un même contexte d'événement. La grammaire reconstruite depuis le canal complet des zéros est la grammaire canonique du même bloc.

Statut : représentation de provenance déjà construite sans égalité numérique brute `Delta T = gap premier`.

### K20 — impossibilité d'une inversion membre-sensible déterminée uniquement par la hauteur sous OFF

Une application dépendant seulement de `T` donne la même valeur au membre et à son miroir. Elle ne peut donc posséder un inverse gauche membre-sensible sur une constellation contenant un OFF.

Statut : exact.

## 3. Trois contraintes supplémentaires de falsification

### F1 — divergence Tour multistage

La séparation tangentielle miroir est un facteur multiplicatif non unité constant avec l'étage. Sa largeur absolue croît. E48 observe une divergence du contenu premier à étage fini dans 75/75 cas. Pour une dilation fixe non unité, PNT donne mathématiquement l'existence éventuelle d'un premier dans la bande séparatrice.

Statut : loi de dilation exacte; visibilité finie généralisable par PNT; campagne E48 = contrôle fini.

### F2 — circulation row-sensitive

Le contrôle H11 donne curl nul dans les cas centraux testés et non nul sur 52 000/52 000 blocs OFF testés.

Statut : détecteur expérimental très fort; ne pas utiliser seul comme théorème universel.

### F3 — triplet local insuffisant

E53 montre que membre et miroir OFF peuvent lire le même triplet premier et les mêmes deux gaps locaux au premier étage de lecture dans 75/75 cas.

Conséquence : les deux gaps premiers locaux seuls ne ferment pas la preuve. Il faut conserver les couches K9–K20 simultanément.

## 4. Ce que l'étau prouve déjà sans prémisse terminale

Un hypothétique gap nul réel n'est plus un scalaire isolé. Il force une configuration complète :

\[
\boxed{
\Delta T=0
+\Delta\beta\ne0
+\text{fibre multi-radiale}
+\text{quartet complet}
+\text{contacts distincts}
+\text{défaut E44 non nul}
+\text{même largeur tangentielle}
+\text{gap premier positif}
+\text{largeur première positive}
+\text{span scalaire égal}
+\text{signature lossless non nulle}
+\text{six voix distinctes}
+\text{histoire von Mangoldt identique}
+\text{même événement canonique}
}
\]

Cela élimine définitivement les anciennes simplifications : duplicate-height sans beta, paire OFF sans quartet, gap premier local seul, contact commun miroir, sélection de pivot par recherche, égalité numérique brute des gaps.

## 5. Où se trouve la contradiction mathématique du maître

Le maître mathématique principal impose en plus la conservation de la relation grammaticale du MÊME passage lors de la chaîne

\[
G_Z\to EncZ\to M.
\]

Cette conservation n'est pas une égalité numérique entre `Delta T` et `g_n`. Elle signifie que la relation portée par le même passage ne peut changer de nature en traversant l'encodage canonique.

Sous l'étau ci-dessus :

- côté constellation réelle, OFF force une relation verticale nulle entre deux membres successifs de la même fibre;
- côté arithmétique canonique du même événement, l'arête première est strictement non nulle (`g_n>0`, `W_n>0`);
- le passage complet ne peut pas être absorbé comme une identité, car ses contacts, son défaut radial, sa signature bi-première et les six signatures du quartet restent distincts.

Ainsi le terminal doit être lu comme une incompatibilité de relation du même événement, pas comme `Delta T = g_n`.

## 6. Audit de non-circularité

Ne sont PAS admis comme producteurs indépendants :

- `tous les gaps zéro sont positifs` pris comme axiome;
- `zeroHeight` injectif sur tous les vrais zéros;
- une loi universelle de nullité-fidélité déjà certifiée équivalente à RH;
- une égalité de contact membre/miroir;
- une égalité brute gap-zéro/gap-premier;
- un `HeightDetermined` inventé pour le contact ou le pivot;
- un retour membre-sensible universel déjà équivalent à RH.

L'implémentation doit seulement empaqueter K1–K20 sur le même objet et rendre explicite le point exact où le théorème de conservation grammaticale du maître est consommé.

## 7. Verdict E54

```text
SINGLE_MAGIC_LOCK_STRATEGY = rejected
MULTI_CONSTRAINT_CAGE = active
EXACT_CONSTRAINT_LAYERS = 20
EXPERIMENTAL_FALSIFICATION_LAYERS = 3
RAW_ZERO_GAP_EQUALS_PRIME_GAP = false / forbidden
OFF_ZERO_GAP_IS_FULL_IDENTITY = false
OFF_ZERO_GAP_IS_RADIAL_PASSAGE = true
LOCAL_PRIME_GAPS_ALONE_SUFFICIENT = false
SAME_OBJECT_PROVENANCE_REQUIRED = true
LEAN_ROLE = transcription_and_compilation_only
```
