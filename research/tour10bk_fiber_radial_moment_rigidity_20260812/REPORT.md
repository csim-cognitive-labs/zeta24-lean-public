# E038 / Tour 10BK — rigidité radiale des fibres de hauteur

## Statut

EXPERIMENT_ONLY=true ; LEAN_PREMISE=false ; RH_CLAIM=false.

## Objet exact candidat

Pour une fibre de hauteur gamma, de membres rho_i=beta_i+i gamma et multiplicités m_i:

A_gamma(a) = sum_i m_i exp((beta_i-1/2)a).

La symétrie réfléchie rend A paire. La densité donne A(0)=M_gamma.

Pour un premier p>1:

H2_gamma(p) = M_gamma A_gamma(2 log p) - A_gamma(log p)^2
            = sum_{i<j} m_i m_j (p^(beta_i-1/2)-p^(beta_j-1/2))^2 >= 0.

Ainsi H2 ne possède aucun terme croisé de signe indéterminé. Il vaut zéro si et seulement
si la fibre ne possède qu'une seule partie réelle distincte; avec la symétrie beta<->1-beta,
cette partie réelle unique est nécessairement 1/2.

Les Hankel supérieurs reconstruisent le nombre de parties réelles distinctes.

## Stress numérique

- cas ON simple, multiplicités 2 et 5;
- paires réfléchies .4/.6 et .25/.75;
- paire OFF + multiplicité critique;
- deux paires réfléchies;
- p in [2, 3, 5, 7, 11].

Résidu max H2 - somme de carrés = 3.795e-80
Max |H2| fibres purement critiques   = 0.000e+00
Min |H2| fibres hors ligne testées   = 1.925e-02
Mismatches rang Hankel enveloppe Perron / nombre de beta distincts = 0/84

## Densité + géométrie du signal

Avec tau=theta(gamma)/pi=q+r, e=q-(k-2), et c=-1/(rho(rho+1)), définir
phi=arg c et la phase corrigée locale cos(pi r + phi).

Discovery 1..1000:
- e=+1 mais signal corrigé <=0 : 0
- e=-1 mais signal corrigé >=0 : 0

Holdout 1001..2000:
- e=+1 mais signal corrigé <=0 : 0
- e=-1 mais signal corrigé >=0 : 0

Ce raccord signal-densité est exact sur le périmètre mais n'est pas promu universellement.

## Verrou

La rigidité positive de fibre est maintenant un objet beaucoup plus fort que (Delta q,Delta r):
elle mesure directement la dimension horizontale d'une fibre, conserve la multiplicité et
est sans cancellation.

Le verrou restant est strictement prime-side:
dériver de l'histoire première une identité imposant H2_gamma(p)=0 (ou la constance de A_gamma)
pour chaque fibre, sans supposer la ligne critique. Cette identité n'est PAS encore prouvée.
