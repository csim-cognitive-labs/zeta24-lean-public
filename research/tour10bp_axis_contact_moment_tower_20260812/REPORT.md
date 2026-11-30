# E043 / Tour 10BP — contact avec l'axe et tour des moments

Après l'opérateur de dés-lissage E040, normalisation par exp(-u/2) et démultiplexage de la
hauteur gamma, une fibre est A_gamma(u)=sum m exp(delta u), delta=beta-1/2.

La réflexion delta<->-delta impose:
- A(0)=M : l'ordonnée de contact est seulement la masse/densité;
- A'(0)=0 : la tangente est horizontale pour ON comme OFF;
- tous les moments impairs sont nuls;
- A''(0)=sum m delta^2 : première information horizontale, strictement positive OFF;
- plus généralement A^(2j)(0)=sum m delta^(2j).

Donc une fibre ON a contact plat d'ordre infini (A est constante). Une fibre OFF réfléchie
quitte exactement l'axe à l'ordre quadratique:
A(u)-M = (A''(0)/2)u^2 + O(u^4).

Cette expérience répond à la question géométrique: ni la hauteur du contact ni son angle ne
peuvent détecter l'intrus; la courbure est le premier invariant indestructible.
