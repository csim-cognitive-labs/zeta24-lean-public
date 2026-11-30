# E128 — position de M dans les cellules de e et de l (299 passages ON)

- Δk=k_l−k_e : {1: 15, 2: 65, 3: 91, 4: 60, 5: 48, 6: 16, 7: 4}
- u_e : min 0.0005 méd 0.4674 max 0.9993 ; u_l : min 0.0024 méd 0.4743 max 0.9951
- Δu=u_l−u_e : <0 sur 141, >0 sur 158, min -0.974 méd 0.0160 max 0.965  ⇒ AUCUN signe imposé : la position relative n'est pas une loi.
- Δx=x_l(M)−x_e(M) (avance de phase continue) : min 0.9963 méd 3.2797 max 6.7946 ; Δx>0 partout : True

## Horizontal (T_l=T_e, β_e<β_l) : Δx=(φ_e−φ_l)/π
- Δx>0 sur 24/24 cas horizontaux ; plus petit Δx = 3.183e-08 (φ décroît avec β).

## Lecture
- Δx>0 dans les DEUX branches (vertical ET horizontal) : l'avance de phase en M ne détecte pas le mouvement. Elle est réfutée comme loi sensible à β.
- β n'entre dans la phase que par φ=arctan(T/β), effet O(Δβ/T) sans le facteur log M ; l'énergie A=M^β/‖ρ‖ est le seul champ local où Δβ est multiplié par log M — c'est pourquoi le raccord seul détecte le mouvement.
- Aucune identité locale des champs du raccord ne peut donc imposer T_l>T_e : ils sont tous réalisés au même T (towerRaccord_reverses_of_sameHeight). L'information doit être non locale.
