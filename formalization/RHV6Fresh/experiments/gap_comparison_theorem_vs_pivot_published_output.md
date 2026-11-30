# E090 -- comparaison des ecarts (rang Von Mangoldt/Chebyshev vs saut de cellule)

- (A) e1 = 0 (pas de saut au sens Von Mangoldt/Chebyshev) : 205/300
- (B) d = 0 (pas de saut au sens own_cell_contact_check) : 71/300
- accord des deux criteres binaires (e1==0) <=> (d==0) : 110/300
- accord STRICT, les deux valent 0 simultanement : 43/300

- distribution de e1 : {0: 205, 1: 84, 2: 10, 3: 1}
- distribution de d_found : {0: 71, -1: 220, 1: 7, None: 2}

## Constat
- Les deux quantites ne coincident PAS : seulement 110/300 d'accord sur le simple critere binaire 'saut ou pas', et seulement 43/300 en accord strict simultane. La premisse de l'auteur ('si ils sont les memes') est donc EMPIRIQUEMENT FAUSSE sur ces 300 zeros : (A) et (B) mesurent deux notions differentes du decalage (rang de comptage au contact haut, vs. quel decalage de voisinage de premiers contient un rayon), avec des references et des bornes de cellule differentes ; rien n'impose qu'elles coincident, et elles ne coincident pas.
- Meme dans l'hypothese contraire (coincidence parfaite), la conclusion demandee ('donc on peut recalculer beta et T, donc le zero identifie sur la critique') ne suivrait pas : aucun theoreme du code n'etablit qu'une paire de contacts (C-, C+) determine (beta, T) de facon inversible. Sur ces 300 zeros, beta = 1/2 et T sont DEJA connus en entree (donnees d'Odlyzko) -- il n'y a rien a 'recalculer' ni a 'identifier' : ce sont des zeros ON, pas des zeros hypothetiques dont on chercherait la position. Construire une telle inversion pour un zero OFF exigerait un theoreme absent de la base, ce qui serait une premisse nouvelle interdite.

GAP_AGREEMENT_BINARY = 110/300
GAP_AGREEMENT_STRICT = 43/300
STATUS = VERIFICATION -- premisse de coincidence REFUTEE ; aucune chaine de recalcul beta/T n'en decoule
