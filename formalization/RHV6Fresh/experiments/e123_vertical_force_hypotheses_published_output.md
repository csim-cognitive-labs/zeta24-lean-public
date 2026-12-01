# E123 — hypothèses de la force verticale : F1a-F1d, F2a-F2c, F4 (300 hauteurs Odlyzko, β synthétique)

**AVERTISSEMENT (en tête).** Aucun zéro hors ligne n'existe (son existence nierait RH). Pour chacune des 300 hauteurs T de zéros publiés (ON, β=1/2), on ÉVALUE des formules à un β SYNTHÉTIQUE ∈ {0.4, 0.2, 0.05} ; le miroir z* est (1-β)+iT, à la même hauteur. Chaque mesure hors ligne est une formule évaluée, pas un zéro observé ; rien ici n'est une preuve, aucune contradiction n'en sort, `RH_FOUND` inchangé. Seule la partie F1d (β=1/2) porte sur de vrais zéros.

## F1a — résultante horizontale δ+δ* (attendu 0 exactement)
- β=0.4 : flottant 300/300 égaux à 0 exactement (|δ+δ*| max 0) ; rationnel exact : 0 (=0 : True)
- β=0.2 : flottant 0/300 égaux à 0 exactement (|δ+δ*| max 5.55e-17) ; rationnel exact : 0 (=0 : True)
- β=0.05 : flottant 0/300 égaux à 0 exactement (|δ+δ*| max 5.55e-17) ; rationnel exact : 0 (=0 : True)

## F1b — tension 2δ² (δ²+δ*²)
- β=0.4 : δ²+δ*² = 0.02 ; 2δ² = 0.02 ; écart 0 ; identique sur 300/300 hauteurs (indépendant de T) ; >0 : True
- β=0.2 : δ²+δ*² = 0.18 ; 2δ² = 0.18 ; écart 2.8e-17 ; identique sur 300/300 hauteurs (indépendant de T) ; >0 : True
- β=0.05 : δ²+δ*² = 0.405 ; 2δ² = 0.405 ; écart 5.6e-17 ; identique sur 300/300 hauteurs (indépendant de T) ; >0 : True
- ON (β=1/2) : δ=0, 2δ²=0.

## F1c — V(z,z*) = ½ log(((1-β)²+T²)/(β²+T²)) ; rapport V/(1-2β) vs log 2
- β=0.4 : V>0 : 300/300 (min 3.40601e-07, max 0.000499874) ; V/(1-2β) : min 1.703e-06, max 0.00249937 ; V/(1-2β)<log 2 : 300/300, marge min log2-V/Δβ = 0.690648
- β=0.2 : V>0 : 300/300 (min 1.0218e-06, max 0.00149902) ; V/(1-2β) : min 1.703e-06, max 0.00249837 ; V/(1-2β)<log 2 : 300/300, marge min log2-V/Δβ = 0.690649
- β=0.05 : V>0 : 300/300 (min 1.5327e-06, max 0.00224727) ; V/(1-2β) : min 1.703e-06, max 0.00249697 ; V/(1-2β)<log 2 : 300/300, marge min log2-V/Δβ = 0.690650
- β=1/2 : V = 0.0 (=0 exactement : True) ; V=0 ⟺ β=1/2.

## F1d — passages ON consécutifs (β=1/2, vrais zéros) : H=0, V>0, poussée ‖zt_l q‖<‖zt_e q‖
- H = (β_l-β_e)·log q = 0 pour tout q : 299/299 (β_l=β_e=1/2)
- V = log(‖ρ_l‖/‖ρ_e‖) > 0 : 299/299 (min 0.000773883, max 0.396594)
- ‖zt_l q‖<‖zt_e q‖ à q=2 : 299/299
- ‖zt_l q‖<‖zt_e q‖ à q=Occ(e) : 299/299
- ‖zt_l q‖<‖zt_e q‖ à q=p_min(e) : 299/299
- ‖zt_l q‖<‖zt_e q‖ à q=p_min(l) : 299/299

## F2a — injectivité (phase, ‖ρ‖) : 300 ON + 300 z synthétiques + 300 miroirs z*
- β=0.4 : paires (phase,norme) distinctes : 900/900 ; ρ reconstruit depuis (phase,norme), erreur max 1.14e-13 ; séparation minimale (φ, ‖ρ‖ relatif) 1.846e-04
- β=0.2 : paires (phase,norme) distinctes : 900/900 ; ρ reconstruit depuis (phase,norme), erreur max 1.14e-13 ; séparation minimale (φ, ‖ρ‖ relatif) 5.537e-04
- β=0.05 : paires (phase,norme) distinctes : 900/900 ; ρ reconstruit depuis (phase,norme), erreur max 1.14e-13 ; séparation minimale (φ, ‖ρ‖ relatif) 7.742e-04

## F2b — entrelacement : C_k(z*) ∈ ]C_{k-1}(z), C_k(z)[ pour k=pivot-3..pivot+3
- β=0.4 : contacts de z* strictement dans une cellule de z : 2100/2100 (7 contacts × 300 hauteurs) ; au pivot k : 300/300 ; position relative dans la cellule : min 0.995502, max 0.999883
- β=0.2 : contacts de z* strictement dans une cellule de z : 2100/2100 (7 contacts × 300 hauteurs) ; au pivot k : 300/300 ; position relative dans la cellule : min 0.986507, max 0.999648
- β=0.05 : contacts de z* strictement dans une cellule de z : 2100/2100 (7 contacts × 300 hauteurs) ; au pivot k : 300/300 ; position relative dans la cellule : min 0.979764, max 0.999471

Même test, deux ON consécutifs de hauteurs différentes (β=1/2, vrais zéros) : nombre de contacts de l dans chaque cellule ]C_{k'}(e), C_{k'+1}(e)] de e, k'=pivot(e)-3..pivot(e)+2 (6 cellules) :
- répartition (contacts de l par cellule de e) : 1 contact(s) : 1769/1794, 2 contact(s) : 25/1794
- passages où les 6 cellules autour du pivot ont exactement 1 contact de l : 276/299
- Un zéro ON voisin insère donc lui aussi ses contacts DANS les cellules de e (1 ou 2 par cellule ici) : l'insertion est universelle, pas une signature OFF.

## F2c — p_min(z*) ≠ p_min(z) (rang suivant) ; cellule de la Tour de z où tombe p_min(z*)
- p_min(z*)=p_{j+1} ≠ p_min(z)=p_j : 300/300 (indépendant de β ; Occ(z*)=p_min(z) (rang j+1 : Occ=p_j) : 300/300 par le modèle de rang)
- β=0.4 : p_min(z*) dans la MÊME cellule de la Tour de z que p_min(z) : 95/300 ; cellule différente : 205/300 ; écart de pivot {0: 95, 1: 149, 2: 44, 3: 11, 4: 1}
- β=0.2 : p_min(z*) dans la MÊME cellule de la Tour de z que p_min(z) : 95/300 ; cellule différente : 205/300 ; écart de pivot {0: 95, 1: 149, 2: 44, 3: 11, 4: 1}
- β=0.05 : p_min(z*) dans la MÊME cellule de la Tour de z que p_min(z) : 95/300 ; cellule différente : 205/300 ; écart de pivot {0: 95, 1: 149, 2: 44, 3: 11, 4: 1}
- Deux zéros ↔ deux pointeurs premiers distincts (injectivité), mais leurs primes peuvent partager une cellule de la Tour de z : l'exclusion vit dans le pointeur, pas dans la géométrie des cellules.

## F4 — H(z,z*,q) = (1-2β)·log q > V(z,z*) aux premiers q = 2, Occ, p_min
- β=0.4 : q=2 : 300/300 (H-V min 0.13813, max 0.138629) ; q=Occ : 300/300 (H-V min 0.13813, max 1.51888) ; q=p_min : 300/300 (H-V min 0.219223, max 1.51948) ; seuil exp(V/Δβ) : min 1, max 1.0025 (<2 : 300/300)
- β=0.2 : q=2 : 300/300 (H-V min 0.414389, max 0.415887) ; q=Occ : 300/300 (H-V min 0.414389, max 4.55663) ; q=p_min : 300/300 (H-V min 0.657668, max 4.55844) ; seuil exp(V/Δβ) : min 1, max 1.0025 (<2 : 300/300)
- β=0.05 : q=2 : 300/300 (H-V min 0.621585, max 0.623831) ; q=Occ : 300/300 (H-V min 0.621585, max 6.83494) ; q=p_min : 300/300 (H-V min 0.986504, max 6.83766) ; seuil exp(V/Δβ) : min 1, max 1.0025 (<2 : 300/300)

## Lecture (verdicts sur les définitions ; PAS des preuves)
Rappel : β synthétique, aucun zéro OFF observé ; un verdict « VRAI partout » ci-dessous signifie « vrai pour la formule évaluée sur les 300 hauteurs », pas « vrai d'un zéro hors ligne ».
- **F1a** (résultante δ+δ*=0) : VRAIE partout (identité algébrique, tous β). NON-signature : ON et OFF donnent 0, elle ne sépare rien.
- **F1b** (tension 2δ²) : VRAIE partout (identité) ; nulle ⟺ β=1/2. Distingue la ligne mais est une fonction de β seul, indépendante de T et de toute Tour : ce n'est pas un test sur un zéro observé.
- **F1c** (V(z,z*)>0 hors ligne, =0 sur la ligne ; V/Δβ<log 2) : VRAIE partout sur les 300 hauteurs ; V/Δβ ≈ 1/(2‖ρ‖²) très inférieur à log 2. Signature ON/OFF au sens de la formule seulement (V=0 ⟺ β=1/2), petite hors ligne.
- **F1d** (passages ON : H=0, V>0, poussée verticale) : VRAIE sur les 299 passages réels ; c'est le trait ON, pas une preuve pour tout passage.
- **F2a** (injectivité polaire) : VRAIE partout (900/900 paires distinctes, ρ reconstruit). NON-signature : vraie pour ON et OFF.
- **F2b** (aucun contact d'un autre zéro dans une cellule) : FAUSSE (RÉFUTÉE) : entrelacement strict partout ; les ON voisins insèrent aussi leurs contacts. NON-signature OFF : l'insertion est universelle.
- **F2c** (p_min(z*)≠p_min(z)) : VRAIE 300/300 sous le modèle de rang (injectivité du pointeur) ; la cellule de la Tour de z n'est en revanche PAS un discriminant (mêmes/différentes cellules, voir les comptes). NON-signature ON/OFF : le modèle de rang est indépendant de β.
- **F4** (H>V aux premiers q≥2) : VRAIE partout (seuil exp(V/Δβ) ≈ 1+O(1/T²) < 2). Ceci décrit le miroir OFF de même hauteur ; cela ne dit rien d'un passage entre zéros de hauteurs différentes.
- **Bilan** : seules F1b/F1c sont des signatures ON/OFF, et elles ne dépendent que de β (formule) ; F1a, F2a, F2c, F4 sont vraies des deux côtés ou par construction ; F2b est fausse. Le calcul confirme le plan (F1∧F2∧F3 n'impliquent pas la force verticale ; la force verticale sur tout passage ⟺ RH, compilé) sans aucune prémisse nouvelle. Ce ne sont pas des preuves ; `RH_FOUND` inchangé.
