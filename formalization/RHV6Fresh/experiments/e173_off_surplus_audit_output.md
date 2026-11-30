# E173 : audit de E118, E163b, E172 ; depassement, somme collective, lien avec les premiers

Sortie de `e173_off_surplus_audit.py`. BRUT = x^rho/rho (Tour) ; LISSE = -m x^rho/(rho(rho+1)) (reste lisse, budget collectif).
Toute configuration OFF est hypothetique. Chaque ligne CONTROLE est une assertion executee.

## 1. E118 : reproduction, objet de chaque courbe, signe aux contacts

Objet de E118 : terme BRUT, non normalise, contribution INDIVIDUELLE, evalue aux contacts PROPRES de chaque Tour
(abscisses differentes pour les deux courbes). phi = arg(b+iT) ; C_k = exp((phi+k pi)/T) ; A(k) = C_k^b/|b+iT|.

- CONTROLE E118 A_0.5(0) : PASS ; T = 14,134725 : 0.074649949 (attendu 0.074649949) ; T = 14.134725142 (publie, celui de E118) : 0.074649948
- CONTROLE E118 A_0.5(9) : PASS ; T = 14,134725 : 0.202954660 (attendu 0.202954660) ; T = 14.134725142 (publie, celui de E118) : 0.202954656
- CONTROLE E118 A_0.6(0) : PASS ; T = 14,134725 : 0.075421923 (attendu 0.075421923) ; T = 14.134725142 (publie, celui de E118) : 0.075421922
- CONTROLE E118 A_0.6(9) : PASS ; T = 14,134725 : 0.250461521 (attendu 0.250461521) ; T = 14.134725142 (publie, celui de E118) : 0.250461516
- CONTROLE E118 signe au contact propre Re F(C_k) = (-1)^k A(k), Im = 0 : PASS ; k = 0..20, b = 0,5 et 0,6 : ecart relatif max Re 3.2e-16, Im 1.4e-14 (compile : zeroTerm_re_at_contact)

Constats sur E118 (corrections consignees ici, le script E118 n'est pas modifie) :
- le rapport d'amplitude a l'etage k compare deux abscisses DIFFERENTES (C_k(0,6) < C_k(0,5)) : a k = 0, 1,1142 contre 1,1147 ;
  a abscisse COMMUNE le rapport est |rho_e|/|rho_l| x^0,1, egal a 1 en x* = 1.002752 ; l'amplitude OFF depasse pour tout x > x*,
  donc a tout etage k >= 0 (le texte de E118 dit « k >= 1 » : le rapport a k = 0 vaut 1,010341 > 1, il depasse deja).
- CONTROLE E118 surplus SIGNE alterne (abscisses communes = contacts de la reference ON) : PASS ; Re F_0,6 - Re F_0,5 aux contacts ON k = 0..12 : +0.0008, -0.0028, +0.0053, -0.0084, +0.0122, -0.0168, ...
- le surplus d'AMPLITUDE est positif et croissant ; le surplus SIGNE alterne de signe a chaque contact : la grandeur tracee
  « energie signee » est Re(x^rho/rho), elle n'est pas une energie positive ; aucun theoreme du depot ne la nomme ainsi.

## 2. E163b : demi-somme de la paire, denominateurs exacts contre cosh

Objet de E163b : terme BRUT ramene a sqrt(x) et multiplie par |rho_ON(T_n)| (normalisation propre a chaque hauteur) ou |rho_1| (commune) ;
courbes individuelles et demi-somme de la paire ; abscisse commune u = log x in [0, 4].
Demi-somme exacte : |rho_0| e^{iTu} (e^{du}/rho_+ + e^{-du}/rho_-)/2. La formule cosh(du) est exacte pour (e^{du}+e^{-du})/2 seul.
Identite exacte (compilee : mirror_pair_normSq) : |F_+ + F_-|^2 = |F_+|^2 + |F_-|^2 + 2 x Re(1/(rho(1-rho))), terme croise > 0.

| T_n | d | max ||demi-somme| - cosh(du)| sur u in [0,4] | meme ecart relatif | ecart a u = 0 | tolerance de E163b |
|---|---|---|---|---|---|
| 14.134725 | 0.1 | 1.53e-04 | 1.41e-04 | 4.99e-05 | 2e-3 |
| 14.134725 | 0.05 | 3.76e-05 | 3.69e-05 | 1.25e-05 | 2e-3 |
| 14.134725 | 0.3 | 1.66e-03 | 9.17e-04 | 4.49e-04 | 2e-3 |
| 21.022040 | 0.1 | 6.91e-05 | 6.39e-05 | 2.26e-05 | 2e-3 |
| 21.022040 | 0.05 | 1.70e-05 | 1.67e-05 | 5.65e-06 | 2e-3 |
| 21.022040 | 0.3 | 7.52e-04 | 4.15e-04 | 2.03e-04 | 2e-3 |
| 25.010858 | 0.1 | 4.88e-05 | 4.52e-05 | 1.60e-05 | 2e-3 |
| 25.010858 | 0.05 | 1.20e-05 | 1.18e-05 | 3.99e-06 | 2e-3 |
| 25.010858 | 0.3 | 5.31e-04 | 2.94e-04 | 1.44e-04 | 2e-3 |
- CONTROLE E163b identite exacte du carre de la paire : PASS ; ecart relatif max 1.0e-15 ; terme croise > 0 ; |paire| > |chaque membre| en tout point
- CONTROLE E163b ecart a cosh reproduit (d = 0,1) : PASS ; T_1 : 1.5e-04, T_2 : 6.9e-05, T_3 : 4.9e-05 (E163b : 1,5e-04 ; 6,9e-05 ; 4,9e-05)

Constat : E163b ne REMPLACE pas la paire ponderee par cosh ; il calcule la demi-somme avec 1/rho_+ et 1/rho_- et mesure l'ecart a cosh
(tolerance 2e-3). L'ecart vient des seuls denominateurs ; il est non nul des u = 0 et d'ordre d/T^2. La legende « ce que lit le cote
arithmetique » designe la paire BRUTE isolee ; le cote arithmetique lit la somme sur tous les zeros, et le budget du depot porte sur le terme LISSE.

## 3. E172 : indexation du premier partage, avant / apres

Convention Lean : nZeroSourceIndex z = nombre de membres superieurs qui precedent z (0 pour le premier) ; occurrence z = Nat.nth Prime (index) ;
expectedMinimumPrime z = Nat.nth Prime (index + 1) ; Nat.nth Prime 0 = 2. Avec n = indice global 1-based (index = n - 1) et PRIMES 0-based :
Occ(n) = PRIMES[n-1], p_min(n) = PRIMES[n] ; premier partage du passage n -> n+1 = p_min(n) = Occ(n+1) = PRIMES[n].
- CONTROLE index PRIMES[0] = 2 = Nat.nth Prime 0 : PASS
- CONTROLE index premier partage p_min(n) = Occ(n+1) = PRIMES[n] : PASS ; passage quittant le zero n : PRIMES[n] ; l'acces PRIMES[n-1] est Occ(n), le premier du raccord PRECEDENT
- CONTROLE index E172 actuel : trois acces PRIMES[n], PRIMES[j0 + i], PRIMES[j0 + i] ; aucun PRIMES[n - 1] ni PRIMES[j0 + i - 1] : PASS

Passage 3 -> 4 du monde OFF (premier bas (b, T3) vers second (1-b, T3), depart d'indice global n = j0+2), rapport M^{1-2b} |rho_b|/|rho_{1-b}| :

| b | mediane AVANT (M = PRIMES[n-1] = Occ du depart) | mediane APRES (M = PRIMES[n] = premier partage) | sortie E172 corrigee |
|---|---|---|---|
| 0.45 | 1.7292 | 1.7306 | 1.7306 |
| 0.4 | 2.9900 | 2.9950 | 2.9950 |
| 0.2 | 26.7321 | 26.8661 | 26.8661 |
- CONTROLE E172 avant / apres reproduits : PASS ; AVANT = 1,7292 ; 2,9900 ; 26,7321 (commit 1170a73e) ; APRES = 1,7306 ; 2,9950 ; 26,8661 (commit 972d63d1)

Constat : la correction de rang change les valeurs de moins de 1 % et aucun cote de 1. Dans le monde OFF de E172 la paire occupe les positions 3 et 4
(elle remplace deux zeros reels) : les rangs des zeros suivants sont inchanges. Les mondes P et S remplacent a des hauteurs differentes (T3, T4) ;
la comparaison a meme hauteur est S3 contre P (deja dans E172) et la section 4 ci-dessous.

## 4. Depassement a abscisse commune (BRUT ; mesures fonctions de (b, T) seuls, aucun poids premier lu)

Pour chaque hauteur : ON (1/2, T), membre bas (1/2 - d, T), miroir haut (1/2 + d, T), paire entiere (somme des deux, phases et denominateurs exacts).
Identite controlee : |F_b(x)|/|F_1/2(x)| = |1/2+iT|/|b+iT| x^(b-1/2). x* = abscisse d'egalite miroir haut / ON de meme hauteur.

| n | T_n | d | identite (err. rel. max, premiers <= 1000) | x* | signe de |F_haut|-|F_ON| en x*(1-1e-6), x*(1+1e-6) | premiers <= 1000 ou haut > ON | ou bas < ON | ou |paire| > |haut| |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.1347 | 0.1 | 1.6e-15 | 1.00275247 | -, + | 168/168 | 168/168 | 168/168 |
| 1 | 14.1347 | 0.3 | 7.1e-15 | 1.00325145 | -, + | 168/168 | 168/168 | 168/168 |
| 10 | 49.7738 | 0.1 | 1.6e-15 | 1.00022200 | -, + | 168/168 | 168/168 | 168/168 |
| 10 | 49.7738 | 0.3 | 7.1e-15 | 1.00026236 | -, + | 168/168 | 168/168 | 168/168 |
| 100 | 236.5242 | 0.1 | 1.8e-15 | 1.00000983 | -, + | 168/168 | 168/168 | 168/168 |
| 100 | 236.5242 | 0.3 | 6.2e-15 | 1.00001162 | -, + | 168/168 | 168/168 | 168/168 |
| 300 | 541.8474 | 0.1 | 2.4e-15 | 1.00000187 | -, + | 168/168 | 168/168 | 168/168 |
| 300 | 541.8474 | 0.3 | 8.9e-15 | 1.00000221 | -, + | 168/168 | 168/168 | 168/168 |
- CONTROLE identite d'amplitude et abscisse d'egalite (meme hauteur) : PASS ; verifiees de part et d'autre de x* pour n = 1, 10, 100, 300 et d = 0,1 ; 0,3

Aux contacts (signes) : contacts PROPRES k = 0..20 : Re F = (-1)^k A, Im F = 0 (section 1). Aux contacts de la REFERENCE ON :

| n | d | Im F_haut/|F_haut| aux contacts ON (constant) | surplus signe Re F_haut - Re F_ON, k = 1..6 | alterne |
|---|---|---|---|---|
| 1 | 0.1 | 7.06e-03 | -2.781e-03, +5.273e-03, -8.367e-03, +1.218e-02, -1.684e-02, +2.251e-02 | True |
| 1 | 0.3 | 2.12e-02 | -8.596e-03, +1.670e-02, -2.713e-02, +4.044e-02, -5.728e-02, +7.845e-02 | True |
| 100 | 0.1 | 4.23e-04 | -8.508e-06, +1.429e-05, -2.016e-05, +2.611e-05, -3.214e-05, +3.827e-05 | True |
| 100 | 0.3 | 1.27e-03 | -2.557e-05, +4.301e-05, -6.074e-05, +7.878e-05, -9.713e-05, +1.158e-04 | True |

Miroir haut du successeur (1/2 + d, T_{n+1}) contre le zero ENGAGE (1/2, T_n), hauteurs differentes : egalite des amplitudes en
x** = (|rho_w|/|rho_e|)^(1/d) (compile : upper_member_exact_horizon). Premiers des raccords : p_min(n) = PRIMES[n] (raccord e -> l),
p_min(n+1) = PRIMES[n+1] (raccord l -> second).

| n | d | x** | signes en x**(1 -/+ 1e-6) | p_min(n) | p_min(n+1) | miroir haut > engage en p_min(n+1) ? | rapport en p_min(n+1) |
|---|---|---|---|---|---|---|---|
| 1 | 0.05 | 2787.9849 | -, + | 3 | 5 | non | 0.7289 |
| 1 | 0.1 | 52.8357 | -, + | 3 | 5 | non | 0.7900 |
| 1 | 0.3 | 3.7564 | -, + | 3 | 5 | oui | 1.0896 |
| 10 | 0.05 | 3.4726 | -, + | 31 | 37 | oui | 1.1256 |
| 10 | 0.1 | 1.8637 | -, + | 31 | 37 | oui | 1.3483 |
| 10 | 0.3 | 1.2308 | -, + | 31 | 37 | oui | 2.7759 |
| 100 | 0.05 | 1.1108 | -, + | 547 | 557 | oui | 1.3646 |
| 100 | 0.1 | 1.0539 | -, + | 547 | 557 | oui | 1.8720 |
| 100 | 0.3 | 1.0177 | -, + | 547 | 557 | oui | 6.6294 |
| 1000 | 0.05 | 1.0141 | -, + | 7927 | 7933 | oui | 1.5656 |
| 1000 | 0.1 | 1.0070 | -, + | 7927 | 7933 | oui | 2.4527 |
| 1000 | 0.3 | 1.0023 | -, + | 7927 | 7933 | oui | 14.7750 |
- CONTROLE miroir haut contre zero engage : egalite en x**, verifiee des deux cotes : PASS ; depassement au raccord suivant dans 10/12 cas (depend de d et de l'ecart de hauteur)

Lecture : « depassement individuel ETABLI » = au-dela de x* (meme hauteur) ou de x** (zero engage), calcule et compile ; il a lieu en des premiers
arbitrairement grands (horizontal_escape_at_prime, upper_member_exact_horizon). « depassement INTERDIT par un contrat demontre » : aucun theoreme
du depot n'interdit a une Tour d'en depasser une autre ; la captivite au raccord qui quitte le membre bas est FAUSSE par calcul dans le cas bas.

## 5. Somme collective signee, avec compensations (LISSE : objet de followingSum et de CollectiveBudget)

followingSum(H, x) = sum sur TOUS les indices |Im| > H (conjugues inclus, multiplicite m) de -m x^rho/(rho(rho+1)). Ici m = 1, tronque aux N premiers zeros publies.
Divise par sqrt(x) : couple (rho, conj rho) -> -2 Re(e^{(rho-1/2)u}/(rho(rho+1))), u = log x. La somme complexe est reelle (paires conjuguees).
Configuration hypothetique : le zero ON de hauteur Tp est remplace par la paire (1/2 - d, Tp), (1/2 + d, Tp) ; effet = difference avec la reference.

Grille : 200001 points en u de log 2 a log 1e10 (10.3 points par periode de T_5000).

### 5a. Reglage de base : zero engage n = 10 (H = T_10), paire a Tp = T_11, d = 0,1, N = 5000

| horizon X | REF max |S|/sqrt x | REF rms | OFF max | OFF rms | max |effet de la paire| | enveloppe du membre haut 2 X^d/|rho(rho+1)| |
|---|---|---|---|---|---|---|
| 1e4 | 0.00491 | 0.00135 | 0.00573 | 0.00172 | 0.00136 | 0.00179 |
| 1e7 | 0.00491 | 0.00134 | 0.00632 | 0.00203 | 0.00298 | 0.00357 |
| 1e10 | 0.00491 | 0.00135 | 0.00917 | 0.00277 | 0.00647 | 0.00712 |

### 5b. Ecart a 1/2 (n = 10, Tp = T_11, N = 5000)

| d | X=1e7 : OFF max | max |effet| | X=1e10 : OFF max | max |effet| | part de la grille (en u) ou |S_OFF|/sqrt x > max REF observe | premier x >= 1e3 ou c'est le cas |
|---|---|---|---|---|---|---|
| 0.02 | 0.00555 | 0.00079 | 0.00555 | 0.00087 | 0.130 % | 1296 |
| 0.05 | 0.00555 | 0.00120 | 0.00611 | 0.00176 | 0.228 % | 1295 |
| 0.1 | 0.00632 | 0.00298 | 0.00917 | 0.00647 | 8.151 % | 1293 |
| 0.3 | 0.09006 | 0.08773 | 0.70828 | 0.70839 | 64.715 % | 1016 |

(Le maximum de la reference est atteint pres de x = 5 ; un depassement a cet endroit est un deplacement du meme pic, pas une croissance.)

### 5c. Hauteur de la paire, coupure fixe (H = T_10, d = 0,1, N = 5000)

| Tp | X=1e7 : max |effet| | OFF max | X=1e10 : max |effet| | OFF max | REF max (1e10) |
|---|---|---|---|---|---|
| T_11 = 52.970 | 0.002984 | 0.00632 | 0.006473 | 0.00917 | 0.00491 |
| T_20 = 77.145 | 0.001410 | 0.00517 | 0.003052 | 0.00684 | 0.00491 |
| T_100 = 236.524 | 0.000150 | 0.00494 | 0.000325 | 0.00494 | 0.00491 |
| T_1000 = 1419.422 | 0.000004 | 0.00491 | 0.000009 | 0.00491 | 0.00491 |

### 5d. Hauteur de coupure (paire au successeur immediat, d = 0,1, N = 5000)

| zero engage n | H = T_n | X=1e7 : REF max | OFF max | X=1e10 : REF max | OFF max | effet/REF (1e10) |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 0.01553 | 0.02840 | 0.01553 | 0.04943 | 2.638 |
| 10 | 49.774 | 0.00491 | 0.00632 | 0.00491 | 0.00917 | 1.318 |
| 100 | 236.524 | 0.00095 | 0.00098 | 0.00095 | 0.00098 | 0.338 |

### 5e. Nombre de termes retenus et queue (n = 10)

| N | T_N | REF max (1e7) | REF max (1e10) | max |S_N - S_5000| (1e10) | majorant de la queue SI elle est en ligne : sum_{n>N} 2/|rho(rho+1)| ~ (log(T_N/2pi)+1)/(pi T_N) |
|---|---|---|---|---|---|
| 300 | 541.85 | 0.00463 | 0.00464 | 3.89e-04 | 3.21e-03 |
| 1000 | 1419.42 | 0.00479 | 0.00479 | 1.21e-04 | 1.44e-03 |
| 5000 | 5447.86 | 0.00491 | 0.00491 | 0.00e+00 | 4.54e-04 |

Somme des modules des 4990 termes retenus au-dessus de T_10 (budget d'amplitude tronque) : 0.01867 ; max observe de la somme signee : 0.00491.
La queue au-dela du 5000e zero n'est PAS certifiee : le majorant ci-dessus suppose ses zeros en ligne et la densite asymptotique ; ni l'un ni l'autre n'est compile.

### 5f. Resolution et precision (n = 10, N = 5000)

| pas de grille (points par periode de T_5000) | REF max (1e7) | REF max (1e10) | OFF d=0,1 max (1e10) |
|---|---|---|---|
| 10.3 | 0.00491 | 0.00491 | 0.00917 |
| 5.2 | 0.00491 | 0.00491 | 0.00917 |
| 2.6 | 0.00489 | 0.00489 | 0.00917 |
| 1.3 | 0.00487 | 0.00487 | 0.00916 |
- CONTROLE precision : somme complexe (rho et conj rho explicites, mpmath 30 chiffres, N = 1000) contre flottant 64 bits : PASS ; 12 abscisses : |ecart| max 7.3e-17 ; |partie imaginaire| max 0.0e+00

Lecture de la section 5 :
- OBSERVATION FINIE : sur [2, 1e10], la somme signee de reference reste dans une plage ; l'effet de la paire a la forme d'un terme d'enveloppe
  2 x^d/|rho(rho+1)| (membre haut) ; il est petit devant la reference quand d est petit ou la paire haute, et l'ordre s'inverse quand l'horizon grandit.
- RESULTAT ASYMPTOTIQUE DEMONTRE (compile) : un seul suivant hors ligne refute toute borne C sqrt(x) de la somme (offLine_following_refutes_collectiveBudget),
  par unicite spectrale ; ce theoreme nie le budget dans le cas bas, il ne fournit pas le budget.
- ERREUR NUMERIQUE : flottant contre 30 chiffres ci-dessus ; resolution : le maximum change peu d'un pas a l'autre (tableau 5f) ; troncature : tableau 5e.
- Aucune compensation n'est EXCLUE sur une fenetre finie par ces mesures ; aucune « croissance sans plafond » n'est lue sur la grille.

## 6. Lien avec les premiers aux raccords canoniques (mesures qui LISENT les poids exacts)

Objet : reste LISSE A(x) = sum_{n<x} L(n)(1-n/x) - fond, calcule depuis les premiers seuls (poids exacts) ; reconstruction = -2 sum_{n<=N} Re x^rho/(rho(rho+1)).
Colonnes divisees par sqrt(M). M = premier partage du passage quittant le zero d'indice n (M = PRIMES[n]). Effet = paire hypothetique (d = 0,1) a la hauteur du zero n+1.

| n | M | A(M)/sqrt M (premiers) | residu N=300 | residu N=1000 | residu N=5000 | effet de la paire en M | effet/residu(5000) | BRUT : residu N=5000 de psi_0 - x |
|---|---|---|---|---|---|---|---|---|
| 1 | 3 | -0.020857 | -3.70e-04 | -1.43e-04 | -3.70e-05 | -1.65e-03 | 44.6 | +2.54e-04 |
| 2 | 5 | -0.020140 | -4.20e-04 | -1.60e-04 | -4.21e-05 | -2.86e-03 | 68.1 | +2.86e-04 |
| 3 | 7 | -0.021044 | -4.32e-04 | -1.64e-04 | -4.31e-05 | -2.05e-03 | 47.5 | +5.06e-05 |
| 10 | 31 | -0.010812 | -3.74e-04 | -1.37e-04 | -3.61e-05 | +7.68e-04 | 21.3 | +4.65e-04 |
| 11 | 37 | +0.000387 | -3.45e-04 | -1.32e-04 | -3.46e-05 | -6.69e-04 | 19.3 | -2.22e-05 |
| 12 | 41 | -0.014111 | -3.36e-04 | -1.31e-04 | -3.38e-05 | +5.63e-04 | 16.7 | +9.78e-04 |
| 100 | 547 | +0.008788 | -1.69e-04 | -5.93e-05 | -1.58e-05 | -4.43e-05 | 2.8 | -7.56e-04 |
| 101 | 557 | +0.003139 | -1.87e-04 | -6.02e-05 | -1.56e-05 | +4.60e-05 | 2.9 | +1.50e-03 |
| 102 | 563 | -0.000860 | -1.72e-04 | -5.34e-05 | -1.48e-05 | +4.80e-05 | 3.2 | +1.23e-04 |
| 1000 | 7927 | +0.005768 | -6.15e-05 | -1.25e-05 | -7.35e-06 | -1.26e-06 | 0.2 | +4.44e-03 |
- CONTROLE reconstruction LISSE aux raccords (N = 5000) : PASS ; |residu|/sqrt M max 4.3e-05 ; BRUT max 4.4e-03 (convergence conditionnelle, autre objet)

Meme lecture loin des raccords (x grands) :

| x | A(x)/sqrt x | residu N=5000 | effet paire d=0,1 a T_11 | effet paire d=0,3 a T_11 |
|---|---|---|---|---|
| 1000.5 | -0.009681 | +2.72e-07 | +2.30e-05 | +6.44e-05 |
| 100000.5 | +0.006834 | -8.58e-07 | +1.61e-03 | +1.99e-02 |
| 9999999.5 | +0.006661 | +3.97e-06 | +2.31e-03 | +6.90e-02 |

Lecture de la section 6 : le reste lisse exact des premiers est reconstruit par les zeros publies a la troncature pres ; une paire hypothetique
deplacerait la reconstruction d'une quantite superieure au residu des que la colonne effet/residu depasse 1 : sur la plage calculee, le spectre publie
(en ligne) est compatible avec les premiers et la variante ne l'est pas A CETTE HAUTEUR et pour CE d. C'est une verification numerique de zeros deja
connus en ligne (littérature), sur une plage finie ; elle ne porte pas sur un zero non calcule et ne donne aucune borne universelle.

## 7. Tableau : affirmation / definition / resultat mesure / theoreme / limite

| Affirmation | Definition (objet) | Resultat mesure | Theoreme compile | Limite |
|---|---|---|---|---|
| E118 : l'amplitude OFF depasse a chaque etage | BRUT, individuel, contacts propres | A_0,5(0)=0,074649949 ; A_0,5(9)=0,202954660 ; A_0,6(0)=0,075421923 ; A_0,6(9)=0,250461521 ; depasse des k = 0 | amplitude_ratio_sameHeight, zeroTerm_norm | fonction de (b, T) seuls ; abscisses differentes par courbe ; ne lit aucun poids |
| E118 : « energie signee » | Re(x^rho/rho) au contact | (-1)^k A(k) ; surplus signe alterne | zeroTerm_re_at_contact (nouveau) | pas une energie positive ; seul le surplus d'amplitude est positif |
| E163b : demi-somme = cercle x cosh(du) | BRUT / sqrt x, normalisation propre, paire | ecart 1,5e-4 ; 6,9e-5 ; 4,9e-5 (d = 0,1) ; non nul des u = 0 | mirror_pair_normSq, mirror_pair_no_internal_compensation (nouveaux) | cosh exact sans les 1/rho seulement ; paire isolee |
| E172 : raccord premier -> second renverse | BRUT, rapport d'energie au premier partage | 1,7306 ; 2,9950 ; 26,8661 (avant correction 1,7292 ; 2,9900 ; 26,7321) | sameHeight_local_budget_refuted, second_zero_window | fonction de (b, T) et du premier partage ; vrai aussi dans le monde temoin |
| Depassement individuel du miroir haut | BRUT, abscisse commune | egalite en x*, x**, verifiee des deux cotes | upper_member_exact_horizon, horizontal_escape_at_prime | etabli, non interdit : aucun contrat demontre ne l'exclut |
| Compensation collective exclue ? | LISSE, somme signee de tous les suivants | plage finie observee ; effet de la paire selon d, Tp, H, N, X (section 5) | offLine_following_refutes_collectiveBudget (asymptotique) | le theoreme nie le budget dans le cas bas ; le budget n'est derive nulle part ; queue non certifiee |
| Les premiers contredisent la paire ? | LISSE, reste exact des premiers contre spectre | residu/sqrt M <= 4,3e-5 aux raccords (N = 5000) ; effet/residu de 45 (n = 1) a 0,2 (n = 1000) | remainder_eq_preceding_add_following (identite) | verification de zeros connus sur plage finie ; identite, pas une borne |

16 controles executes, tous PASS. Duree 24 s.
