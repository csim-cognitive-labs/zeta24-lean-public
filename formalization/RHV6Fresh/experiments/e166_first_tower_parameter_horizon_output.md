# E166 — horizon de la première Tour par les seuls paramètres

```
A. horizon garanti (borne uniforme pire cas, pas l'horizon de la Tour) contre premier du raccord, 300 zéros publiés
  n=   2  T=   21.022  horizon=      2.21  occurrence p_n=     3  raccord sous l'horizon : non
  n=   3  T=   25.011  horizon=      3.13  occurrence p_n=     5  raccord sous l'horizon : non
  n=  10  T=   49.774  horizon=     12.39  occurrence p_n=    29  raccord sous l'horizon : non
  n=  50  T=  143.112  horizon=    102.39  occurrence p_n=   229  raccord sous l'horizon : non
  n= 100  T=  236.524  horizon=    279.66  occurrence p_n=   541  raccord sous l'horizon : non
  n= 200  T=  396.382  horizon=    785.44  occurrence p_n=  1223  raccord sous l'horizon : non
  n= 300  T=  541.847  horizon=   1467.70  occurrence p_n=  1987  raccord sous l'horizon : non
  raccord sous l'horizon : 0/299 ; rapport horizon/p_n : min 0.406  max 0.743
  horizon strictement croissant avec le rang : True

B. hauteurs approchées par la formule de comptage (écart max sur les 300 publiés : 0.99)
  premier rang où le raccord tombe sous l'horizon : 602
  dernier rang (<= 10^5) où il est encore au-delà : 603
  n=  1000  T~    1419.5  horizon=       10073.1  p_n=    7919  horizon/p_n=1.27
  n= 10000  T~    9877.6  horizon=      487739.2  p_n=  104729  horizon/p_n=4.66
  n=100000  T~   74920.9  horizon=    28060023.7  p_n= 1299709  horizon/p_n=21.59

C. horizon exact du membre haut de profondeur d à la hauteur T_n : (|rho_n|/|rho_1|)^(1/d) ; évasion <=> x^d > |rho_n|/|rho_1|
  d=0.40 :  n=2: 2.7  n=10: 23.2  n=100: 1.14e+03  n=300: 9.08e+03
  d=0.25 :  n=2: 4.89  n=10: 153  n=100: 7.82e+04  n=300: 2.15e+06
  d=0.10 :  n=2: 52.8  n=10: 2.92e+05  n=100: 1.71e+12  n=300: 6.81e+15
  d=0.05 :  n=2: 2.79e+03  n=10: 8.5e+10  n=100: 2.93e+24  n=300: 4.64e+31

D. budget d'énergie sur la ligne (somme des 1/|rho|^2, moitié supérieure)
  constante 1 + gamma/2 - log(4 pi)/2 = 0.0230957
  somme sur 300 zéros = 0.0214962  (0.931 du total)
  première Tour = 0.0049990  = 0.2164 du total ; deux premières 0.3144 ; dix premières 0.5860
  décroissance stricte terme à terme : True
  somme de toutes les Tours suivantes / première Tour = 3.620

durée 1.9 s
```
