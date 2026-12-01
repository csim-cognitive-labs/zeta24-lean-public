```
A/B. sup par décade de |somme des suivants| / sqrt(x), zéro engagé = T_n, x de 10^1 à 10^13
-- zéro engagé n = 1, T = 14.1347 ; suivants : 4999 zéros
décade          | 1e1  | 1e2  | 1e3  | 1e4  | 1e5  | 1e6  | 1e7  | 1e8  | 1e9  | 1e10 | 1e11 | 1e12
zêta (en ligne) | 1.38e-02 | 1.22e-02 | 1.55e-02 | 1.25e-02 | 1.30e-02 | 1.10e-02 | 1.47e-02 | 1.32e-02 | 1.24e-02 | 9.55e-03 | 1.70e-02 | 1.16e-02
paire d = 0,1   | 1.88e-02 | 1.77e-02 | 2.28e-02 | 2.14e-02 | 2.44e-02 | 2.84e-02 | 3.65e-02 | 4.26e-02 | 4.94e-02 | 6.06e-02 | 7.40e-02 | 9.29e-02
paire d = 0,3   | 2.26e-02 | 3.88e-02 | 6.85e-02 | 1.40e-01 | 2.78e-01 | 5.49e-01 | 1.11e+00 | 2.19e+00 | 4.48e+00 | 8.79e+00 | 1.75e+01 | 3.53e+01
-- zéro engagé n = 10, T = 49.7738 ; suivants : 4990 zéros
décade          | 1e1  | 1e2  | 1e3  | 1e4  | 1e5  | 1e6  | 1e7  | 1e8  | 1e9  | 1e10 | 1e11 | 1e12
zêta (en ligne) | 4.77e-03 | 4.02e-03 | 4.67e-03 | 3.71e-03 | 3.92e-03 | 3.43e-03 | 4.55e-03 | 4.65e-03 | 4.24e-03 | 3.63e-03 | 4.29e-03 | 3.99e-03
paire d = 0,1   | 5.50e-03 | 4.92e-03 | 5.73e-03 | 5.30e-03 | 5.89e-03 | 6.32e-03 | 7.40e-03 | 9.16e-03 | 8.66e-03 | 1.03e-02 | 1.32e-02 | 1.67e-02
paire d = 0,3   | 6.08e-03 | 7.25e-03 | 1.33e-02 | 2.23e-02 | 4.62e-02 | 9.01e-02 | 1.76e-01 | 3.54e-01 | 7.08e-01 | 1.42e+00 | 2.79e+00 | 5.59e+00
-- zéro engagé n = 100, T = 236.5242 ; suivants : 4900 zéros
décade          | 1e1  | 1e2  | 1e3  | 1e4  | 1e5  | 1e6  | 1e7  | 1e8  | 1e9  | 1e10 | 1e11 | 1e12
zêta (en ligne) | 8.67e-04 | 6.50e-04 | 6.38e-04 | 5.34e-04 | 6.46e-04 | 6.02e-04 | 6.21e-04 | 5.21e-04 | 5.99e-04 | 6.92e-04 | 5.74e-04 | 5.73e-04
paire d = 0,1   | 8.82e-04 | 6.77e-04 | 6.88e-04 | 6.10e-04 | 7.15e-04 | 7.30e-04 | 6.67e-04 | 7.56e-04 | 8.45e-04 | 1.08e-03 | 1.03e-03 | 1.16e-03
paire d = 0,3   | 9.23e-04 | 7.22e-04 | 9.69e-04 | 1.51e-03 | 2.40e-03 | 4.63e-03 | 8.87e-03 | 1.77e-02 | 3.53e-02 | 7.05e-02 | 1.41e-01 | 2.80e-01

C. horizon d'amplitude sur 4998 passages : x* tel que x*^d / |rho_l (rho_l+1)| = somme des 1/|rho (rho+1)| de tous les suivants en ligne (tronquée)
d    | log10 x* médiane | min | max
0.1  | 30.24 | 3.01 | 31.42
0.3  | 10.08 | 1.00 | 10.47
0.49 | 6.17 | 0.61 | 6.41

Lecture : dans zêta la somme de tous les suivants reste de l'ordre de sqrt(x) sur la grille ; avec une paire hypothétique,
elle croît comme x^d : pour tout d > 0 il existe un horizon fini, aucune 'place' ne subsiste face à une borne de la SOMME.
```
