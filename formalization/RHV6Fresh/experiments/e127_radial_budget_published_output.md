# E127 — budget radial et excès radial, données E121 (300 zéros ON, 299 passages)

Définitions : A_z(M)=M^β_z/‖ρ_z‖, ‖ρ‖=hypot(β,T) ; RadialExcess=(β_l−β_e)·log M − log(‖ρ_l‖/‖ρ_e‖) ; RadialBudget=log(‖ρ_l‖/‖ρ_e‖)/log M ; M=p_min(e)=Occ(l) (assert Occ(l)==p_min(e) vérifié sur 299/299).

## 1. Identité log(A_l/A_e) = RadialExcess
- erreur absolue max sur 1495 évaluations (299 passages × 5 configurations β/T) : 8.882e-16

## 2. ON (β_e=β_l=1/2)
Passages (j = indice CSV de e ; l=j+1) : première et dernière dizaine.

| j | M | T_e | T_l | Budget | Excess | A_l/A_e |
|---|---|---|---|---|---|---|
| 1 | 3 | 14.134725 | 21.022040 | 3.609957e-01 | -3.965944e-01 | 0.67260681 |
| 2 | 5 | 21.022040 | 25.010858 | 1.078983e-01 | -1.736557e-01 | 0.84058630 |
| 3 | 7 | 25.010858 | 30.424876 | 1.006654e-01 | -1.958858e-01 | 0.82210614 |
| 4 | 11 | 30.424876 | 32.935062 | 3.305292e-02 | -7.925743e-02 | 0.92380208 |
| 5 | 13 | 32.935062 | 37.586178 | 5.149101e-02 | -1.320718e-01 | 0.87627804 |
| 6 | 17 | 37.586178 | 40.918719 | 2.997919e-02 | -8.493743e-02 | 0.91856976 |
| 7 | 19 | 40.918719 | 43.327073 | 1.942033e-02 | -5.718198e-02 | 0.94442218 |
| 8 | 23 | 43.327073 | 48.005151 | 3.269605e-02 | -1.025183e-01 | 0.90256165 |
| 9 | 29 | 48.005151 | 49.773832 | 1.074372e-02 | -3.617729e-02 | 0.96446929 |
| 10 | 31 | 49.773832 | 52.970321 | 1.812368e-02 | -6.223649e-02 | 0.93966064 |
| ... | | | | | | |
| 290 | 1901 | 528.406214 | 529.806226 | 3.504565e-04 | -2.645994e-03 | 0.99735750 |
| 291 | 1907 | 529.806226 | 530.866918 | 2.647898e-04 | -2.000034e-03 | 0.99800197 |
| 292 | 1913 | 530.866918 | 532.688183 | 4.532384e-04 | -3.424863e-03 | 0.99658100 |
| 293 | 1931 | 532.688183 | 533.779631 | 2.705394e-04 | -2.046845e-03 | 0.99795525 |
| 294 | 1933 | 533.779631 | 535.664314 | 4.657968e-04 | -3.524605e-03 | 0.99648160 |
| 295 | 1949 | 535.664314 | 537.069759 | 3.459114e-04 | -2.620304e-03 | 0.99738313 |
| 296 | 1951 | 537.069759 | 538.428526 | 3.335183e-04 | -2.526767e-03 | 0.99747642 |
| 297 | 1973 | 538.428526 | 540.213166 | 4.361297e-04 | -3.309051e-03 | 0.99669642 |
| 298 | 1979 | 540.213166 | 540.631390 | 1.019562e-04 | -7.738829e-04 | 0.99922642 |
| 299 | 1987 | 540.631390 | 541.847437 | 2.958478e-04 | -2.246781e-03 | 0.99775574 |
- Budget : min 1.019562e-04, médiane 7.206473e-04, max 3.609957e-01
  - quantiles : q1%=1.6509e-04, q5%=2.6179e-04, q25%=4.5518e-04, q75%=1.6517e-03, q95%=8.9782e-03, q99%=5.2474e-02
- Excess : min -3.965944e-01, médiane -4.972705e-03, max -7.738829e-04
  - quantiles : q1%=-1.3290e-01, q5%=-3.6623e-02, q25%=-9.5369e-03, q75%=-3.2135e-03, q95%=-1.9215e-03, q99%=-1.2407e-03
- A_l/A_e : min 6.726068e-01, médiane 9.950396e-01, max 9.992264e-01
  - quantiles : q1%=8.7556e-01, q5%=9.6404e-01, q25%=9.9051e-01, q75%=9.9679e-01, q95%=9.9808e-01, q99%=9.9876e-01
- #(Excess<0) = 299/299 ; #(Excess=0) = 0 ; #(Excess>0) = 0 ; #(Budget<=0) = 0
- corrélation de Pearson Budget vs gap/(T_e·log M) : 0.998916 (sur log-log : 0.999960) ; rapport Budget/[gap/(T_e log M)] : min 0.813924, médiane 0.997513, max 0.999612

## 3. OFF contrôlé : (T_e,T_l,M) gardés, β_e=1/2, β_l=1/2+δ
Seuils :
- (a) δ_c^naïf = Budget (normes ON) ;
- (b) δ*^exact : racine de f(δ)=δ·log M − log(hypot(1/2+δ,T_l)/hypot(1/2,T_e)) (bissection 200 itérations).
- Existence/unicité : f(0)=−Budget<0 pour tous les passages (#Budget>0 = 299/299) ; f'(δ)=log M − (1/2+δ)/((1/2+δ)²+T_l²) ≥ log 2 − 1/(2T_l) > 0 pour δ≥0 (minimum numérique sur le corpus de log M − 1/(2T_l) : 1.074828) ; f(δ)→+∞ ; donc racine unique δ*>0 par monotonie stricte + TVI. Racines trouvées : 299/299.
- δ_c^naïf : min 1.019562e-04, médiane 7.206473e-04, max 3.609957e-01
- δ*^exact : min 1.019562e-04, médiane 7.206480e-04, max 3.615021e-01
- δ*/δ_c^naïf : min 1.0000002243, médiane 1.0000007161, max 1.0014025412  (toujours >1 : True) ; f(δ_c^naïf)<0 strictement sur 299/299
- δ*·T_e·log M : min 0.418062, médiane 1.610725, max 5.613615  (compare gap/T_e : min 0.000774, médiane 0.004985, max 0.487262) 
- δ*·T_l·log M : min 0.418385, médiane 1.617706, max 8.348916
- δ_c^naïf·T_e·log M : min 0.418062, médiane 1.610717, max 5.605752 ; δ_c^naïf médian ≈ gap/(T log M) ; δ*·log M médian / (gap/T) = 0.997514

Signe de RadialExcess (comptes sur 299 passages ; neg/zéro/pos ; zéro = |Excess|≤1e-12) :

| base | multiple | Excess<0 | ≈0 | Excess>0 | max|Excess| au multiple indiqué |
|---|---|---|---|---|---|
| δ_c^naïf | 0.25 | 299 | 0 | 0 | 2.976e-01 |
| δ_c^naïf | 0.5 | 299 | 0 | 0 | 1.985e-01 |
| δ_c^naïf | 1 | 299 | 0 | 0 | 5.553e-04 |
| δ_c^naïf | 2 | 0 | 0 | 299 | 3.952e-01 |
| δ_c^naïf | 10 | 0 | 0 | 299 | 3.551e+00 |
| δ*^exact | 0.25 | 299 | 0 | 0 | 2.974e-01 |
| δ*^exact | 0.5 | 299 | 0 | 0 | 1.983e-01 |
| δ*^exact | 1 | 0 | 299 | 0 | 4.142e-16 |
| δ*^exact | 2 | 0 | 0 | 299 | 3.963e-01 |
| δ*^exact | 10 | 0 | 0 | 299 | 3.556e+00 |

- À δ=δ*^exact : max|Excess| = 4.142e-16 (exigence ≤1e-12 : OK).
- À δ=δ_c^naïf : Excess strictement <0 sur 299/299 ; valeurs : min -5.552549e-04, médiane -3.283541e-09, max -1.744316e-10 ; quantiles q1%=-1.9972e-05, q5%=-8.9640e-07, q25%=-2.1554e-08, q75%=-1.1684e-09, q95%=-5.2488e-10, q99%=-3.5444e-10. Ordre de grandeur : Excess(δ_c)= −log(hypot(1/2+δ_c,T_l)/hypot(1/2,T_l)) ≈ −δ_c/(2T_l²) : ratio Excess/(−δ_c/(2T_l²)) médian 1.000718. Il est NÉGATIF mais minuscule : le seuil naïf n'annule PAS l'excès ; l'écart est dû à la croissance de ‖ρ_l‖ avec δ.
- δ=2×δ_c^naïf : Excess min 7.7388e-04, médiane 4.9727e-03, max 3.9519e-01
- δ=10×δ_c^naïf : Excess min 6.9649e-03, médiane 4.4754e-02, max 3.5509e+00
- Lecture élémentaire : f croît strictement en δ, donc Excess<0 pour δ<δ*, =0 en δ*, >0 pour δ>δ* (visible dans les colonnes δ*^exact) ; comme δ*/δ_c^naïf ∈ ]1, 1.0014], δ_c^naïf reste négatif (tout juste) et 2×δ_c^naïf est déjà positif sur le corpus (voir table).

## 4. Cas horizontal : T_l=T_e=T, un même M par passage (M=p_min(e), T=T_e)
Hypothèses exactes de `towerRaccord_reverses_of_sameHeight` (TowerRaccord.lean l.104-115) : `hT : rZeroHeight e = rZeroHeight l` (même hauteur), `hT2 : 2 ≤ rZeroHeight e` (T ≥ 2), `hβ : rZeroRadialPosition e < rZeroRadialPosition l` (β_e<β_l, δ>0 quelconque) ; conclusion : `‖zeroTerm e R.M‖ < ‖zeroTerm l R.M‖` (i.e. Excess>0 en M=R.M). Le théorème utilisé, `sameHeight_amplitude_inverts_at_raccords` (VerticalEnergyPush.lean l.206), applique `sameHeight_amplitude_inverts_at_primes` avec q≥2 (M premier donc ≥2). Aucune hypothèse sur δ autre que δ>0.
- Plus petite T testée : T_min = 14.134725142 (premier zéro) ≥ 2 ; plus petit M = 3 (≥2). Les conditions T≥2, M≥2 sont satisfaites sur tout le corpus. Aucun test n'est fait pour T<2 (le corpus n'en contient pas).

Cas A : β_e=1/2, β_l=1/2+δ. Cas B : β_e=β<1/2, β_l=1−β (δ=1−2β). Pour chaque (cas), sur 299 M (M_j, T_j=T_e du passage j) :

| cas | δ | Excess>0 | Excess min (au passage) | Excess médiane | Excess max | A_l/A_e min | A_l/A_e médiane | A_l/A_e max | min Excess/δ |
|---|---|---|---|---|---|---|---|---|---|
| A (β_e=0.5,β_l=0.501) | 0.001 | 299/299 | 1.0961e-03 (j=1, M=3, T=14.135) | 6.7765e-03 | 7.5944e-03 | 1.00109671 | 1.00679951 | 1.00762329 | 1.0961 |
| A (β_e=0.5,β_l=0.51) | 0.01 | 299/299 | 1.0961e-02 (j=1, M=3, T=14.135) | 6.7765e-02 | 7.5944e-02 | 1.01102117 | 1.07011382 | 1.07890193 | 1.0961 |
| A (β_e=0.5,β_l=0.6) | 0.1 | 299/299 | 1.0959e-01 (j=1, M=3, T=14.135) | 6.7765e-01 | 7.5944e-01 | 1.11581643 | 1.96924488 | 2.13707471 | 1.0959 |
| A (β_e=0.5,β_l=0.9) | 0.4 | 299/299 | 4.3805e-01 (j=1, M=3, T=14.135) | 2.7106e+00 | 3.0378e+00 | 1.54967798 | 15.03829643 | 20.85829142 | 1.0951 |
| A (β_e=0.5,β_l=1.5) | 1 | 299/299 | 1.0936e+00 (j=1, M=3, T=14.135) | 6.7765e+00 | 7.5944e+00 | 2.98511456 | 876.99137397 | 1986.99320182 | 1.0936 |
| A (β_e=0.5,β_l=2.5) | 2 | 299/299 | 2.1824e+00 (j=1, M=3, T=14.135) | 1.3553e+01 | 1.5189e+01 | 8.86798962 | 769106.30559231 | 3948128.47645647 | 1.0912 |
| A (β_e=0.5,β_l=10.5) | 10 | 299/299 | 1.0767e+01 (j=1, M=3, T=14.135) | 6.7765e+01 | 7.5944e+01 | 47431.00001194 | 269005473353729722820233003008.00000000 | 959173040436065880375196477554688.00000000 | 1.0767 |
| B (β_e=0.45,β_l=0.55) | 0.1 | 299/299 | 1.0961e-01 (j=1, M=3, T=14.135) | 6.7765e-01 | 7.5944e-01 | 1.11584424 | 1.96924497 | 2.13707475 | 1.0961 |
| B (β_e=0.4,β_l=0.6) | 0.2 | 299/299 | 2.1922e-01 (j=1, M=3, T=14.135) | 1.3553e+00 | 1.5189e+00 | 1.24510839 | 3.87792577 | 4.56708847 | 1.0961 |
| B (β_e=0.25,β_l=0.75) | 0.5 | 299/299 | 5.4806e-01 (j=1, M=3, T=14.135) | 3.3883e+00 | 3.7972e+00 | 1.72988821 | 29.61411297 | 44.57574005 | 1.0961 |
| B (β_e=0.1,β_l=0.9) | 0.8 | 299/299 | 8.7689e-01 (j=1, M=3, T=14.135) | 5.4212e+00 | 6.0755e+00 | 2.40341786 | 226.15071545 | 435.06855897 | 1.0961 |
| B (β_e=0.01,β_l=0.99) | 0.98 | 299/299 | 1.0742e+00 (j=1, M=3, T=14.135) | 6.6410e+00 | 7.4425e+00 | 2.92763073 | 765.83905210 | 1706.99866589 | 1.0961 |

- Excess>0 sur tous les passages pour tous les (cas,δ) ci-dessus : True.

Exemple par M du corpus (cas A, δ=0.001, et cas B β=0.4) : première/dernière valeurs

| j | M | T | Excess (A,δ=0.001) | A_l/A_e (A,0.001) | Excess (B,β=0.4) | A_l/A_e (B,0.4) |
|---|---|---|---|---|---|---|
| 1 | 3 | 14.134725 | 1.096110e-03 | 1.0010967112 | 2.192226e-01 | 1.24510839 |
| 2 | 5 | 21.022040 | 1.608306e-03 | 1.0016096000 | 3.216614e-01 | 1.37941767 |
| 3 | 7 | 25.010858 | 1.945110e-03 | 1.0019470033 | 3.890222e-01 | 1.47553736 |
| 4 | 11 | 30.424876 | 2.397355e-03 | 1.0024002307 | 4.794711e-01 | 1.61521981 |
| 5 | 13 | 32.935062 | 2.564488e-03 | 1.0025677792 | 5.128977e-01 | 1.67012371 |
| ... | | | | | | |
| 295 | 1949 | 535.664314 | 7.575070e-03 | 1.0076038334 | 1.515014e+00 | 4.54948478 |
| 296 | 1951 | 537.069759 | 7.576096e-03 | 1.0076048668 | 1.515219e+00 | 4.55041811 |
| 297 | 1973 | 538.428526 | 7.587309e-03 | 1.0076161653 | 1.517462e+00 | 4.56063449 |
| 298 | 1979 | 540.213166 | 7.590345e-03 | 1.0076192249 | 1.518069e+00 | 4.56340496 |
| 299 | 1987 | 540.631390 | 7.594380e-03 | 1.0076232900 | 1.518876e+00 | 4.56708847 |

- Grille complète (les 300 p_min distincts des 300 lignes du corpus × les 300 T × 9 couples (β_e,β_l) horizontaux) : 810000 évaluations, Excess<=0 : 0 ; min Excess/δ = 1.076703 .

## 5. Limites
- Tout ce qui précède est de l'arithmétique sur les définitions et sur les M,T publiés ; les passages OFF sont contrôlés (T_e,T_l,M repris du corpus ON), pas observés : aucun zéro hors ligne n'existe dans les données. Aucune conclusion sur RH.
