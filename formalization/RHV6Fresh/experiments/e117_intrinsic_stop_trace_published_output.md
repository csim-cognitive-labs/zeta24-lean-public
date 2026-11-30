Phase C — 300 zéros, k_stop == k_pivot :
  K1 première cellule contenant un premier (ΔN>=1): 0/300
  K2 première cellule avec ΔN>=2: 5/300
  K3 largeur arithmétique C_{k+1}-C_k >= 1: 0/300
  K4 largeur arithmétique >= log C (cellule >= écart moyen): 3/300
  K5 π(C_{k+1}) >= T/(2π)·log(T/2π e) [comptage lisse, sans rang]: 90/300
K5 : k_stop-k_pivot, histogramme {-4: 3, -3: 9, -2: 47, -1: 151, 0: 90}
K6 lisse θ/π+1 : histogramme k_stop-k_pivot {-4: 3, -3: 9, -2: 47, -1: 151, 0: 90}
K6 : N(T)-N_lisse = S(T) : min -0.145 max 1.098 ; k_stop==k_pivot ssi floor(N_lisse)==N(T)-? 
K7 lisse+1 : histogramme k_stop-k_pivot {-1: 1, 0: 295, 1: 4}
