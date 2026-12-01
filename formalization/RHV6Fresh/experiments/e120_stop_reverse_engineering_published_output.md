PHASE C — k_candidate == k_pivot (pivot historique révélé maintenant)
  R1 N_{k+1} > N_lisse(T)  [N_lisse=θ/π+1]: 90/300
  R2 N_{k+1} > N_lisse(T)+1: 295/300
  R3 D_k/k >= 1/2 (premiers franchis par demi-tour): 0/300
  R4 N_k >= T/π·(1/2)·log C_k (loi de Rayon-Rotation): 0/300
  R5 N_k·log C_k >= C_k (Chebyshev, cellule saturée): 0/300
INGÉNIERIE INVERSE — cellule terminale (300 zéros)
  ΔN dans la cellule terminale: min 1  médiane 2  max 4
  N_{k+1}-j (avance du comptage premiers sur le rang) : {1: 205, 2: 84, 3: 10, 4: 1}
  N_k -j  (comptage sous C⁻ moins rang)               : {-2: 9, -1: 79, 0: 212}
  pmin == P_{k+1} (dernier premier franchi à C⁺) : 205 /300 ; pmin dans ]C⁻,C⁺] : 300 /300
  log C⁺ / log(T·log²T/2π): min 0.4422  médiane 0.9121  max 0.9341
  k·π/(T log C⁻) (=1-φ/(T logC)): min 0.8911  médiane 0.9993  max 0.9996
  (N_k-N_0)/k premiers par demi-tour au stop: min 0.197  médiane 0.2207  max 0.5
  S(T)=j-N_lisse: min -0.1455  médiane 0.5174  max 1.098
  cellule terminale à ΔN=1 : 132 /300 ; ΔN>=2 : 168
  R2 : erreurs 5 ; S(T) des erreurs : [-0.01, 1.01, -0.01, -0.04, -0.15]
  R2 : S(T) des succès : min 0.02 max 1.10
