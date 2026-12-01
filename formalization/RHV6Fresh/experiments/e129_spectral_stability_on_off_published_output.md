# E129 — stabilité spectrale ON→OFF (formule explicite, zéros publiés)

## 2. Plancher de bruit R_H=ψ0−ψ_H (zéros ON seuls), x∈[2.5,3000)
- H=50 zéros (T≤143.1) : max|R|=12.229  rms=3.782
- H=100 zéros (T≤236.5) : max|R|=11.501  rms=3.127
- H=200 zéros (T≤396.4) : max|R|=7.918  rms=2.425
- H=300 zéros (T≤541.8) : max|R|=6.621  rms=2.093

## 1. D_H(x)=S^OFF_H−S^ON_H : indépendance vis-à-vis de H (injection j=20, δ=0.1)
- H=50 : D(50.5)=0.176182968775 D(500.5)=0.741865045893 D(2000.5)=1.642782527338
- H=100 : D(50.5)=0.176182968775 D(500.5)=0.741865045893 D(2000.5)=1.642782527338
- H=200 : D(50.5)=0.176182968775 D(500.5)=0.741865045893 D(2000.5)=1.642782527338
- H=300 : D(50.5)=0.176182968775 D(500.5)=0.741865045893 D(2000.5)=1.642782527338
  ⇒ identique pour tout H≥T_inj (fonction finie fixe) : la persistance est triviale.

## 3. δ minimal visible au-dessus du plancher (max|D|>max|R_300|), x∈[2.5,X)
- γ_inj=49.77 : X=100: plancher 0.49, δ_visible=0.1338 ; X=1000: plancher 3.35, δ_visible=0.1787 ; X=3000: plancher 6.45, δ_visible=0.1638
- γ_inj=143.11 : X=100: plancher 0.49, δ_visible=0.3500 ; X=1000: plancher 3.35, δ_visible=0.3113 ; X=3000: plancher 6.45, δ_visible=0.2800
- γ_inj=236.52 : X=100: plancher 0.49, δ_visible=0.4188 ; X=1000: plancher 3.35, δ_visible=0.3775 ; X=3000: plancher 6.45, δ_visible=0.3387
- γ_inj=396.38 : X=100: plancher 0.49, δ_visible=>0.5 ; X=1000: plancher 3.35, δ_visible=0.4512 ; X=3000: plancher 6.45, δ_visible=0.4000

## Lecture
- Partie 1 : aucun résultat sur la compensation — la substitution locale ne se compense pas parce qu'elle n'est pas compensée par construction ; la vraie question (existence d'un AUTRE ensemble de zéros donnant le même ψ) est tranchée par l'unicité de −ζ'/ζ, pas par cette expérience.
- Partie 3 : la visibilité d'un OFF dans ψ est gouvernée par le plancher (queue en x log²(xH)/H) ; c'est l'équivalence classique RH ⟺ ψ(x)−x=O(x^{1/2+ε}), de force RH. Aucune obstruction nouvelle.
