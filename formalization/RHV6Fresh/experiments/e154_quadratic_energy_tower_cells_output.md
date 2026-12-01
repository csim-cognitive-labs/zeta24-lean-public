# E154 — énergie quadratique du reste, cellules de Tour, diagonale arithmétique

Premiers ≤ 1e+07, poids exacts, 300 hauteurs d'Odlyzko. Script : `e154_quadratic_energy_tower_cells.py`.

Cible testée : POIDS EXACTS ⟹ BORNE QUADRATIQUE CRITIQUE ⟹ θ* = 1/2. Une équivalence « exposant quadratique ⟺ RH » serait une caractérisation de plus (verdict 3), pas une avancée.

## A. Énergie logarithmique 𝓔(U) = ∫ A(e^u)² du

Prédiction diagonale : un membre de partie réelle β apporte e^{2βU} ; ζ : exposant 1 ; W_δ : 1 + 2δ.

| monde | exposant de 𝓔 sur [10⁴, 10⁷] | prédit max 2β | 𝓔(U)/e^U à 10⁵, 10⁶, 10⁷ |
|---|---|---|---|
| ζ | 0.9993 | 1.00 | 6.810e-05, 7.736e-05, 7.055e-05 |
| W_0.05 | 1.0516 | 1.10 | 3.541e-04, 4.575e-04, 4.761e-04 |
| W_0.1 | 1.1628 | 1.20 | 7.002e-04, 1.192e-03, 1.601e-03 |
| W_0.2 | 1.3901 | 1.40 | 4.789e-03, 1.430e-02, 3.102e-02 |
| W_0.3 | 1.5966 | 1.60 | 3.986e-02, 1.983e-01, 6.677e-01 |
| W_0.4 | 1.7974 | 1.80 | 3.445e-01, 2.821e+00, 1.464e+01 |

Verdict A : séparation empirique (verdict 2) ; l'exposant quadratique suit 1 + 2δ, le double de l'exposant ponctuel de E153 moins un. C'est un détecteur, pas une fermeture.

## B. Diagonale, croisés de hauteurs distinctes, croisé miroir (canal réel, 300 couples)

| monde | 𝓔 canal (300) | diagonale Σ 2a²∫e^{2βu} | croisé miroir 4a₊a₋cos(φ₊−φ₋)∫e^u | reste (hauteurs distinctes) | part croisés distincts |
|---|---|---|---|---|---|
| ζ | 7.0548e+02 | 7.3629e+02 | 0.0000e+00 | -3.080e+01 | -0.0437 |
| W_0.1 | 1.6008e+04 | 1.5424e+04 | 1.4720e+03 | -8.885e+02 | -0.0555 |

Les croisés de hauteurs distinctes s'éteignent en moyenne en u (part résiduelle petite) ; le croisé miroir est de même fréquence, ne s'éteint pas, et vit à l'échelle critique e^U : le terme dominant e^{(1+2δ)U} du paquet OFF est porté par le seul membre β₊ = 1/2 + δ, diagonalement. Le paquet miroir est l'objet de l'énergie.

## C. Cellules de Tour (résolution π/T de E151) : énergie par cellule contre diagonale arithmétique

Cellule k de la Tour (β, T) : ]C_k, C_{k+1}], C_k = exp((arctan(T/β) + kπ)/T), largeur logarithmique π/T. G = Σ_cellule w − ∫_cellule (densité du fond) ; Dg = Σ_cellule w² (diagonale arithmétique) ; masse Li = Li(C_{k+1}) − Li(C_k), comptage Π = #premiers. Fenêtre x ∈ [10⁵, 10⁷].

| j | T_j | cellules | ζ : ⟨G²⟩/⟨Dg⟩ | ζ grille translatée (β=0,4) | W_δ : ⟨G²⟩/⟨Dg⟩ | ζ ⟨G²⟩/⟨masse⟩ | W ⟨G²⟩/⟨masse⟩ | ζ (Π−Li)/√Li rms |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.13 | 20 | 0.025 | 0.026 | 0.028 | 0.38 | 2.08 | 0.167 |
| 10 | 49.77 | 72 | 0.109 | 0.106 | 0.110 | 1.64 | 8.06 | 0.354 |
| 30 | 101.32 | 148 | 0.174 | 0.173 | 0.175 | 2.63 | 12.89 | 0.432 |
| 100 | 236.52 | 345 | 0.196 | 0.194 | 0.201 | 2.97 | 14.78 | 0.478 |
| 200 | 396.38 | 580 | 0.222 | 0.221 | 0.219 | 3.37 | 16.10 | 0.499 |
| 300 | 541.85 | 793 | 0.214 | 0.213 | 0.206 | 3.24 | 15.21 | 0.522 |

Par décade, à hauteur fixée (j = 100) : énergie de cellule normalisée par la largeur (exposant ponctuel) et par la diagonale arithmétique.

| décade | ζ ⟨G²⟩/⟨masse⟩ | W ⟨G²⟩/⟨masse⟩ | ζ ⟨G²⟩/⟨Dg⟩ | W ⟨G²⟩/⟨Dg⟩ |
|---|---|---|---|---|
| [1e+04, 1e+05] | 2.323 | 7.603 | 0.216 | 0.214 |
| [1e+05, 1e+06] | 2.793 | 11.243 | 0.214 | 0.215 |
| [1e+06, 1e+07] | 2.984 | 15.071 | 0.194 | 0.200 |

Pente par décade de ⟨G²⟩/⟨masse⟩ : ζ +0.054, W_δ +0.149 (W prédit ≈ δ = 0.1 de plus que ζ ; la pente résiduelle de ζ est le facteur logarithmique). La translation de la grille (β = 0,4 au lieu de 1/2, mêmes poids ζ) ne change pas le rapport : la position des frontières est aveugle.

**Relecture critique.** Le rapport ⟨G²⟩/⟨Dg⟩ coïncide dans ζ et W_δ à 1 % près : ce n'est PAS une loi observée. Dans une cellule de largeur logarithmique π/T, le poids du témoin est celui de ζ² multiplié par le facteur presque constant n^δ + n^{−δ} ; le fond aussi ; G et √Dg sont donc multipliés par le même facteur. Le rapport est invariant par construction et ne teste rien. Toute identité locale de cellule homogène de degré 0 en le poids est satisfaite par le témoin.

## D. Diagonale arithmétique Σ_{n ≤ x} w(n)²

| monde | exposant de Σ w² sur [10⁴, 10⁷] | prédit 1 + 2δ | Σ w²/(x log x) à 10⁷ |
|---|---|---|---|
| ζ | 1.0078 (après division par log x) | 1.00 | 0.9377 |
| W_0.05 | 1.0601 (après division par log x) | 1.10 | 6.3796 |
| W_0.1 | 1.1710 (après division par log x) | 1.20 | 21.7649 |
| W_0.2 | 1.3974 (après division par log x) | 1.40 | 432.4414 |
| W_0.3 | 1.6034 (après division par log x) | 1.60 | 9519.8832 |
| W_0.4 | 1.8041 (après division par log x) | 1.80 | 213466.2020 |

Dans ζ, Σ_{n≤x} Λ(n)² ≤ ψ(x)·log x ≤ (log 4 + 4)·x·log x : compilé, inconditionnel (`RemainderEnergy.lean`). La diagonale arithmétique est critique depuis les premiers seuls ; dans W_δ elle porte x^{1+2δ}, avec w² ≥ 4Λ², égalité ⟺ δ = 0 (compilé).

## E. Rigidité conjointe : quelle identité tient à δ = 0 et cesse à δ > 0

Pour chaque hauteur et décade, l'énergie de cellule rapportée au fond se factorise exactement :

  I = ⟨G²⟩/(⟨masse⟩·log x) = [⟨G²⟩/⟨Dg⟩] × [⟨Dg⟩/(⟨masse⟩·log x)] = Tr × Dw

I : exposant ponctuel à la résolution π/T (θ* lu en cellule) ; Tr : transfert énergie → diagonale (homogène de degré 0 en le poids) ; Dw : taille du poids rapportée au fond (diagonale arithmétique, ≤ 1 + o(1) dans ζ car Λ(n) ≤ log n, compilé). Contrôle de Cramér : ensemble aléatoire, n retenu avec probabilité 1/log n, poids log n.

| j | décade | ζ : I, Tr, Dw | W_0,1 : I, Tr, Dw | W_0,3 : I, Tr, Dw | Cramér : I, Tr, Dw |
|---|---|---|---|---|---|
| 30 | 10^4 | 0.142, 0.137, 1.037 | 0.445, 0.130, 3.420 | 3.368, 0.122, 27.656 | 0.574, 0.549, 1.045 |
| 30 | 10^5 | 0.179, 0.174, 1.031 | 0.694, 0.168, 4.124 | 8.767, 0.159, 54.989 | 0.700, 0.679, 1.031 |
| 30 | 10^6 | 0.178, 0.173, 1.027 | 0.881, 0.175, 5.037 | 17.817, 0.164, 108.825 | 1.015, 0.988, 1.028 |
| 100 | 10^4 | 0.224, 0.216, 1.038 | 0.734, 0.214, 3.429 | 5.803, 0.208, 27.841 | 0.820, 0.783, 1.048 |
| 100 | 10^5 | 0.221, 0.214, 1.031 | 0.888, 0.215, 4.121 | 11.626, 0.212, 54.863 | 0.803, 0.778, 1.031 |
| 100 | 10^6 | 0.199, 0.194, 1.026 | 1.007, 0.200, 5.041 | 20.629, 0.189, 109.074 | 0.804, 0.783, 1.027 |
| 300 | 10^4 | 0.355, 0.342, 1.039 | 1.164, 0.339, 3.433 | 9.232, 0.331, 27.891 | 0.941, 0.898, 1.049 |
| 300 | 10^5 | 0.315, 0.306, 1.031 | 1.260, 0.305, 4.124 | 16.764, 0.305, 54.985 | 0.840, 0.814, 1.031 |
| 300 | 10^6 | 0.211, 0.206, 1.027 | 1.012, 0.201, 5.039 | 20.660, 0.190, 108.981 | 0.940, 0.915, 1.028 |

Lecture : Tr est du même ordre dans ζ, W_0,1 et W_0,3 (invariance de degré 0) ; c'est Dw — la taille exacte du poids rapportée au fond — qui croît comme x^δ dans le témoin et reste ≈ 1 dans ζ. Dans le contrôle de Cramér, Tr ≈ 1 : à la résolution de la Tour, les vrais premiers sont nettement plus réguliers que le hasard (Tr ζ < Tr Cramér), et cette sous-variance est portée par les zéros, pas par le poids.

### Cellules sous-premières (masse Li < 1), hauteur T_300

Cellules de [10, 10⁴] : 1191 ; masse Li < 1 : 829 ; parmi elles, 0 premier : 0.783, 1 premier : 0.198, ≥ 2 : 0.019 ; Poisson de même masse : 0.804, 0.155, 0.041. Quand la masse moyenne passe sous 1, le fond ne dit plus quelle cellule contient l'événement ; c'est le reste qui porte toute la discrétisation (aucun exposant n'y est lu : lecture de comptage, aveugle à β).

## Verdict

* A, B : verdict 2 (séparation empirique). Exposant quadratique ζ ≈ 1, W_δ ≈ 1 + 2δ ; croisés de hauteurs distinctes éteints en moyenne (≈ 5 %) ; croisé miroir non éteint, à l'échelle critique e^U ; l'excès e^{(1+2δ)U} est porté diagonalement par le seul membre 1/2 + δ du paquet.
* C, E : l'énergie de cellule rapportée au fond se factorise en Tr (transfert) × Dw (taille du poids). Tr est invariant par le témoin (homogène de degré 0, aucune loi testée) ; Dw sépare : ≈ 1 dans ζ, croissance x^δ dans W_δ. L'identité conjointe qui tient à δ = 0 et cesse à δ > 0 est « Dw borné », c'est-à-dire la taille exacte du poids (Λ(n) ≤ log n, Σ Λ² ≤ ψ·log x) — compilée.
* Ce qui manque pour le verdict 4 : « Tr borné à toutes les résolutions π/T ». Avec Dw borné (compilé), cela donnerait l'énergie critique de cellule, donc la borne quadratique critique. Mais Tr porte toute la difficulté : sous forme critique, la variance des premiers en intervalles courts n'est connue classiquement que sous RH (Selberg) ; et le témoin ne peut pas réfuter une loi sur Tr (invariance). Le test qui manque est un monde à poids de taille exacte (Dw borné) ET à membres hors ligne : seul un tel monde peut dire si Tr lit autre chose que l'échelle. Non construit.

Temps : 5.9 s.
