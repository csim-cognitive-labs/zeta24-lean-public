"""E195 — première fenêtre de contacts acquis (premier zéro certifié), marge admissible du complément contre le signal
d'un groupe d'arrivée bas HYPOTHÉTIQUE (observation, hors Lean ; zéros d'Odlyzko, queue au-delà du 5000e estimée par
N(T)). Objets de `Terminal/LocalWindowTransmission.lean` : x_r = C_{k0+r}(z1) = exp((arctan(T1/β1) + kπ)/T1), terme lissé
−x^ρ/(ρ(ρ+1)) avec conjugués, marge = budget(T2)·Σ|λ_r|x_r, budget(H) = Σ_{|γ|>H} 1/|ρ(ρ+1)|.
Condition NÉCESSAIRE de séparation (même avec A = 0) : ‖Σλ F‖ > marge ; on mesure sup sur λ de ‖Σλ F‖/(Σ|λ|x) =
max_r |F(x_r)|/x_r contre budget(T2)."""
import os, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
Z = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))[:5000]
T1, T2 = Z[0], Z[1]
def w(rho): return abs(1 / (rho * (rho + 1)))
# budget(T2) : zéros connus au-dessus de T2 (conjugués compris : facteur 2) + queue par N'(T) = log(T/2π)/(2π)
known = 2 * sum(w(complex(0.5, g)) for g in Z if g > T2 + 1e-12)
Tc = Z[-1]; tail = 2 * sum(math.log(t / (2 * math.pi)) / (2 * math.pi) / (t * t) * 1.0 for t in np.arange(Tc, 2e6, 1.0))
tail += 2 * math.log(2e6 / (2 * math.pi)) / (2 * math.pi) / 2e6
budget = known + tail
print(f"T1={T1:.6f} T2={T2:.6f} budget(T2) ≈ {budget:.5f} (connus {known:.5f}, queue estimée {tail:.5f})")
phi = math.atan(T1 / 0.5)
for m in (12, 24, 36):
    xs = [math.exp((phi + k * math.pi) / T1) for k in range(m)]
    for beta in (0.45, 0.3, 0.1):
        best = 0.0
        for x in xs:
            F = 0.0
            for b in (beta, 1 - beta):
                rho = complex(b, T2)
                F += 2 * (-(x ** rho) / (rho * (rho + 1))).real
            best = max(best, abs(F) / x)
        print(f"m={m} (x ≤ {xs[-1]:.3g}) β_l={beta}: max |F|/x = {best:.5f} ; rapport à budget(T2) = {best / budget:.3f}"
              f" ; séparation possible (condition nécessaire) : {'OUI' if best > budget else 'NON'}")
