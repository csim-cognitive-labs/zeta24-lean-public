#!/usr/bin/env python3
"""
E077 — la Tour comme spirale logarithmique x^ρ/ρ et le critère de l'auteur
« le rayon k est celui dont l'ordonnée devient 0 puis négative » (2026-09-23).

Zéros : Odlyzko zeros1, 300 premiers zéros publiés (β = 1/2).  Aucun zéro synthétique.
Statut : VÉRIFICATION.  Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋
(= K_HIST 15/15, E075).  Les premiers n'entrent dans aucun candidat.

Objet : la spirale S_z(x) = x^ρ/ρ = (x^β/|ρ|)·exp(i(T log x − φ)), x > 0 réel (axe algébrique),
tracée dans le plan complexe.  Ordonnée y(x) = Im S_z(x) = (x^β/|ρ|)·sin(T log x − φ).
Le critère de l'auteur est traduit littéralement : l'ordonnée est nulle puis négative,
c'est-à-dire une traversée DESCENDANTE de l'axe réel (y > 0 avant, y = 0 sur l'axe, y < 0 après).

Parties :
  A. algèbre exacte (sympy) : zéros, signe par anneau, traversées descendantes, extrema (P3).
  B. contrôle numérique de A sur 300 zéros.
  C. parité de k_ref (300) et de K_HIST (15) : le critère est une condition de parité.
  D. représentation par anneaux (tours complets de 2π) : anneau d'entrée, position du rayon d'entrée.
  E. sélections « première/dernière traversée descendante » autour d'échelles intrinsèques (sans premier).
  F. courbe cumulée Σ_{j≤n} x^{ρ_j}/ρ_j : traversées descendantes dans la cellule d'entrée.
"""
import math, os, sys, collections
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e077_spiral_axis_crossing_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
assert len(pub) == 300
K_HIST = {1: 4, 2: 10, 3: 14, 4: 22, 5: 26, 6: 33, 7: 37, 8: 42, 9: 50, 10: 53,
          11: 60, 12: 66, 13: 70, 14: 74, 15: 81}
BETA = 0.5
N = 300

LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]
def p(i): return PRIMES[i - 1]

def phi(T): return math.atan(T / BETA)
def k_of_x(T, x): return math.floor((T * math.log(x) - phi(T)) / math.pi)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)

T = np.array(pub)
PHI = np.arctan(T / BETA)
ABSRHO = np.sqrt(BETA**2 + T**2)
K_REF = np.array([k_of_x(pub[n-1], p(n+1)) for n in range(1, N+1)])
PMIN = np.array([p(n+1) for n in range(1, N+1)], dtype=float)
assert all(K_REF[n-1] == K_HIST[n] for n in range(1, 16))

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E077 — la Tour comme spirale logarithmique x^ρ/ρ ; critère « ordonnée 0 puis négative » (Odlyzko zeros1, 300 zéros publiés, β = 1/2)")
P()
P("Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15). Aucun premier dans les candidats.")
P()

# ------------------------------------------------------------------ A. algèbre exacte
P("## A. Algèbre exacte de la spirale (sympy)")
P()
x, u, beta, TT, ph = sp.symbols('x u beta T phi', positive=True)
k = sp.symbols('k', integer=True)
S = sp.exp(beta*u)/sp.sqrt(beta**2+TT**2) * sp.exp(sp.I*(TT*u - ph))   # u = log x
y = sp.im(S).simplify()            # ordonnée
xr = sp.re(S).simplify()           # abscisse
P(f"- S(u) = x^ρ/ρ avec u = log x : abscisse Re S = {sp.simplify(xr)}, ordonnée Im S = {sp.simplify(y)}.")
# zéros de l'ordonnée
uk = (ph + k*sp.pi)/TT
P(f"- Im S = 0 ⟺ sin(T u − φ) = 0 ⟺ u = (φ + kπ)/T ⟺ x = C_k. Vérification : Im S(u_k) = {sp.simplify(y.subs(u, uk))}.")
# dérivée de l'ordonnée au rayon : signe de la traversée
dy = sp.diff(y, u)
dy_at = sp.simplify(dy.subs(u, uk))
P(f"- d(Im S)/du en u_k = {dy_at} = (−1)^k · T·C_k^β/|ρ| : la traversée est MONTANTE (0 puis positif) si k est pair, DESCENDANTE (0 puis négative) si k est impair, pour x croissant.")
P("- Pour x décroissant, les rôles s'échangent (descendante ⟺ k pair). Pour le zéro conjugué ρ̄ (T < 0), les rôles s'échangent aussi.")
# signe sur l'anneau
P("- Sur l'anneau (C_k, C_{k+1}) : Im S = (x^β/|ρ|)·(−1)^k·sin(T u − φ − kπ) avec T u − φ − kπ ∈ (0, π) : signe (−1)^k constant.")
# extrema de l'abscisse (P3)
dxr = sp.simplify(sp.diff(xr, u))
P(f"- d(Re S)/du = {dxr} ; d(Re S)/dx = Re(x^(ρ−1)) = x^(β−1) cos(T log x) : extrema de l'abscisse à T log x = π/2 + jπ, indépendants de β et de φ (P3 exact).")
u_mid = (ph + sp.pi/2 + k*sp.pi)/TT
P(f"- Re S aux mi-rayons M_k = exp((φ+π/2+kπ)/T) : {sp.simplify(xr.subs(u, u_mid))} (P3 exact : la contribution de la paire à ψ s'annule exactement).")
# décalage extremum/rayon
P("- Décalage log entre le rayon C_k et l'extremum suivant de Re S : (π/2 + kπ − φ − kπ)/T = (π/2 − φ)/T = atan(β/T)/T (P3 exact).")
P("- Module |S| = x^β/|ρ| strictement croissant : la spirale est logarithmique (log|S| = β·u − log|ρ|, arg S = T·u − φ, donc log|S| = (β/T)·arg S + const).")
P("- CONSÉQUENCE : l'ensemble des traversées descendantes est {C_k : k impair} (x croissant). Le critère « 0 puis négatif » est une condition de PARITÉ sur k, invariante par k ↦ k+2 ; il ne distingue aucune traversée descendante d'une autre.")
P()

# ------------------------------------------------------------------ B. contrôle numérique
P("## B. Contrôle numérique de A sur 300 zéros")
P()
def S_of(n, xx):
    Tn = pub[n-1]; return (xx**BETA/ABSRHO[n-1]) * np.exp(1j*(Tn*np.log(xx) - PHI[n-1]))
maxim = 0.0; sign_ok = 0; tot = 0
for n in range(1, N+1):
    Tn = pub[n-1]
    for kk in (int(K_REF[n-1]), int(K_REF[n-1])+1, 0, 7, 101):
        c = ray(Tn, kk); eps = 1e-6 * c
        maxim = max(maxim, abs(S_of(n, c).imag)/abs(S_of(n, c)))
        before = S_of(n, c - eps).imag; after = S_of(n, c + eps).imag
        tot += 1
        if kk % 2 == 1 and before > 0 > after: sign_ok += 1
        if kk % 2 == 0 and before < 0 < after: sign_ok += 1
P(f"- max |Im S|/|S| aux rayons testés : {maxim:.2e} ; sens de traversée conforme à la parité : {sign_ok}/{tot}.")
P()

# ------------------------------------------------------------------ C. parité
P("## C. Parité de l'indice d'entrée k_ref (critère de l'auteur = traversée descendante ⟺ k impair)")
P()
odd300 = int(np.sum(K_REF % 2 == 1)); even300 = N - odd300
odd15 = [n for n in range(1, 16) if K_HIST[n] % 2 == 1]
even15 = [n for n in range(1, 16) if K_HIST[n] % 2 == 0]
P(f"- 300 zéros : k_ref impair (rayon d'entrée = traversée descendante, x croissant) {odd300}/300 ; pair (traversée montante) {even300}/300.")
P(f"- 15 états historiques K_HIST : k impair pour les zéros {odd15} ({len(odd15)}/15) ; k pair pour {even15} ({len(even15)}/15).")
P(f"- Dernier rayon C⁺ = C_(k+1) : parité opposée ; descendante en C⁺ dans {even300}/300.")
# runs / structure de la parité
par = (K_REF % 2).tolist()
runs = 1 + sum(1 for i in range(1, N) if par[i] != par[i-1])
P(f"- Suite des parités de k_ref (n = 1..300) : {runs} plages consécutives ; aucune loi de parité.")
P("- La position de p_{n+1} dans sa cellule est uniforme (E075) ; la parité de k_ref est celle de ⌊(T log p_{n+1} − φ)/π⌋, fixée par p_{n+1} seul.")
P()

# ------------------------------------------------------------------ D. anneaux (tours complets)
P("## D. Représentation par anneaux (un anneau = un tour complet de 2π de la spirale)")
P()
P("Anneau j := {x : T log x − φ ∈ [2πj, 2π(j+1))}. Chaque anneau contient exactement deux rayons : C_(2j) (traversée montante) puis C_(2j+1) (traversée descendante).")
J_REF = K_REF // 2
pos_in_ring = K_REF % 2   # 0 = montante, 1 = descendante
P(f"- Anneau d'entrée j_ref = ⌊k_ref/2⌋ : min {J_REF.min()}, médiane {int(np.median(J_REF))}, max {J_REF.max()}.")
P(f"- Rayon d'entrée dans son anneau : montante (C_(2j)) {int(np.sum(pos_in_ring==0))}/300, descendante (C_(2j+1)) {int(np.sum(pos_in_ring==1))}/300.")
P("- Le critère de l'auteur, appliqué à l'anneau d'entrée, choisirait C_(2j+1) : correct dans exactement les cas k_ref impair ci-dessus ; l'anneau j lui-même n'est fixé par aucun critère de signe.")
P()
# j_ref vs échelles intrinsèques
Z1, Z15, Z300 = 0, 14, 299
for idx in (Z1, Z15, Z300):
    n = idx+1; Tn = pub[idx]
    P(f"- Z{n} : T = {Tn:.3f}, k_ref = {K_REF[idx]}, anneau j_ref = {J_REF[idx]}, rayon d'entrée {'descendant' if pos_in_ring[idx] else 'montant'}, C⁻ = {ray(Tn, int(K_REF[idx])):.3f}, p_(n+1) = {int(PMIN[idx])}, |S(C⁻)| = {ray(Tn, int(K_REF[idx]))**BETA/ABSRHO[idx]:.4f}.")
P()

# ------------------------------------------------------------------ E. sélections sous le critère
P("## E. Sélections « traversée descendante » autour d'échelles intrinsèques (sans premier)")
P()
P("Pour chaque échelle x₀(z) sans premier, candidat = première traversée descendante après x₀ (k impair minimal avec C_k > x₀) ou dernière avant x₀ ; idem pour montante (k pair).")
P("Colonnes : hits/300 (k_cand = k_ref), hits/15, k_cand − k_ref moyenne ± écart-type, quantiles 0/50/100.")
P()
scales = {
    "x₀ = 1 (début de l'axe)": lambda i: 1.0,
    "x₀ = e": lambda i: math.e,
    "x₀ = 2π": lambda i: 2*math.pi,
    "x₀ = T": lambda i: pub[i],
    "x₀ = |ρ|": lambda i: ABSRHO[i],
    "x₀ = T/2π": lambda i: pub[i]/(2*math.pi),
    "x₀ = T/π": lambda i: pub[i]/math.pi,
    "x₀ = T²": lambda i: pub[i]**2,
    "x₀ = |ρ|^{1/β} = |ρ|² (point où |S| = 1)": lambda i: ABSRHO[i]**(1/BETA),
    "x₀ = |ρ|^{2/β} = |ρ|⁴ (|S| = |ρ|)": lambda i: ABSRHO[i]**(2/BETA),
    "x₀ = exp(φ/T)·e^{2π/T} (fin du premier anneau)": lambda i: math.exp((PHI[i]+2*math.pi)/pub[i]),
    "x₀ = (T/2π)·log(T/2π) (échelle de résolution)": lambda i: max(1.0, (pub[i]/(2*math.pi))*math.log(max(pub[i]/(2*math.pi), 1.0001))),
    "x₀ = solution de x/log x = T/2π": None,
}
def solve_xlogx(c):
    if c <= math.e: return None
    lo, hi = math.e, 1e9
    for _ in range(200):
        mid = (lo+hi)/2
        if mid/math.log(mid) < c: lo = mid
        else: hi = mid
    return lo
rows = []
def score(kc):
    kc = np.array(kc, dtype=float); ok = ~np.isnan(kc)
    d = kc[ok] - K_REF[ok]
    hits = int(np.sum(d == 0)); hits15 = int(np.sum(d[:15] == 0)) if ok[:15].all() else int(np.sum((kc[:15]-K_REF[:15]) == 0))
    if len(d) == 0: return f"0/0 | 0/15 | — | —"
    return f"{hits}/{int(ok.sum())} | {hits15}/15 | {d.mean():.1f} ± {d.std():.1f} | {d.min():.0f}/{np.median(d):.0f}/{d.max():.0f}"
for name, f in scales.items():
    for sense, want in (("descendante", 1), ("montante", 0)):
        for which in ("première après", "dernière avant"):
            kc = []
            for i in range(N):
                x0 = f(i) if f is not None else solve_xlogx(pub[i]/(2*math.pi))
                if x0 is None or x0 <= 0: kc.append(np.nan); continue
                r = (pub[i]*math.log(x0) - PHI[i])/math.pi
                if which == "première après":
                    kk = math.floor(r) + 1
                    if kk % 2 != want: kk += 1
                else:
                    kk = math.ceil(r) - 1
                    if kk % 2 != want: kk -= 1
                kc.append(kk)
            rows.append((f"{name} — {which}, traversée {sense}", score(kc)))
P("| échelle et sélection | hits/300 | hits/15 | k_cand − k_ref | 0/50/100 % |")
P("|---|---|---|---|---|")
best = 0
for name, sc in rows:
    P(f"| {name} | {sc} |")
    best = max(best, int(sc.split('/')[0]))
P()
P(f"- Meilleure sélection : {best}/300. Aucune n'atteint 15/15 ni 300/300.")
P()


# ------------------------------------------------------------------ E2. taille de la spirale au rayon d'entrée
P("## E2. Taille de la spirale au rayon d'entrée : |S(C⁻)| = C⁻^β/|ρ| (anneau où la spirale atteint une taille donnée)")
P()
MOD = np.array([ray(pub[i], int(K_REF[i]))**BETA/ABSRHO[i] for i in range(N)])
P(f"- |S(C⁻)| sur 300 zéros : min {MOD.min():.4f}, médiane {np.median(MOD):.4f}, max {MOD.max():.4f} ; sur les 15 historiques : min {MOD[:15].min():.4f}, max {MOD[:15].max():.4f}.")
P(f"- Rapport |S(C⁺)|/|S(C⁻)| = exp(βπ/T) : min {np.exp(BETA*math.pi/T).min():.5f}, max {np.exp(BETA*math.pi/T).max():.5f} (variation de taille sur une cellule, ≪ étalement de |S(C⁻)|).")
best_c, best_h = None, -1
for c in np.linspace(MOD.min(), MOD.max(), 4001):
    hits = 0
    for i in range(N):
        r = (pub[i]*math.log((c*ABSRHO[i])**(1/BETA)) - PHI[i])/math.pi
        if math.floor(r) + 1 == K_REF[i]: hits += 1
    if hits > best_h: best_h, best_c = hits, c
P(f"- Sélection « premier rayon où |S| ≥ c », c constant optimisé sur les 300 zéros : meilleur c = {best_c:.4f}, hits {best_h}/300.")
P("- Une constante c fixe l'échelle x₀ = (c|ρ|)^{1/β}, fonction de T seul : l'étalement de |S(C⁻)| montre qu'aucune taille de spirale ne marque l'entrée.")
P()
# ------------------------------------------------------------------ F. courbe cumulée
P("## F. Courbe cumulée Σ_{j≤n} x^{ρ_j}/ρ_j : traversées descendantes de son ordonnée")
P()
P("Ordonnée cumulée Y_n(x) = Σ_{j≤n} (x^β/|ρ_j|)·sin(T_j log x − φ_j). On compte ses traversées descendantes dans la cellule d'entrée [C⁻, C⁺] de z_n et dans toutes les cellules de [2, 4000].")
XMIN, XMAX = 2.0, 4000.0
npts = int((math.log(XMAX)-math.log(XMIN)) / (math.pi/pub[-1]) * 40)
LX = np.linspace(math.log(XMIN), math.log(XMAX), npts)
X = np.exp(LX)
in_cell = 0; n_cross_in = []; frac_cells_with = []; n_tested = 0
for n in range(1, N+1):
    Tn = pub[n-1]; kr = int(K_REF[n-1])
    cm, cp = ray(Tn, kr), ray(Tn, kr+1)
    if cp > XMAX or cm < XMIN: continue
    n_tested += 1
    Y = np.zeros_like(X)
    for j in range(n):
        Y += (X**BETA/ABSRHO[j]) * np.sin(pub[j]*LX - PHI[j])
    down = np.where((Y[:-1] > 0) & (Y[1:] <= 0))[0]
    xd = X[down]
    c_in = int(np.sum((xd >= cm) & (xd < cp)))
    n_cross_in.append(c_in)
    if c_in > 0: in_cell += 1
    # fraction of all cells of [2,4000] having ≥1 descending crossing
    kk_all = np.floor((Tn*np.log(xd) - PHI[n-1])/math.pi).astype(int)
    kmin, kmax = k_of_x(Tn, XMIN)+1, k_of_x(Tn, XMAX)-1
    cells_with = len(set(kk_all.tolist()) & set(range(kmin, kmax+1)))
    frac_cells_with.append(cells_with / max(1, kmax-kmin+1))
n_cross_in = np.array(n_cross_in); frac_cells_with = np.array(frac_cells_with)
P(f"- Zéros testés (cellule d'entrée dans [2,4000]) : {n_tested}. Cellule d'entrée contenant ≥ 1 traversée descendante de Y_n : {in_cell}/{n_tested} ; nombre de traversées dans la cellule d'entrée : moyenne {n_cross_in.mean():.2f}, min {n_cross_in.min()}, max {n_cross_in.max()}.")
P(f"- Fraction des cellules de [2,4000] contenant ≥ 1 traversée descendante de Y_n : moyenne {frac_cells_with.mean():.3f}, min {frac_cells_with.min():.3f}, max {frac_cells_with.max():.3f}.")
P(f"- La cellule d'entrée contient une traversée descendante de Y_n dans {in_cell/n_tested:.3f} des cas, contre {frac_cells_with.mean():.3f} pour une cellule quelconque : taux du hasard, aucune isolation de la cellule d'entrée par le signe de la courbe cumulée.")
P()

# ------------------------------------------------------------------ G. constats
P("## G. Constats")
P("- La courbe de la Tour est exactement la spirale logarithmique S_z(x) = x^ρ/ρ (module x^β/|ρ|, argument T log x − φ) ; les conclusions P3 (rayons = points réels, annulation exacte de la paire aux mi-rayons, extrema de l'abscisse à T log x = π/2 + jπ, décalage atan(β/T)/T) sont exactes (sympy) et vérifiées numériquement.")
P("- Le critère « ordonnée nulle puis négative » est exactement la condition « k impair » (x croissant). Il est satisfait à tous les rayons impairs de la spirale et n'en distingue aucun.")
P(f"- Sur les états historiques, il est FAUX pour {len(even15)}/15 zéros (rayon d'entrée à traversée montante) ; sur 300 zéros, faux pour {even300}/300.")
P(f"- Aucune sélection de traversée descendante ou montante autour d'une échelle intrinsèque n'atteint 15/15 (meilleure {best}/300).")
P(f"- La taille de la spirale au rayon d'entrée |S(C⁻)| est confinée dans [{MOD.min():.3f}, {MOD.max():.3f}] mais cette bande couvre jusqu'à {int(np.max(np.log(MOD.max()/MOD.min())/(BETA*math.pi/T)))} cellules ; la meilleure constante donne {best_h}/300.")
P("- Le chaînon manquant reste la position A(z) sur l'axe (E076) ; le signe de l'ordonnée de la spirale n'ajoute aucune condition géométrique qui fixe k.")
P()
P("STATUS = VERIFICATION")
open(OUT, "w").write("\n".join(out) + "\n")
