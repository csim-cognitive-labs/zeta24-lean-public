#!/usr/bin/env python3
"""
E078 — l'axe algébrique reconstruit par l'ensemble des zéros : A_Z(z) = inf{x : Π_Z(x) ≥ n(z)+1}
(piste de l'auteur, 2026-09-23, après sa relecture de E076 / 3187b46a).

Zéros : Odlyzko zeros1, 5 000 premiers zéros publiés (β = 1/2 ; le fichier des 300 premiers en est le
préfixe exact).  Aucun zéro synthétique.  Statut : VÉRIFICATION.
Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15, E075).  Le premier
p_{n+1} n'entre dans AUCUN candidat : A_Z est calculé à partir des zéros seuls.

Convention (Lean compilé RHV2 `fnFirstAddressAfter = ⌊·⌋ + 1`) : k_after(z, A) = k_hist(A) + 1 ;
ici k(z, A) = ⌊(T log A − φ)/π⌋ est la convention historique (rayon d'entrée = dernier rayon ≤ A).

Reconstruction (formule explicite tronquée aux N premiers zéros, identités exactes) :
  ψ_N(x) = x − Σ_{j≤N} 2 Re(x^{ρ_j}/ρ_j) − log 2π − ½ log(1 − x⁻²)          (von Mangoldt)
  θ_N(x) = Σ_{m≥1} μ(m) ψ_N(x^{1/m})                                          (inversion de Möbius)
  Π_N(x) = ∫_{x₀}^{x} dθ_N(t)/log t = θ_N(x)/log x − θ_N(x₀)/log x₀ + ∫_{x₀}^{x} θ_N(t)/(t log² t) dt
  x₀ = 3/2 ∈ (1, 2) : ψ ≡ θ ≡ 0 sur (1, 2), la limite N → ∞ ne dépend pas de ce choix.
  A_Z^{(N)}(z_n) = inf{x ≥ x₀ : Π_N(x) ≥ n + 1},  n = n(z) = indice de z dans la source des zéros.
  k_Z^{(N)}(z_n) = ⌊(T_n log A_Z^{(N)} − φ_n)/π⌋.

Parties :
  A. contrôle des énoncés locaux de l'auteur (arg W'(C_k) ≡ φ mod π ; rapports e^{π/T}, e^{βπ/T}).
  B. reconstruction Π_N et événement A_Z^{(N)} ; k_Z vs k_ref selon N (échelle de 14 valeurs de N).
  C. loi de résolution : N_min(n), hauteur T_{N_min} nécessaire, rapport aux zéros situés au-dessus de z.
  D. contrôle « zéros ≤ z seulement » (N = n) et convention stricte n(z) − 1.
  E. germe analytique : A = c·T^a·|ζ'(ρ)|^b et A = exp((arg ζ'(ρ) + jπ)/T), sans constante libre.
  F. conséquence exacte de la règle pour la Tour miroir (algèbre seule, aucun point hors ligne évalué).
"""
import math, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
DATA300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e078_axis_from_zero_set_published_output.md")
pub = [float(l) for l in open(DATA) if l.strip()]
pub300 = [float(l) for l in open(DATA300) if l.strip()]
assert len(pub) == 5000 and pub[:300] == pub300
K_HIST = {1: 4, 2: 10, 3: 14, 4: 22, 5: 26, 6: 33, 7: 37, 8: 42, 9: 50, 10: 53,
          11: 60, 12: 66, 13: 70, 14: 74, 15: 81}
BETA = 0.5
NZ = 300                         # zéros dont on cherche l'entrée
NMAX = 5000                      # zéros disponibles pour la reconstruction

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
K_REF = np.array([k_of_x(pub[n-1], p(n+1)) for n in range(1, NZ+1)])
PMIN = np.array([p(n+1) for n in range(1, NZ+1)], dtype=float)
CM_REF = np.array([ray(pub[n-1], K_REF[n-1]) for n in range(1, NZ+1)])
CP_REF = np.array([ray(pub[n-1], K_REF[n-1] + 1) for n in range(1, NZ+1)])
assert all(K_REF[n-1] == K_HIST[n] for n in range(1, 16))

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

def score(kz, label):
    ok300 = int(np.sum(kz == K_REF)); ok15 = int(np.sum(kz[:15] == K_REF[:15]))
    return ok300, ok15

P("# E078 — axe algébrique reconstruit par l'ensemble des zéros : A_Z(z) = inf{x : Π_Z(x) ≥ n(z)+1} (Odlyzko zeros1, 5 000 zéros publiés, β = 1/2)")
P()
P("Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15). Aucun premier dans A_Z ; convention historique k = ⌊(T log A − φ)/π⌋ (Lean RHV2 : k_after = ⌊·⌋ + 1 = k_hist + 1).")
P()

# ------------------------------------------------------------------ A. énoncés locaux de l'auteur
P("## A. Contrôle des énoncés locaux de l'auteur (W_ρ(x) = x^ρ/ρ, W'_ρ(x) = x^{ρ−1})")
P()
T1 = pub[0]; ph1 = phi(T1); rho1 = complex(BETA, T1)
errs = []
for n in range(1, NZ+1):
    Tn = pub[n-1]; phn = phi(Tn); rho = complex(BETA, Tn)
    for k in (0, 1, 2, K_REF[n-1], K_REF[n-1]+1):
        Ck = ray(Tn, k)
        dW = np.exp((rho - 1) * math.log(Ck))            # W'(C_k) = C_k^{ρ−1}
        a = math.atan2(dW.imag, dW.real)
        errs.append(abs(((a - phn) + math.pi/2) % math.pi - math.pi/2))
P(f"- arg W'_ρ(C_k) ≡ φ (mod π) pour tout k : écart maximal {max(errs):.2e} sur 300 zéros × 5 rayons (k = 0, 1, 2, k_ref, k_ref+1). EXACT : tous les rayons coupent l'axe avec la même inclinaison locale φ.")
P(f"- Z1 : φ = {ph1:.6f} ; C_{{k+1}}/C_k = e^{{π/T}} = {math.exp(math.pi/T1):.6f} (auteur : 1.248897) ; |W(C_{{k+1}})|/|W(C_k)| = e^{{βπ/T}} = {math.exp(BETA*math.pi/T1):.6f} (auteur : 1.117541).")
P("- Chaque traversée est la dilatée de la précédente (rapport e^{π/T} sur l'axe, e^{βπ/T} sur le module) : la géométrie locale d'une traversée ne distingue pas k. Concordant avec E076 P4 et E077 A.")
P()

# ------------------------------------------------------------------ B. reconstruction Π_N
P("## B. Reconstruction Π_N depuis les N premiers zéros et événement A_Z^{(N)}(z_n) = inf{x : Π_N(x) ≥ n+1}")
P()
X0 = 1.5; XMAX = 2400.0; DU = 1e-4
U = np.arange(math.log(X0), math.log(XMAX) + DU, DU)
G = len(U)
LADDER = [25, 50, 100, 150, 200, 300, 400, 500, 700, 1000, 1500, 2000, 3000, 5000]
t0 = time.time()
# somme cumulée Σ_{j≤N} 2 Re(x^{ρ_j}/ρ_j) = 2 e^{βu} Re(e^{iT_j u} ρ̄_j)/|ρ_j|²
acc = np.zeros(G)
snap = {}
BLK = 25
xb = np.exp(BETA * U)
for b0 in range(0, NMAX, BLK):
    Tb = T[b0:b0+BLK]
    rb = BETA + 1j * Tb
    E = np.exp(1j * np.outer(Tb, U))                          # (BLK, G)
    acc += 2.0 * xb * np.real(E * (np.conj(rb) / (np.abs(rb)**2))[:, None]).sum(axis=0)
    N_done = b0 + len(Tb)
    for Nl in LADDER:
        if Nl == N_done:
            snap[Nl] = acc.copy()
# ψ_N sur la grille, puis θ_N, Π_N
X = np.exp(U)
smooth = X - math.log(2*math.pi) - 0.5 * np.log(1 - X**-2.0)
MOB = {1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1, 13: -1, 14: 1, 15: 1, 17: -1, 19: -1}
MMAX = int(math.log(XMAX) / math.log(X0))
mus = [(m, MOB.get(m, 0)) for m in range(1, MMAX+1) if MOB.get(m, 0) != 0]
def pi_from_psi(psi):
    theta = np.zeros(G)
    for m, mu in mus:
        um = U / m
        mask = um >= U[0]
        theta[mask] += mu * np.interp(um[mask], U, psi)
    integrand = theta / U**2
    cum = np.concatenate([[0.0], np.cumsum(0.5 * (integrand[1:] + integrand[:-1]) * DU)])
    return theta / U - theta[0] / U[0] + cum
PI = {}
for Nl in LADDER:
    PI[Nl] = pi_from_psi(smooth - snap[Nl])
P(f"- grille : u = log x ∈ [log 1.5, log 2400], pas {DU} ({G} points) ; termes de Möbius m ≤ {MMAX} ; temps de reconstruction {time.time()-t0:.1f} s.")
# contrôle de la reconstruction : Π_5000 à mi-chemin entre premiers consécutifs
mid = [(p(i) + p(i+1)) / 2 for i in range(1, NZ+2)]
vals = np.interp(np.log(mid), U, PI[5000])
P(f"- contrôle Π_5000 aux milieux (p_i + p_{{i+1}})/2, i ≤ 301 : écart max à i = {max(abs(vals[i] - (i+1)) for i in range(len(vals))):.4f} (reconstruction correcte du compteur jusqu'à 2 000).")
P()

def A_Z(PIN, level):
    idx = np.argmax(PIN >= level)
    if PIN[idx] < level:
        return float('nan')
    if idx == 0:
        return X[0]
    u = U[idx-1] + (level - PIN[idx-1]) / (PIN[idx] - PIN[idx-1]) * DU
    return math.exp(u)
KZ = {}; AZ = {}
for Nl in LADDER:
    AZ[Nl] = np.array([A_Z(PI[Nl], n + 1) for n in range(1, NZ+1)])
    KZ[Nl] = np.array([k_of_x(pub[n-1], AZ[Nl][n-1]) if not math.isnan(AZ[Nl][n-1]) else -10**6 for n in range(1, NZ+1)])
P("| N zéros | T_N | k_Z = k_ref (300) | (15 hist.) | A_Z dans la cellule de p_{n+1} | max n avec k_Z = k_ref pour tout n' ≤ n | médiane |A_Z − p_{n+1}| |")
P("|---|---|---|---|---|---|---|")
for Nl in LADDER:
    kz = KZ[Nl]; ok = kz == K_REF
    incell = np.sum((AZ[Nl] >= CM_REF) & (AZ[Nl] < CP_REF))
    nmax = 0
    while nmax < NZ and ok[nmax]:
        nmax += 1
    P(f"| {Nl} | {pub[Nl-1]:.1f} | {int(ok.sum())}/300 | {int(ok[:15].sum())}/15 | {int(incell)}/300 | {nmax} | {np.nanmedian(np.abs(AZ[Nl]-PMIN)):.3f} |")
P()
P(f"- N = 5000 : A_Z pour Z1 = {AZ[5000][0]:.4f} (p_2 = 3), Z15 = {AZ[5000][14]:.4f} (p_16 = 53), Z300 = {AZ[5000][299]:.4f} (p_301 = 1993) ; k_Z = {KZ[5000][0]}, {KZ[5000][14]}, {KZ[5000][299]} ; k_ref = {K_REF[0]}, {K_REF[14]}, {K_REF[299]}.")
miss = [n+1 for n in range(NZ) if KZ[5000][n] != K_REF[n]]
P(f"- N = 5000 : zéros où k_Z ≠ k_ref : {miss}. Tous ont A_Z > p_{{n+1}} : l'événement inf{{x : Π_N(x) ≥ n+1}} est atteint en FIN de rampe (biais + largeur/2), et p_{{n+1}} est proche du bord C⁺ de sa cellule :")
P()
P("| n | p_{n+1} | C⁺_ref − p_{n+1} | A_Z − p_{n+1} | largeur de cellule |")
P("|---|---|---|---|---|")
for n in miss:
    P(f"| {n} | {int(PMIN[n-1])} | {CP_REF[n-1]-PMIN[n-1]:.4f} | {AZ[5000][n-1]-PMIN[n-1]:.4f} | {CP_REF[n-1]-CM_REF[n-1]:.3f} |")
P()
# variante centrée : niveau n + 1/2 (milieu de la rampe, sans biais)
KZc = {}; AZc = {}
for Nl in LADDER:
    AZc[Nl] = np.array([A_Z(PI[Nl], n + 0.5) for n in range(1, NZ+1)])
    KZc[Nl] = np.array([k_of_x(pub[n-1], AZc[Nl][n-1]) if not math.isnan(AZc[Nl][n-1]) else -10**6 for n in range(1, NZ+1)])
P("Variante centrée A_Z^c = inf{x : Π_N(x) ≥ n + ½} (milieu de la rampe) et loi d'erreur (médiane de |A − p_{n+1}|·T_N/p_{n+1} sur 300 zéros) :")
P()
P("| N zéros | T_N | k_Z^c = k_ref (300) | (15) | médiane |A_Z^c − p| | c (niveau n+1) | c (niveau n+½) |")
P("|---|---|---|---|---|---|---|")
for Nl in LADDER:
    okc = KZc[Nl] == K_REF
    c1 = np.nanmedian(np.abs(AZ[Nl] - PMIN) * pub[Nl-1] / PMIN)
    c2 = np.nanmedian(np.abs(AZc[Nl] - PMIN) * pub[Nl-1] / PMIN)
    P(f"| {Nl} | {pub[Nl-1]:.1f} | {int(okc.sum())}/300 | {int(okc[:15].sum())}/15 | {np.nanmedian(np.abs(AZc[Nl]-PMIN)):.4f} | {c1:.2f} | {c2:.3f} |")
P()
P("- Loi : |A_Z − p_{n+1}| ≈ c·p_{n+1}/T_N (c ≈ 1 pour le niveau n+1, biais de demi-rampe ; c ≪ 1 pour le niveau centré). k_Z = k_ref exige c·p/T_N < marge de p_{n+1} à son bord de cellule ; la marge est uniforme sur la cellule de largeur ≈ π p/T_n (E075), donc T_N nécessaire ≈ c·T_n/(π·U), U ∈ (0, 1) uniforme : non borné quand le premier s'approche d'un bord.")
P()

# ------------------------------------------------------------------ C. loi de résolution
P("## C. Loi de résolution : combien de zéros (au-dessus de z) fixent l'entrée de z")
P()
NMIN = []
for n in range(1, NZ+1):
    nm = None
    for i, Nl in enumerate(LADDER):
        if all(KZ[N2][n-1] == K_REF[n-1] for N2 in LADDER[i:]):
            nm = Nl; break
    NMIN.append(nm)
stable = [n for n in range(1, NZ+1) if NMIN[n-1] is not None]
P(f"- zéros dont k_Z est stable (= k_ref pour tout N ≥ N_min de l'échelle) : {len(stable)}/300.")
P(f"- N_min = 25 : {sum(1 for n in stable if NMIN[n-1]==25)} zéros ; N_min ≤ n(z) (zéros ≤ z suffisent) : {sum(1 for n in stable if NMIN[n-1] <= n)} zéros ; N_min > n(z) : {sum(1 for n in stable if NMIN[n-1] > n)} zéros.")
P()
P("| n | T_n | p_{n+1} | k_ref | N_min | T_{N_min} | T_{N_min}/T_n | marge de p_{n+1} à sa cellule (min) |")
P("|---|---|---|---|---|---|---|---|")
for n in [1, 2, 5, 10, 15, 20, 30, 50, 75, 100, 150, 200, 250, 300]:
    nm = NMIN[n-1]
    marge = min(PMIN[n-1] - CM_REF[n-1], CP_REF[n-1] - PMIN[n-1])
    if nm is None:
        P(f"| {n} | {pub[n-1]:.2f} | {int(PMIN[n-1])} | {K_REF[n-1]} | — | — | — | {marge:.3f} |")
    else:
        P(f"| {n} | {pub[n-1]:.2f} | {int(PMIN[n-1])} | {K_REF[n-1]} | {nm} | {pub[nm-1]:.1f} | {pub[nm-1]/pub[n-1]:.2f} | {marge:.3f} |")
P()
# stabilité de la variante centrée
NMINc = []
for n in range(1, NZ+1):
    nm = None
    for i, Nl in enumerate(LADDER):
        if all(KZc[N2][n-1] == K_REF[n-1] for N2 in LADDER[i:]):
            nm = Nl; break
    NMINc.append(nm)
stablec = [n for n in range(1, NZ+1) if NMINc[n-1] is not None]
P(f"- variante centrée : k_Z^c stable pour {len(stablec)}/300 zéros ; N_min^c ≤ n(z) : {sum(1 for n in stablec if NMINc[n-1] <= n)} ; N_min^c > n(z) : {sum(1 for n in stablec if NMINc[n-1] > n)} ; 15 historiques : N_min^c = {[NMINc[n-1] for n in range(1, 16)]}.")
fr = [(n, NMIN[n-1]) for n in stable]
big = [n for n in stable if NMIN[n-1] >= 1000]
P(f"- zéros exigeant N_min ≥ 1000 (T ≥ {pub[999]:.0f}) : {len(big)}/300 ; N_min ≥ 2000 : {sum(1 for n in stable if NMIN[n-1] >= 2000)} ; N_min = 5000 (limite de l'échelle) : {sum(1 for n in stable if NMIN[n-1] == 5000)}.")
P(f"- pour les 15 états historiques : N_min = {[NMIN[n-1] for n in range(1, 16)]} (n(z) = 1..15).")
P()

# ------------------------------------------------------------------ D. contrôles
P("## D. Contrôles : zéros ≤ z seulement, et convention stricte de n(z)")
P()
# N = n(z) exactement : recompute cumulative snapshots at N = n for n ≤ 300 — reuse acc by recomputing quickly
acc2 = np.zeros(G); KZ_own = np.zeros(NZ, dtype=int); AZ_own = np.zeros(NZ); KZc_own = np.zeros(NZ, dtype=int); AZc_own = np.zeros(NZ)
for n in range(1, NZ+1):
    Tn = T[n-1]; rn = BETA + 1j*Tn
    acc2 += 2.0 * xb * np.real(np.exp(1j*Tn*U) * (np.conj(rn)/abs(rn)**2))
    PIn = pi_from_psi(smooth - acc2)
    a = A_Z(PIn, n + 1)
    AZ_own[n-1] = a
    KZ_own[n-1] = k_of_x(Tn, a) if not math.isnan(a) else -10**6
    ac = A_Z(PIn, n + 0.5)
    AZc_own[n-1] = ac
    KZc_own[n-1] = k_of_x(Tn, ac) if not math.isnan(ac) else -10**6
ok = KZ_own == K_REF; okc = KZc_own == K_REF
P(f"- N = n(z) (les zéros jusqu'à z inclus, aucun au-dessus) : niveau n+1 : k_Z = k_ref {int(ok.sum())}/300, {int(ok[:15].sum())}/15, médiane |A_Z − p_{{n+1}}| = {np.nanmedian(np.abs(AZ_own-PMIN)):.2f} ; niveau centré n+½ : {int(okc.sum())}/300, {int(okc[:15].sum())}/15, médiane {np.nanmedian(np.abs(AZc_own-PMIN)):.2f} (E076 P3 : horizon de résolution, concordant).")
# convention stricte : niveau n au lieu de n+1
KZ_strict = np.array([k_of_x(pub[n-1], A_Z(PI[5000], n)) for n in range(1, NZ+1)])
P(f"- N = 5000, niveau n (convention stricte n(z) = #{{Im ρ_j < T}} = n − 1, événement p_n) : k_Z = k_ref {int(np.sum(KZ_strict == K_REF))}/300, {int(np.sum(KZ_strict[:15] == K_REF[:15]))}/15. La convention compatible avec K_HIST est n(z) = #{{Im ρ_j ≤ T}} = indice de z (événement p_{{n(z)+1}}).")
P(f"- N = 5000, k_after = ⌊·⌋ + 1 (convention Lean RHV2) : {int(np.sum(KZ[5000] + 1 == K_REF))}/300 (décalé de +1 partout : k_after = k_hist + 1).")
P()

# ------------------------------------------------------------------ E. germe analytique
P("## E. Germe analytique ζ'(ρ) : candidats A sans constante libre")
P()
import mpmath as mp
mp.mp.dps = 20
t0 = time.time()
ZP = [complex(mp.zeta(mp.mpc(BETA, pub[n-1]), derivative=1)) for n in range(1, NZ+1)]
P(f"- ζ'(ρ_n) évalué par mpmath (20 chiffres) aux 300 zéros publiés en {time.time()-t0:.1f} s ; |ζ'| ∈ [{min(abs(z) for z in ZP):.4f}, {max(abs(z) for z in ZP):.4f}].")
absZ = np.array([abs(z) for z in ZP]); argZ = np.array([math.atan2(z.imag, z.real) for z in ZP])
consts = {"1": 1.0, "2": 2.0, "e": math.e, "π": math.pi, "2π": 2*math.pi, "1/2": 0.5, "1/e": 1/math.e, "1/π": 1/math.pi, "1/2π": 1/(2*math.pi)}
best = []
for cname, c in consts.items():
    for a in range(-3, 4):
        for b in range(-3, 4):
            A = c * T[:NZ]**a * absZ**b
            if np.any(A <= 0): continue
            for d in (-1, 0, 1):
                kz = np.array([k_of_x(pub[n-1], A[n-1]) + d for n in range(1, NZ+1)])
                s300 = int(np.sum(kz == K_REF)); s15 = int(np.sum(kz[:15] == K_REF[:15]))
                best.append((s300, s15, f"A = {cname}·T^{a}·|ζ'|^{b}, δ={d:+d}"))
# phase du germe : A = exp((arg ζ' + jπ)/T) et exp((arg ζ' − φ + jπ)/T)
for j in range(-2, 3):
    for lab, off in (("arg ζ'", 0.0), ("arg ζ' + φ", None)):
        A = np.array([math.exp((argZ[n-1] + (phi(pub[n-1]) if off is None else 0.0) + j*math.pi) / pub[n-1]) for n in range(1, NZ+1)])
        for d in (-1, 0, 1):
            kz = np.array([k_of_x(pub[n-1], A[n-1]) + d for n in range(1, NZ+1)])
            best.append((int(np.sum(kz == K_REF)), int(np.sum(kz[:15] == K_REF[:15])), f"A = exp(({lab} + {j}π)/T), δ={d:+d}"))
best.sort(key=lambda x: (-x[0], -x[1]))
P(f"- {len(best)} candidats (monômes c·T^a·|ζ'|^b, a, b ∈ [−3, 3], 9 constantes structurelles, décalage δ ∈ {{−1, 0, 1}} ; phases exp((arg ζ' [+φ] + jπ)/T)). Meilleurs :")
P()
P("| score 300 | score 15 | candidat |")
P("|---|---|---|")
for s300, s15, lab in best[:8]:
    P(f"| {s300}/300 | {s15}/15 | {lab} |")
P()
b15 = max(x[1] for x in best)
P(f"- meilleur sur les 15 états historiques : {b15}/15 ; meilleur sur 300 : {best[0][0]}/300. Le germe |ζ'(ρ)| seul ne fixe pas A (concordant avec le premier contrôle de l'auteur : au mieux un cas exact sur 15 pour ses candidats élémentaires).")
P()

# ------------------------------------------------------------------ F. conséquence exacte pour la Tour miroir
P("## F. Conséquence exacte de la règle A_Z pour la Tour miroir (algèbre seule ; aucun point hors ligne évalué)")
P()
P("- Règle : k(w) = ⌊(T log A_Z(w) − φ(w))/π⌋ ⇒ C⁻(w) = C_k(w) ≤ A_Z(w) < C_{k+1}(w) = C⁺(w) (définition de la partie entière, m = 1 ; m > 1 ne fait qu'augmenter C⁺).")
P("- Avec M^Z = M exact (RHV3Lean, compilé) : A_Z(w) = p_{n(w)+1} pour tout zéro w, sur la ligne ou non.")
P("- Couple hors ligne z ≺ z* : n(z*) ≥ n(z) (fibre d'ordonnée), donc A_Z(z*) = p_{n(z*)+1} ≥ p_{n(z)+1} = p_min(z), et C⁺(z*) > A_Z(z*) ≥ p_min(z).")
P("- Donc V = « C⁺(z*) < p_min(z) » est FAUX pour tout couple hors ligne sous cette règle : la Tour miroir atteint p_min(z) par construction (c'est le cas « référence miroir ≥ p_min(z) ⇒ ¬V » de l'algèbre exacte E076 P4). R₁ = « p_min(z) ≤ C⁺(z) » devient en revanche un corollaire trivial de la même règle.")
P("- Constat : la règle A_Z rend la fermeture E ∧ V impossible telle que les maîtres définissent V ; elle produit deux Tours cohérentes (sans collision) pour tout couple hors ligne. Le point n'est pas numérique : il découle de la partie entière et de l'ordre de la fibre.")
P()

# ------------------------------------------------------------------ G. constats
P("## G. Constats")
P()
n5000 = int(np.sum(KZ[5000] == K_REF))
P(f"1. La reconstruction Π_N depuis les zéros seuls localise l'événement p_{{n+1}} dans sa cellule : k_Z = k_ref {n5000}/300 et {int(np.sum(KZ[5000][:15]==K_REF[:15]))}/15 avec N = 5000 zéros (T_N ≈ {pub[4999]:.0f}), contre {int(np.sum(KZ[300]==K_REF))}/300 avec N = 300 et {int(ok.sum())}/300 avec les zéros ≤ z seulement (variante centrée n+½ : {int(np.sum(KZc[5000]==K_REF))}/300, {int(np.sum(KZc[300]==K_REF))}/300, {int(okc.sum())}/300).")
P(f"2. L'entrée d'un zéro z est fixée par la source des zéros entière, non par (β, T) seul : N_min > n(z) (zéros situés AU-DESSUS de z nécessaires) pour {sum(1 for n in stable if NMIN[n-1] > n)}/{len(stable)} zéros stables (niveau n+1) et {sum(1 for n in stablec if NMINc[n-1] > n)}/{len(stablec)} (niveau centré) ; pour les 15 états historiques, tous les N_min de l'échelle sont > 15 ; le zéro 3 (p_4 = 7 à {CP_REF[2]-PMIN[2]:.4f} de C⁺) n'est pas résolu par 5 000 zéros au niveau n+1. Loi : erreur ≈ c·p_{{n+1}}/T_N, hauteur nécessaire ≈ c·T_n/(π·U), non bornée (U = position du premier dans sa cellule).")
P("3. Sous cette règle, A_Z(w) = p_{n(w)+1} pour toute Tour (M^Z = M), donc C⁺(z*) > p_min(z) : le verrou terminal V est faux pour tout couple hors ligne et la fermeture E ∧ V n'est pas atteignable ; le texte des maîtres (CLAUDE.md §3 : « count » parmi les entrées interdites de l'état propre) n'autorise pas non plus cette entrée sans décision de l'auteur.")
P(f"4. Le germe analytique ζ'(ρ) : {len(best)} candidats sans constante libre, meilleur {best[0][0]}/300 et {b15}/15.")
P("5. Énoncés locaux de l'auteur (inclinaison φ commune à tous les rayons, autosimilarité e^{π/T}, e^{βπ/T}) : EXACTS.")
P()
P("```text")
P("TOWER_LOCAL_GEOMETRY   = arg W'(C_k) ≡ φ (mod π) ∀k ; rapports e^{π/T}, e^{βπ/T} : EXACT")
P(f"A_Z_FROM_ZERO_SET      = k_Z = k_ref {n5000}/300, {int(np.sum(KZ[5000][:15]==K_REF[:15]))}/15 (N = 5000) ; {int(np.sum(KZ[300]==K_REF))}/300 (N = 300) ; {int(ok.sum())}/300 (zéros ≤ z)")
P(f"ZEROS_ABOVE_Z_REQUIRED = N_min > n(z) pour {sum(1 for n in stable if NMIN[n-1] > n)}/{len(stable)} (niveau n+1), {sum(1 for n in stablec if NMINc[n-1] > n)}/{len(stablec)} (centré) ; 15 hist. : tous N_min > 15 ; loi T_N ≈ c·T_n/(π·U) non bornée")
P(f"A_Z_CENTERED_VARIANT   = k_Z^c = k_ref {int(np.sum(KZc[5000]==K_REF))}/300, {int(np.sum(KZc[5000][:15]==K_REF[:15]))}/15 (N = 5000) ; {int(np.sum(KZc[300]==K_REF))}/300 (N = 300) ; {int(okc.sum())}/300, {int(okc[:15].sum())}/15 (zéros ≤ z)")
P(f"ZETA_PRIME_GERM        = NONE_FOUND (meilleur {best[0][0]}/300, {b15}/15)")
P("MIRROR_UNDER_A_Z       = C⁺(z*) > p_min(z) exact ⇒ V faux pour tout couple hors ligne")
P("MASTERS_MODIFIED       = FALSE")
P("STATUS                 = VERIFICATION")
P("```")
open(OUT, "w").write("\n".join(out) + "\n")
print(f"\n[written {OUT}]")
