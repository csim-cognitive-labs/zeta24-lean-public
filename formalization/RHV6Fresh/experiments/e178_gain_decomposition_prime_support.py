"""E178 : décomposition exacte du gain collectif sur le support fixé des premiers (directive de l'auteur, 2026-10-06,
points 2 et 9). Support xs = les seize premiers 2..53 (puis 2..p_100, 2..p_300), fixé AVANT calcul. Deux canaux :
  BRUT  : R(x) = psi_0(x) - (x - log 2pi - 1/2 log(1 - x^-2)), psi_0 au milieu des sauts ; c_n(x) = -2 Re(x^rho/rho).
  LISSE : A(x) = psi_1(x)/x - (x/2 - log 2pi + (zeta'/zeta)(-1)/x - sum_r x^{-2r}/(2r(2r-1))) ; a_n = -2 Re(x^rho/(rho(rho+1))).
Normalisation commune par sqrt(x) ; membres canoniques = zéros publiés d'Odlyzko (beta = 1/2, multiplicité 1 utilisée).
Pour chaque rang : E_n = |c_n|^2, I_n = <r_n, c_n> (r_n = R - sum_{j<=n} c_j), D_n = |r_{n-1}|^2 - |r_n|^2, puis
D_1 - D_n, E_1 - E_n, 2(I_1 - I_n) ; identités vérifiées numériquement ; décomposition de I_n par queue finie <Q_{n,N}, c_n>
(stabilité en N) ; raccords canoniques (Occ(n) = p_{n-1}, p_min(n) = p_n), écart, log-progression, phases relatives.
Aucune hypothèse n'est ajoutée ; une borne observée reste numérique."""
import os, math, time
import numpy as np
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
LOG2PI = math.log(2 * math.pi)
ZP_ZM1 = -0.1654211437 / (-1.0 / 12.0)   # zeta'(-1)/zeta(-1)
out = []
def P(s=""): out.append(s)

def primes_upto(N):
    sv = np.ones(N + 1, dtype=bool); sv[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sv[i]: sv[i * i::i] = False
    return np.nonzero(sv)[0]
PR = primes_upto(5000)
# Lambda sur [1, 5000]
LAM = np.zeros(5001)
for p in PR:
    v = p
    while v <= 5000:
        LAM[v] = math.log(p); v *= p
CUM = np.cumsum(LAM)                       # psi(n) = CUM[n]
CUMN = np.cumsum(LAM * np.arange(5001))    # sum_{k<=n} k Lambda(k)

def psi_mid(x):   # x entier : (psi(x) + psi(x-)) / 2 = psi(x) - Lambda(x)/2
    return CUM[x] - LAM[x] / 2
def psi1(x):      # sum_{n<=x} Lambda(n)(x - n)
    return x * CUM[x] - CUMN[x]
def raw_remainder(x):
    return psi_mid(x) - (x - LOG2PI - 0.5 * math.log(1 - x ** -2.0))
def smooth_remainder(x):
    triv = sum(x ** (-2.0 * r) / (2 * r * (2 * r - 1)) for r in range(1, 8))
    return psi1(x) / x - (x / 2 - LOG2PI + ZP_ZM1 / x - triv)

def contributions(xs, K, smooth):
    """matrice (K, m) des contributions normalisées c_n(x_i)/sqrt(x_i), rho = 1/2 + i T_n."""
    rho = 0.5 + 1j * T[:K]
    lx = np.log(xs.astype(float))
    xr = np.exp(np.outer(rho, lx))           # x^rho
    if smooth:
        term = xr / (rho * (rho + 1))[:, None]
    else:
        term = xr / rho[:, None]
    return -2 * term.real / np.sqrt(xs.astype(float))[None, :]

def table(xs, K, smooth, label, show_ranks):
    R = np.array([(smooth_remainder(int(x)) if smooth else raw_remainder(int(x))) / math.sqrt(x) for x in xs])
    C = contributions(xs, K, smooth)
    cum = np.cumsum(C, axis=0)
    r_prev = np.vstack([R, R - cum[:-1]])    # r_{n-1}
    r_n = R - cum                            # r_n
    E = (C ** 2).sum(1)
    I = (r_n * C).sum(1)
    D = (r_prev ** 2).sum(1) - (r_n ** 2).sum(1)
    # identités
    id1 = np.max(np.abs(D - (E + 2 * I)))
    id2 = np.max(np.abs((D[0] - D) - ((E[0] - E) - 2 * (I - I[0]))))
    id3 = np.max(np.abs((E - E[0]) - (2 * (I[0] - I) - (D[0] - D))))
    P(f"--- {label} : support {len(xs)} premiers [{xs[0]}..{xs[-1]}], K = {K} membres ; |R|^2 = {(R**2).sum():.6f}")
    P(f"identités : max|D-(E+2I)| = {id1:.2e} ; max|(D1-Dn)-((E1-En)-2(In-I1))| = {id2:.2e} ; max|(En-E1)-(2(I1-In)-(D1-Dn))| = {id3:.2e}")
    P(f"{'n':>3} {'T_n':>10} {'E_n':>10} {'I_n':>10} {'D_n':>10} {'D1-Dn':>10} {'E1-En':>10} {'2(I1-In)':>10} {'In<I1':>6} {'En<=E1':>6}")
    for n in show_ranks:
        k = n - 1
        P(f"{n:>3} {T[k]:>10.4f} {E[k]:>10.5f} {I[k]:>10.5f} {D[k]:>10.5f} {D[0]-D[k]:>10.5f} {E[0]-E[k]:>10.5f} {2*(I[0]-I[k]):>10.5f} {str(I[k]<I[0]):>6} {str(E[k]<=E[0]):>6}")
    ranks_I_lt = [n + 1 for n in range(1, K) if I[n] < I[0]]
    ranks_D_gt = [n + 1 for n in range(1, K) if D[n] > D[0]]
    ranks_E_gt = [n + 1 for n in range(1, K) if E[n] > E[0]]
    P(f"rangs (2..{K}) avec I_n < I_1 : {ranks_I_lt if len(ranks_I_lt) < 40 else str(len(ranks_I_lt)) + ' rangs'}")
    P(f"rangs avec D_n > D_1 (prémisse violée) : {ranks_D_gt if ranks_D_gt else 'aucun'} ; D_1 = {D[0]:.5f}, max_{{n>=2}} D_n = {D[1:].max():.5f} (rang {2 + int(np.argmax(D[1:]))})")
    P(f"rangs avec E_n > E_1 : {ranks_E_gt if ranks_E_gt else 'aucun'} ; E_1 = {E[0]:.5f}, max_{{n>=2}} E_n = {E[1:].max():.5f}")
    P(f"contrôle requis 2(I1-In) <= D1-Dn : vrai à tous les rangs ? {bool(np.all(2*(I[0]-I) <= D[0]-D + 1e-12))} (équivaut à E_n <= E_1)")
    P(f"somme des gains sum_{{n<=K}} D_n = {D.sum():.6f} = |R|^2 - |r_K|^2 = {(R**2).sum() - (r_n[-1]**2).sum():.6f} ; |r_K|^2 = {(r_n[-1]**2).sum():.6f}")
    return R, C, E, I, D, r_n

def tail_stability(xs, smooth, label, n_list, N_list):
    """<Q_{n,N}, c_n> pour N croissant, comparé à I_n (exact, indépendant de N)."""
    Kmax = max(N_list)
    R = np.array([(smooth_remainder(int(x)) if smooth else raw_remainder(int(x))) / math.sqrt(x) for x in xs])
    C = contributions(xs, Kmax, smooth)
    cum = np.cumsum(C, axis=0)
    P(f"--- {label} : décomposition de I_n par queue finie <Q_(n,N), c_n> = sum_(j=n+1..N) <c_j, c_n> ; I_n exact = <R - sum_(j<=n) c_j, c_n>")
    P(f"{'n':>3} {'I_n exact':>11} " + " ".join(f"{'N='+str(N):>11}" for N in N_list) + f" {'<r_N,c_n> N=max':>16}")
    for n in n_list:
        k = n - 1
        In = ((R - cum[k]) * C[k]).sum()
        vals = []
        for N in N_list:
            Q = cum[N - 1] - cum[k]
            vals.append((Q * C[k]).sum())
        rest = ((R - cum[Kmax - 1]) * C[k]).sum()
        P(f"{n:>3} {In:>11.5f} " + " ".join(f"{v:>11.5f}" for v in vals) + f" {rest:>16.5f}")

def raccords(K):
    P(f"--- raccords canoniques (Occ(n) = p_(n-1), p_min(n) = p_n ; index zéro-source n-1), {K} rangs")
    P(f"{'n':>3} {'T_n':>10} {'Occ':>5} {'p_min':>5} {'g':>3} {'log(p_min/Occ)':>15} {'dtheta_n=T_n log':>16} {'W_n=pi/T_n':>11} {'dtheta_(n,n+1)':>15} {'(T_n-T_(n+1))':>13}")
    for n in range(1, K + 1):
        occ, pmin = int(PR[n - 1]), int(PR[n])
        lr = math.log(pmin / occ)
        dT = T[n - 1] - T[n] if n < len(T) else float('nan')
        P(f"{n:>3} {T[n-1]:>10.4f} {occ:>5} {pmin:>5} {pmin-occ:>3} {lr:>15.6f} {T[n-1]*lr:>16.5f} {math.pi/T[n-1]:>11.5f} {dT*lr:>15.5f} {dT:>13.5f}")

def contacts(K, xmax):
    P(f"--- contacts authentiques C_(n,k) = exp((phi_n + k pi)/T_n) dans [2, {xmax}], phi_n = arctan(2 T_n) (ON), intervalle W_n = pi/T_n")
    for n in range(1, K + 1):
        Tn = T[n - 1]; phi = math.atan(2 * Tn)
        ks = [k for k in range(-5, 400) if 2 <= math.exp((phi + k * math.pi) / Tn) <= xmax]
        cs = [math.exp((phi + k * math.pi) / Tn) for k in ks]
        inprimes = sum(1 for c in cs if abs(c - round(c)) < 1e-9 and round(c) in set(PR.tolist()))
        P(f"n={n:>3} T={Tn:.4f} W={math.pi/Tn:.5f} : {len(cs)} contacts dans [2,{xmax}], premiers {cs[:4] if len(cs)<=4 else [round(c,3) for c in cs[:4]]}... ; contacts coïncidant avec un premier du support : {inprimes}")

P("E178 — décomposition exacte du gain sur support fixé (premiers), canaux brut (ψ₀ milieu des sauts) et lissé")
P("conventions : c_n normalisées par sqrt(x), multiplicité 1 (zéros publiés simples), beta = 1/2 pour les membres publiés ; R exact.")
P()
xs16 = PR[:16]
for smooth, lab in [(False, "canal BRUT"), (True, "canal LISSÉ")]:
    table(xs16, 15, smooth, lab + ", 15 membres", range(1, 16))
    P()
for K, lab in [(100, "100 membres"), (300, "300 membres")]:
    xsK = PR[:K]
    for smooth, labc in [(False, "canal BRUT"), (True, "canal LISSÉ")]:
        table(xsK, K, smooth, f"{labc}, {lab}, support = {K} premiers", list(range(1, 11)) + [20, 50, K])
        P()
P("--- même support de 16 premiers, 100 puis 300 membres (le support ne change pas, la queue s'allonge)")
for K in (100, 300):
    for smooth, labc in [(False, "canal BRUT"), (True, "canal LISSÉ")]:
        table(xs16, K, smooth, f"{labc}, {K} membres, support 16 premiers", list(range(1, 11)) + [20, 50, K])
        P()
for smooth, labc in [(False, "canal BRUT"), (True, "canal LISSÉ")]:
    tail_stability(xs16, smooth, labc + ", support 16 premiers", list(range(1, 9)) + [15], [15, 100, 300, 1000, 5000])
    P()
raccords(15)
P()
contacts(15, 53)
P()
P("--- phases relatives au raccord (T_n - T_j) log(p_(r+1)/p_r), rangs n < j <= 5, raccords r = 1..15")
P(f"{'r':>3} {'p_r->p_(r+1)':>12} " + " ".join(f"{f'({n},{j})':>10}" for n in range(1, 5) for j in range(n + 1, 6)))
for r in range(1, 16):
    lr = math.log(PR[r] / PR[r - 1])
    P(f"{r:>3} {str(int(PR[r-1]))+'->'+str(int(PR[r])):>12} " + " ".join(f"{(T[n-1]-T[j-1])*lr:>10.4f}" for n in range(1, 5) for j in range(n + 1, 6)))
P()
P("LIMITES : mesures sur le support fixé des premiers (séparées de E169, grille uniforme en log x) ; zéros publiés (ON, simples)")
P("supposés membres canoniques ; aucune queue au-delà du 5000e zéro ; une borne observée reste numérique et n'est ajoutée à aucune hypothèse.")
P(f"durée {time.time()-t0:.1f} s")
open(os.path.join(HERE, "e178_gain_decomposition_prime_support_output.md"), "w").write("```\n" + "\n".join(out) + "\n```\n")
print("\n".join(out))
