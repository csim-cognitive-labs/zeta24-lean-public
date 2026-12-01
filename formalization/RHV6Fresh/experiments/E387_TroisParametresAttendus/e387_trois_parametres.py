"""E387 — amplitude, fréquence et calage ATTENDUS du signal suivant, lus librement sur les écarts premiers réels.

Aucune notion de hauteur. Pour chaque rang k : on retire l'historique (les contributions exactes des membres 1..k-1), puis on
ajuste sur les incréments restants UN signal  Re( c · x^(1/2 + i·w) ) dont l'amplitude et le calage (nombre complexe c) sont LIBRES
par bloc de la fenêtre logarithmique, et la fréquence w est estimée à l'aveugle (balayage). On compare ensuite à ce que donnerait
un membre de position radiale 1/2 à cette fréquence (amplitude et calage de la formule) :
   rapport d'amplitude = |c_lu| / |c_formule|   (doit croître comme x^(beta-1/2) d'un bloc au suivant)
   décalage de calage  = arg(c_lu) - arg(c_formule)
Jumeau déterministe : même procédure sur un monde construit par la formule seule (vérité connue : rapport 1, décalage 0).
Contrefactuel : monde synthétique où un membre est remplacé par un quadruplet de position radiale beta (PAS un zéro de zêta).
"""
import numpy as np, math, mpmath, json, time
t0 = time.time()
X1 = 300_000; P0 = 200; NB = 4
Z = np.loadtxt('../data/odlyzko_zeros1_first5000.txt')

N = X1 + 1
sieve = np.ones(N, bool); sieve[:2] = False
for i in range(2, int(N**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
Lam = np.zeros(N)
for p in primes:
    q = p; lp = math.log(p)
    while q < N: Lam[q] = lp; q *= p
m = np.arange(N, dtype=np.float64)
A = np.cumsum(Lam); B = np.cumsum(m*Lam)
P = primes[primes >= P0].astype(np.float64)
S = A[P.astype(int)] - B[P.astype(int)]/P
c_m1 = float(mpmath.diff(mpmath.zeta, -1)/mpmath.zeta(-1))
bg = P/2 - math.log(2*math.pi) + c_m1/P - sum(P**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
R_real = S - bg
logP = np.log(P)

def zsum(gams, x):
    out = np.zeros_like(x)
    for i in range(0, len(gams), 250):
        rho = 0.5 + 1j*gams[i:i+250, None]
        out += np.sum(-2*np.real(np.exp(rho*np.log(x)[None, :])/(rho*(rho+1))), axis=0)
    return out

def quad(beta, T, x):
    out = 0
    for b in (beta, 1-beta):
        rho = b + 1j*T
        out = out - 2*np.real(np.exp(rho*np.log(x))/(rho*(rho+1)))
    return out

def basis(w, sl):
    z = np.exp((0.5 + 1j*w)*logP)
    zr, zi = np.real(z), np.imag(z)
    return (zr[1:][sl] - zr[:-1][sl]), (zi[1:][sl] - zi[:-1][sl])

def lsq(y, w, sl):
    """Re(c z) = cr*Re z - ci*Im z  ->  y ≈ cr*Dzr - ci*Dzi ; retourne c = cr + i ci et la part expliquée."""
    dr, di = basis(w, sl)
    M = np.stack([dr, -di], axis=1)
    sol, *_ = np.linalg.lstsq(M, y, rcond=None)
    pred = M @ sol
    return complex(sol[0], sol[1]), 1 - np.sum((y-pred)**2)/np.sum(y**2)

def run(R, label, kmax=8, ws=np.arange(2.0, 60.0, 0.02)):
    y_all = lambda r: r[1:] - r[:-1]
    rows = []
    edges = np.linspace(logP[0], logP[-1], NB+1)
    for k in range(1, kmax+1):
        hist = zsum(Z[:k-1], P) if k > 1 else np.zeros_like(P)
        y = y_all(R - hist)
        full = slice(None)
        # fréquence estimée à l'aveugle (amplitude et calage libres, position radiale 1/2 fixée sur toute la fenêtre)
        best = max(((lsq(y, w, full)[1], w) for w in ws))
        w_hat = best[1]
        rho = 0.5 + 1j*w_hat
        c_form = -2/(rho*(rho+1))
        blocks = []
        for b in range(NB):
            mid = 0.5*(edges[b]+edges[b+1])
            sl = (logP[:-1] >= edges[b]) & (logP[:-1] < edges[b+1])
            c, ex = lsq(y[sl], w_hat, sl)
            # on ramène l'amplitude à la formule à la position radiale 1/2 (exposant 1/2 déjà dans la base)
            blocks.append({'log_x_mid': float(mid), 'rapport_amplitude': float(abs(c)/abs(c_form)),
                           'decalage_calage_rad': float(np.angle(c/c_form)), 'part_expliquee': float(ex)})
        # pente du log du rapport d'amplitude en fonction de log x : = (beta - 1/2) lu par l'amplitude
        xs = np.array([bl['log_x_mid'] for bl in blocks]); ys = np.log(np.array([bl['rapport_amplitude'] for bl in blocks]))
        slope = float(np.polyfit(xs, ys, 1)[0])
        rows.append({'k': k, 'w_hat': float(w_hat), 'blocs': blocks, 'pente_amplitude': slope,
                     'calage_moyen_rad': float(np.mean([bl['decalage_calage_rad'] for bl in blocks]))})
        print(f"{label} k={k} w_hat={w_hat:.2f} pente_amplitude={slope:+.3f} calage_moyen={rows[-1]['calage_moyen_rad']:+.3f} "
              f"rapports={[round(bl['rapport_amplitude'],2) for bl in blocks]}", flush=True)
    return rows

out = {}
out['reel'] = run(R_real, 'REEL')
R_syn = zsum(Z[:5000], P)
out['jumeau_formule'] = run(R_syn, 'JUMEAU')
cf = []
for beta in (0.55, 0.65):
    Zm = np.delete(Z[:5000], 3)
    R_off = zsum(Zm, P) + quad(beta, Z[3], P)
    rows = run(R_off, f'OFFSYN(beta={beta})', kmax=4)
    cf.append({'beta_vrai': beta, 'k4': rows[3]})
out['contrefactuel'] = cf
out['duree_s'] = round(time.time()-t0, 1)
json.dump(out, open('e387_results.json', 'w'), indent=1)
print('durée', out['duree_s'], 's')
