"""E389 — rencontres obligées (changements de signe du résidu) -> espacement -> fréquence attendue du membre k+1.
La hauteur réelle n'est jamais une entrée (contrôle a posteriori seulement). Voir E389_PREREG.md."""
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

def meetings(r):
    s = np.sign(r); idx = np.nonzero(s[:-1]*s[1:] < 0)[0]
    return logP[idx] + (logP[idx+1]-logP[idx]) * (-r[idx])/(r[idx+1]-r[idx])

def read_amp(r, w):
    y = r[1:] - r[:-1]
    z = np.exp((0.5+1j*w)*logP); zr, zi = z.real, z.imag
    c_form = -2/((0.5+1j*w)*(1.5+1j*w))
    edges = np.linspace(logP[0], logP[-1], NB+1); rat = []; mids = []
    for b in range(NB):
        sl = (logP[:-1] >= edges[b]) & (logP[:-1] < edges[b+1])
        M = np.stack([(zr[1:]-zr[:-1])[sl], -(zi[1:]-zi[:-1])[sl]], axis=1)
        sol, *_ = np.linalg.lstsq(M, y[sl], rcond=None)
        rat.append(abs(complex(sol[0], sol[1]))/abs(c_form)); mids.append(0.5*(edges[b]+edges[b+1]))
    return rat, float(np.polyfit(mids, np.log(rat), 1)[0])

def lecture(r):
    mt = meetings(r)
    if len(mt) < 4: return None
    sp = np.diff(mt); med = float(np.median(sp)); w = math.pi/med
    rat, slope = read_amp(r, w)
    return {'n_rencontres': int(len(mt)), 'espacement_median_log': med, 'frequence_attendue_lue': w,
            'rapports_amplitude': [float(a) for a in rat], 'pente_amplitude': slope}

def run(R, label, kmax=7):
    rows = []
    for k in range(0, kmax+1):
        hist = zsum(Z[:k], P) if k > 0 else np.zeros_like(P)
        row = lecture(R - hist); row['k'] = k; row['membre_suivant_rang'] = k+1
        rows.append(row)
        print(f"{label} k={k} rencontres={row['n_rencontres']} freq_lue={row['frequence_attendue_lue']:.2f} "
              f"pente_amp={row['pente_amplitude']:+.3f}", flush=True)
    return rows

out = {}
out['reel'] = run(R_real, 'REEL')
out['jumeau_formule'] = run(zsum(Z[:5000], P), 'JUMEAU')
# controle a posteriori : hauteur reelle du membre k+1 (jamais une entree)
ctrl = []
for k in range(0, 8):
    g = float(Z[k]); fl = out['reel'][k]['frequence_attendue_lue']; fj = out['jumeau_formule'][k]['frequence_attendue_lue']
    ctrl.append({'k': k, 'hauteur_reelle_membre_suivant': g, 'erreur_relative_reel': abs(fl-g)/g,
                 'ecart_relatif_reel_vs_jumeau': abs(fl-fj)/fj})
out['controle_a_posteriori'] = ctrl
# contrefactuel synthetique : membre k+1 -> paire miroir (beta, 1-beta) meme T ; resultat compare au jumeau de formule
cf = []
for k in (1, 3, 5):
    base = out['jumeau_formule'][k]
    for beta in (0.45, 0.55):
        Zm = np.delete(Z[:5000], k)
        R_off = zsum(Zm, P) + quad(beta, Z[k], P)
        hist = zsum(Z[:k], P) if k > 0 else np.zeros_like(P)
        row = lecture(R_off - hist)
        cf.append({'k': k, 'beta': beta, 'espacement_median_log': row['espacement_median_log'],
                   'variation_relative_espacement_vs_jumeau': abs(row['espacement_median_log']-base['espacement_median_log'])/base['espacement_median_log'],
                   'pente_amplitude': row['pente_amplitude'], 'pente_amplitude_jumeau': base['pente_amplitude'],
                   'rapports_amplitude': row['rapports_amplitude']})
        print(f"SYN k={k} beta={beta} var_espacement={cf[-1]['variation_relative_espacement_vs_jumeau']:.4f} "
              f"pente={row['pente_amplitude']:+.3f} (jumeau {base['pente_amplitude']:+.3f})", flush=True)
out['contrefactuel_synthetique'] = cf
out['duree_s'] = round(time.time()-t0, 1)
json.dump(out, open('e389_results.json', 'w'), indent=1)
print('durée', out['duree_s'], 's')
