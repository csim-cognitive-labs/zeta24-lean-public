"""E386 — l'écart suivant est servi par la voie T (fréquence) ou par la voie β (position radiale)?

Données réelles : premiers <= X1 (crible), 5000 premiers zéros de Odlyzko (fichier versionné).
Jumeau déterministe : le même pipeline sur un monde synthétique construit UNIQUEMENT par la formule explicite.
Contrefactuel OFF : monde synthétique ; ce n'est PAS un zéro de zêta (aucun zéro hors ligne n'est connu) et ne prouve rien.
Durée visée : quelques secondes à une minute. Aucun apprentissage, aucune boîte noire.
"""
import numpy as np, math, mpmath, sys, json, time
t0 = time.time()
X1 = 300_000; P0 = 200; K_ALL = 5000
Z = np.loadtxt('../data/odlyzko_zeros1_first5000.txt')[:K_ALL]

# --- crible des puissances de premiers (Lambda) ---
N = X1 + 1
sieve = np.ones(N, bool); sieve[:2] = False
for i in range(2, int(N**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
Lam = np.zeros(N)
for p in primes:
    q = p
    lp = math.log(p)
    while q < N:
        Lam[q] = lp; q *= p
m = np.arange(N, dtype=np.float64)
A = np.cumsum(Lam)            # sum_{m<=x} Lambda(m)
B = np.cumsum(m * Lam)        # sum_{m<=x} m Lambda(m)
P = primes[primes >= P0].astype(np.float64)
Ai = A[P.astype(int)]; Bi = B[P.astype(int)]
S = Ai - Bi / P               # somme lissée de von Mangoldt (le terme m=x a le poids 0)
# fond : x/2 - log(2pi) + (zeta'/zeta)(-1)/x - sum_n x^{-2n-2}/((2n+1)(2n+2))
c_m1 = float(mpmath.diff(mpmath.zeta, -1) / mpmath.zeta(-1))
bg = P/2 - math.log(2*math.pi) + c_m1 / P - sum(P**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
R_primes = S - bg             # reste arithmétique, premiers seuls

def member_on(T, x):
    rho = 0.5 + 1j*T
    return -2*np.real(np.exp(rho*np.log(x)) / (rho*(rho+1)))

def member_off(beta, T, x):
    out = 0
    for b in (beta, 1-beta):
        rho = b + 1j*T
        out = out - 2*np.real(np.exp(rho*np.log(x)) / (rho*(rho+1)))
    return out

def zero_sum(gam, x, chunk=250):
    out = np.zeros_like(x)
    for i in range(0, len(gam), chunk):
        out += member_on_vec(gam[i:i+chunk], x)
    return out

def member_on_vec(gams, x):
    rho = 0.5 + 1j*gams[:, None]
    return np.sum(-2*np.real(np.exp(rho*np.log(x)[None, :]) / (rho*(rho+1))), axis=0)

# --- 1. jumeau : la formule explicite reproduit le reste ? ---
Rz = zero_sum(Z, P)
res = R_primes - Rz
out = {}
out['n_primes'] = int(len(P)); out['x_min'] = float(P[0]); out['x_max'] = float(P[-1])
out['explicit_formula_check'] = {'max_abs_R': float(np.max(np.abs(R_primes))),
                                 'max_abs_residual_5000_zeros': float(np.max(np.abs(res))),
                                 'rms_residual': float(np.sqrt(np.mean(res**2)))}
print('formule explicite :', out['explicit_formula_check'], flush=True)

dx = lambda f: f[1:] - f[:-1]          # incrément sur chaque écart premier
x_lo = P[:-1]

def fit_all(target_inc, Tpred, Tnext_true, tag):
    """Erreurs relatives des trois familles sur l'incrément cible."""
    e0 = float(np.sum(target_inc**2))
    # famille ON, T libre (voie T)
    Tg = np.arange(2.0, 80.0, 0.02)
    best_on = (1e99, None)
    for T in Tg:
        g = dx(member_on(T, P))
        # amplitude fixée par la formule (pas de paramètre libre) : erreur directe
        e = float(np.sum((target_inc - g)**2))
        if e < best_on[0]: best_on = (e, T)
    # voie β : même hauteur que le prédécesseur, position radiale libre
    best_beta = (1e99, None)
    if Tpred is not None:
        for b in np.arange(0.02, 0.99, 0.01):
            if abs(b-0.5) < 1e-9: continue
            g = dx(member_off(b, Tpred, P))
            e = float(np.sum((target_inc - g)**2))
            if e < best_beta[0]: best_beta = (e, b)
    # OFF libre (beta,T) autour de la vraie hauteur du suivant
    best_off = (1e99, None, None)
    for T in np.arange(Tnext_true-1.0, Tnext_true+1.0, 0.02):
        for b in np.arange(0.2, 0.81, 0.01):
            if abs(b-0.5) < 1e-9: continue
            g = dx(member_off(b, T, P))
            e = float(np.sum((target_inc - g)**2))
            if e < best_off[0]: best_off = (e, b, T)
    return {'tag': tag, 'energie_cible': e0,
            'ON_T_libre': {'T_hat': float(best_on[1]), 'fraction_expliquee': 1 - best_on[0]/e0},
            'BETA_a_hauteur_du_predecesseur': None if Tpred is None else
                {'T_fixe': float(Tpred), 'beta_hat': float(best_beta[1]), 'fraction_expliquee': 1 - best_beta[0]/e0},
            'OFF_libre_autour_du_suivant': {'beta_hat': float(best_off[1]), 'T_hat': float(best_off[2]),
                                            'fraction_expliquee': 1 - best_off[0]/e0}}

def run(R, label, kmax=8):
    rows = []
    for k in range(1, kmax+1):                  # le membre k est l'arrivant ; l'historique = membres 1..k-1
        hist = zero_sum(Z[:k-1], P) if k > 1 else np.zeros_like(P)
        resid = R - hist                        # ce qui reste à servir : membre k et au-delà
        Tpred = Z[k-2] if k > 1 else None
        rows.append(fit_all(dx(resid), Tpred, Z[k-1], f'{label}:k={k}'))
        r = rows[-1]
        print(f"{label} k={k} gamma_k={Z[k-1]:.3f} | ON T_hat={r['ON_T_libre']['T_hat']:.2f} expl={r['ON_T_libre']['fraction_expliquee']:.3f}"
              + ("" if r['BETA_a_hauteur_du_predecesseur'] is None else
                 f" | voie beta @T={Tpred:.2f}: beta_hat={r['BETA_a_hauteur_du_predecesseur']['beta_hat']:.2f} expl={r['BETA_a_hauteur_du_predecesseur']['fraction_expliquee']:.3f}")
              + f" | OFF libre beta_hat={r['OFF_libre_autour_du_suivant']['beta_hat']:.2f} T_hat={r['OFF_libre_autour_du_suivant']['T_hat']:.2f} expl={r['OFF_libre_autour_du_suivant']['fraction_expliquee']:.3f}", flush=True)
    return rows

out['reel'] = run(R_primes, 'REEL')
# --- 2. jumeau déterministe : monde construit par la formule seule ---
R_syn = zero_sum(Z, P)
out['jumeau_formule'] = run(R_syn, 'JUMEAU')
# --- 3. contrefactuel OFF synthétique (membre 4 remplacé par un quadruplet hors ligne), sensibilité en beta ---
sens = []
for b in (0.51, 0.52, 0.55, 0.60, 0.70):
    Zm = np.delete(Z, 3)
    R_off = zero_sum(Zm, P) + member_off(b, Z[3], P)
    hist = zero_sum(Z[:3], P)
    r = fit_all(dx(R_off - hist), Z[2], Z[3], f'OFFSYN beta={b}')
    sens.append({'beta_vrai': b, 'beta_hat': r['OFF_libre_autour_du_suivant']['beta_hat'],
                 'T_hat': r['OFF_libre_autour_du_suivant']['T_hat'],
                 'fraction_expliquee_OFF_libre': r['OFF_libre_autour_du_suivant']['fraction_expliquee'],
                 'fraction_expliquee_ON': r['ON_T_libre']['fraction_expliquee']})
    print('OFF synthétique', sens[-1], flush=True)
out['contrefactuel_off_synthetique'] = sens
out['duree_s'] = round(time.time() - t0, 1)
json.dump(out, open('e386_results.json', 'w'), indent=1)
print('durée', out['duree_s'], 's')
