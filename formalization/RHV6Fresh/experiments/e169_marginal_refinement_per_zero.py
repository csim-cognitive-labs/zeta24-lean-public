"""E169 : raffinement marginal par zéro (théorie de l'auteur : « le premier zéro raffine le plus, puis la contribution
s'affaiblit à chaque zéro suivant »). Numpy seulement. Mesure, sur une grille uniforme en log x de 1e2 à 1e7,
la variance de R/sqrt(x) (R = reste brut, lissé, ou pi - li + li(sqrt x)/2) et sa réduction par soustraction des zéros.
Cibles : (B) R0 = psi - x + log 2pi + 1/2 log(1-x^-2), c_n = -2 Re(x^rho/rho) ;
(L) A = psi1/x - fond exact, a_n = -2 Re(x^rho/(rho(rho+1))) ; (P) pi + log2 - sum_{n<=40} mu(n)/n li(x^(1/n)), approx -2Re(x^rho/(rho log x)).
LIMITES : voir la section dans la sortie."""
import os, time, math
import numpy as np
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
K = 300; XMAX = 10**7
out = []
def P(s=""): out.append(s)

# ---------- crible et fonctions arithmétiques ----------
sv = np.ones(XMAX + 1, dtype=bool); sv[:2] = False
for i in range(2, int(XMAX**0.5) + 1):
    if sv[i]: sv[i*i::i] = False
primes = np.nonzero(sv)[0].astype(np.int64)
pp = [primes]; ww = [np.log(primes.astype(float))]
pw_vals = []; pw_w = []
for p in primes[primes <= int(XMAX**0.5)]:
    v = int(p) * int(p); lp = math.log(p)
    while v <= XMAX:
        pw_vals.append(v); pw_w.append(lp); v *= int(p)
allv = np.concatenate([primes, np.array(pw_vals, dtype=np.int64)])
allw = np.concatenate([ww[0], np.array(pw_w)])
o = np.argsort(allv, kind="stable"); allv = allv[o]; allw = allw[o]
Wc = np.cumsum(allw); nWc = np.cumsum(allv.astype(float) * allw)
def psi(x): i = np.searchsorted(allv, x, side="right"); return np.where(i > 0, Wc[np.maximum(i-1, 0)], 0.0)
def psi1(x): i = np.searchsorted(allv, x, side="right"); return x * Wc[i-1] - nWc[i-1]
def pi_count(x): return np.searchsorted(primes, x, side="right").astype(float)
def li(x):
    y = np.log(x); s = np.zeros_like(y); term = np.ones_like(y)
    for k in range(1, 120):
        term = term * y / k; s += term / k
    return 0.5772156649015329 + np.log(y) + s   # li(x) = Ei(log x)
MU = {1: 1}
for n in range(2, 41):
    m, v, d = 1, n, 2
    while d <= v:
        if v % d == 0:
            v //= d
            if v % d == 0: m = 0; break
            m = -m
        d += 1
    MU[n] = m
ZP_ZM1 = -0.1654211437 / (-1.0/12.0)           # zeta'/zeta(-1)
LOG2PI = math.log(2*math.pi)
def targets(x):
    """renvoie R0/sqrt x, A/sqrt x, Rpi/(sqrt x/log x)"""
    sx = np.sqrt(x)
    R0 = psi(x) - x + LOG2PI + 0.5*np.log1p(-x**-2.0)
    triv = sum(x**(-2.0*r)/(2*r*(2*r-1)) for r in range(1, 6))
    A = psi1(x)/x - (x/2 - LOG2PI + ZP_ZM1/x - triv)
    Rpi = pi_count(x) + math.log(2)
    for n in range(1, 41):
        if MU[n] != 0: Rpi = Rpi - MU[n]/n*li(x**(1.0/n))
    return R0/sx, A/sx, Rpi*np.log(x)/sx
def basis(u, kind, n=K):
    rho = 0.5 + 1j*T[:n]
    c = 1.0/rho if kind != "L" else 1.0/(rho*(rho+1))
    return -2*np.real(c[None, :]*np.exp(1j*u[:, None]*T[None, :n]))
pred_of = lambda kind, n=K: (2/np.abs(0.5+1j*T[:n])**2) if kind != "L" else 2/np.abs((0.5+1j*T[:n])*(1.5+1j*T[:n]))**2

# ---------- vérification du fond exact (lissé) ----------
us = np.linspace(math.log(1e2), math.log(1e7), 3001); xs = np.exp(us)
_, A_s, _ = targets(xs)
res = A_s.copy()
for a in range(0, 5000, 500):
    rho = 0.5 + 1j*T[a:a+500]
    res -= (-2*np.real((1/(rho*(rho+1)))[None, :]*np.exp(1j*us[:, None]*T[None, a:a+500]))).sum(axis=1)
# aussi résidu avec 300 zéros seulement
res300 = A_s - basis(us, "L").sum(axis=1)
P("# E169 — raffinement marginal par zéro (sortie en français)")
P("")
P("## 0. Vérification du fond exact (reste lissé)")
P(f"3001 points x in [1e2,1e7], zeta'/zeta(-1) = {ZP_ZM1:.9f}.")
P(f"- RMS de A/sqrt(x) = {np.sqrt(np.mean(A_s**2)):.5f} ; RMS de A/sqrt(x) - somme des 5000 zéros = {np.sqrt(np.mean(res**2)):.2e}, max |.| = {np.max(np.abs(res)):.2e}")
P(f"- idem avec 300 zéros seulement : RMS {np.sqrt(np.mean(res300**2)):.5f}")
P("")

# ---------- analyse générique ----------
def analyze(C, r, pred):
    M = len(r); V0 = np.mean(r**2)
    G = C.T @ C / M; b = C.T @ r / M
    # variance après N zéros dans l'ordre (itératif exact)
    V = np.empty(K+1); V[0] = V0; res = r.copy()
    for n in range(K):
        res = res - C[:, n]; V[n+1] = np.mean(res**2)
    marg = V[:-1] - V[1:]
    single = 2*b - np.diag(G)                    # réduction de V0 en ne soustrayant que le zéro n
    cross = G[np.arange(K-1), np.arange(1, K)] / np.sqrt(np.diag(G)[:-1]*np.diag(G)[1:])
    inv = [n+1 for n in range(K-1) if marg[n+1] > marg[n]]   # rang n+1 (1-based) : zéro n+1 raffine plus que n
    return dict(V0=V0, V=V, marg=marg, single=single, cross=cross, inv=inv, G=G, pred=pred)
def rank(a): r = np.empty(len(a)); r[np.argsort(a)] = np.arange(len(a)); return r
def pear(a, b): return float(np.corrcoef(a, b)[0, 1])
def spear(a, b): return pear(rank(a), rank(b))

M = 40000
u = np.linspace(math.log(1e2), math.log(1e7), M); x = np.exp(u)
tg = dict(zip("BLP", targets(x)))
names = {"B": "reste brut R0", "L": "reste lissé A", "P": "pi corrigé des puissances (pi + log 2 - sum mu(n)/n li(x^(1/n)), approx.)"}
kind_of = {"B": "B", "L": "L", "P": "P"}
R = {}
for k in "BLP":
    C = basis(u, kind_of[k]); R[k] = analyze(C, tg[k], pred_of(kind_of[k]))
    R[k]["C"] = C

P(f"Grille principale : {M} points uniformes en log x, x de 1e2 à 1e7. Toutes les grandeurs sont celles de R/sqrt(x) (P : R log x / sqrt(x)).")
P("")
Ns = [0, 1, 2, 3, 5, 10, 20, 50, 100, 200, 300]
for k in "BLP":
    a = R[k]; V = a["V"]
    P(f"## 1-3. {names[k]}")
    P(f"Variance totale mesurée V0 = {a['V0']:.4e} (RMS {math.sqrt(a['V0']):.4f}). Somme prédite sum_n<=300 pred = {a['pred'].sum():.4e} ; sum_n<=5000 pred = {pred_of(kind_of[k], 5000).sum():.4e}.")
    P("")
    P("| N | RMS résiduel | variance résiduelle | part de V0 expliquée |")
    P("|---|---|---|---|")
    for N in Ns: P(f"| {N} | {math.sqrt(V[N]):.5f} | {V[N]:.4e} | {100*(1-V[N]/V[0]):.2f} % |")
    P("")
    P("Réductions marginales (zéros ajoutés dans l'ordre) et zéro seul, 15 premiers :")
    P("")
    P("| n | T_n | marginale mesurée | prédite (2/|.|²) | mesurée/prédite | zéro seul | rang marginale parmi 300 |")
    P("|---|---|---|---|---|---|---|")
    rk = (-a["marg"]).argsort().argsort() + 1
    for n in range(15): P(f"| {n+1} | {T[n]:.3f} | {a['marg'][n]:.3e} | {a['pred'][n]:.3e} | {a['marg'][n]/a['pred'][n]:.3f} | {a['single'][n]:.3e} | {rk[n]} |")
    P("")
    mg = a["marg"]; inv = a["inv"]
    P(f"- Zéro 1 : plus grande marginale ? {'OUI' if mg.argmax()==0 else 'NON (maximum au zéro %d)' % (mg.argmax()+1)} ; marginale 1 = {mg[0]:.4e}, 2e = {np.sort(mg)[-2]:.4e}.")
    P(f"- Suite des marginales strictement décroissante sur 300 ? {'OUI' if not inv else 'NON'} ; nombre d'inversions (marg[n+1] > marg[n], n=1..299) = {len(inv)} ; marginales négatives : {int((mg<0).sum())}.")
    P(f"- Rangs n des inversions (zéro n+1 raffine plus que n) : {inv}")
    P(f"- Marginale mesurée / prédite : médiane {np.median(mg/a['pred']):.3f}, min {np.min(mg/a['pred']):.3f}, max {np.max(mg/a['pred']):.3f} ; corrélation de Spearman (rang n, marginale) = {spear(np.arange(K), -mg):.4f}.")
    sg = a["single"]
    top = np.argsort(-sg)[:5] + 1
    P(f"- Zéro seul : le plus grand est le zéro {sg.argmax()+1} ({sg.max():.4e}) ; cinq plus grands rangs : {[int(t) for t in top]} ; Spearman(rang n, réduction seule) = {spear(np.arange(K), -sg):.4f} ; réduction seule n=1 : {sg[0]:.4e}, prédite {a['pred'][0]:.4e} ; inversions de la suite 'zéro seul' : {int(sum(sg[1:]>sg[:-1]))}.")
    sh = [(m, 100*(1-V[m]/V[0])) for m in (1, 2, 5, 10, 100)]
    P("- Part de V0 expliquée : " + ", ".join(f"{m} zéro(s) : {s:.2f} %" for m, s in sh))
    P("")
    # 4
    dev = (mg - a["pred"])/a["pred"]; devs = (sg - a["pred"])/a["pred"]
    dT = np.diff(T[:K+1]); mean_sp = 2*math.pi/np.log(T[:K]/(2*math.pi))
    gap_after = dT/mean_sp                                   # n -> n+1, indexé n
    gap_before = np.concatenate([[np.nan], dT[:-1]/mean_sp[1:]])   # n-1 -> n  (utilise mean_sp en n)
    gb = np.diff(T[:K]) / mean_sp[1:]
    gap_before = np.concatenate([[np.nan], gb])
    gap_after = np.diff(T[:K+1]) / mean_sp
    gmin = np.fmin(gap_before, gap_after)
    ok = ~np.isnan(gap_before)
    P("4. Sensibilité aux hauteurs (n = 2..300 ; écart = (mesurée - prédite)/prédite ; écarts normalisés par l'espacement moyen 2π/log(T/2π)) :")
    P("")
    P("| écart testé | gap avant | gap après | min des deux |")
    P("|---|---|---|---|")
    P(f"| marginale : Pearson | {pear(dev[ok], gap_before[ok]):+.3f} | {pear(dev[ok], gap_after[ok]):+.3f} | {pear(dev[ok], gmin[ok]):+.3f} |")
    P(f"| marginale : Spearman | {spear(dev[ok], gap_before[ok]):+.3f} | {spear(dev[ok], gap_after[ok]):+.3f} | {spear(dev[ok], gmin[ok]):+.3f} |")
    P(f"| zéro seul : Pearson | {pear(devs[ok], gap_before[ok]):+.3f} | {pear(devs[ok], gap_after[ok]):+.3f} | {pear(devs[ok], gmin[ok]):+.3f} |")
    cr = a["cross"]
    P("")
    P(f"Terme croisé normalisé entre zéros consécutifs G[n,n+1]/sqrt(G[n,n]G[n+1,n+1]) : moyenne {cr.mean():+.4f}, RMS {np.sqrt(np.mean(cr**2)):.4f}, max |.| {np.max(np.abs(cr)):.4f} (zéro n={np.argmax(np.abs(cr))+1}) ; "
      f"Pearson(|croisé|, 1/gap après) = {pear(np.abs(cr), 1/gap_after[:-1]):+.3f}, Spearman(|croisé|, gap après) = {spear(np.abs(cr), gap_after[:-1]):+.3f}. Dix premiers : " + ", ".join(f"{c:+.3f}" for c in cr[:10]))
    P(f"Bruit de référence 1/sqrt(M_eff) : la grille couvre L = log(1e5) = {math.log(1e5):.2f} en u ; croisé attendu pour deux fréquences d'écart Δ ~ sinc(ΔL/2), soit |.| ≲ 2/(ΔL) = {2/(1.0*math.log(1e5)):.3f} pour Δ = 1.")
    P("")

# ---------- 5 : fenêtres ----------
P("## 5. Contrôle par fenêtres (5 fenêtres décadiques, 8000 points uniformes en log x chacune)")
P("")
for k in "BLP":
    P(f"### {names[k]}")
    P("")
    P("| fenêtre | V0 | zéro 1 max marginale ? | rang de la marginale du zéro 1 | zéro seul maximal | inversions /299 | part 1 zéro | 5 | 10 | 100 | marginale1/prédite |")
    P("|---|---|---|---|---|---|---|---|---|---|---|")
    for e in range(2, 7):
        uw = np.linspace(e*math.log(10), (e+1)*math.log(10), 8000); xw = np.exp(uw)
        rw = dict(zip("BLP", targets(xw)))[k]
        a = analyze(basis(uw, kind_of[k]), rw, pred_of(kind_of[k])); V = a["V"]; mg = a["marg"]; sg = a["single"]
        rk1 = int((-mg).argsort().argsort()[0] + 1)
        P(f"| 1e{e}..1e{e+1} | {a['V0']:.3e} | {'oui' if mg.argmax()==0 else 'non (zéro %d)' % (mg.argmax()+1)} | {rk1} | {sg.argmax()+1} | {len(a['inv'])} | "
          f"{100*(1-V[1]/V[0]):.1f} % | {100*(1-V[5]/V[0]):.1f} % | {100*(1-V[10]/V[0]):.1f} % | {100*(1-V[100]/V[0]):.1f} % | {mg[0]/a['pred'][0]:.2f} |")
    P("")
P("## LIMITES")
P("- Grille finie (40000 points en log x ; 8000 par fenêtre) : les 'variances' sont des moyennes sur cette grille, uniformes en log x (pas en x) ; les orthogonalités entre zéros ne valent qu'approximativement car L = log(1e5) ≈ 11,5 est fini, donc les croisés ne sont pas nuls (résolution en fréquence 2π/L ≈ 0,55, supérieure à bien des écarts entre zéros consécutifs). Dans une fenêtre décadique (L = 2,3) la résolution est 2,7 : les zéros voisins sont indiscernables.")
P("- Troncature : les 'résidus après N zéros' contiennent tous les zéros au-delà de N (jusqu'à l'infini), donc la variance finale V300 n'est pas du bruit mais les 4700+ zéros restants ; c'est ce qui rend les marginales mesurées différentes de 2/|ρ|² (termes croisés avec la queue). Données : 5000 zéros seulement, utilisés seulement dans la vérification du fond.")
P("- Reste brut : psi est une fonction à sauts ; la formule explicite converge lentement (en 1/T) autour des sauts, ses sommes partielles à 300 zéros sont donc mal résolues près de chaque entier de la grille ; la grille générique évite les entiers mais le bruit de saut contribue à V0.")
P("- Reste lissé : le fond exact (x/2 - log 2π + ζ'/ζ(-1)/x - somme triviale à 5 termes) est vérifié numériquement (section 0) ; son erreur résiduelle est donnée là, pas supposée nulle.")
P("- π : version APPROCHÉE. Cible = π(x) + log 2 - Σ_{n<=40} μ(n)/n li(x^(1/n)) (Riemann sans les zéros), comparée à -Σ_ρ li(x^ρ) approché par -2Re(x^ρ/(ρ log x)) (termes en 1/(ρ log x)² omis) ; les termes de zéros des puissances n>=2 (ordre x^(1/4)) et l'intégrale -∫ dt/(t(t²-1)log t) ne sont pas soustraits. Normalisation √x/log x. Un premier essai avec le seul terme -li(√x)/2 (sans les n>=3) donnait V0 = 0,197 (≈ 4 fois la prédiction) : l'écart venait des puissances omises ; la version finale les inclut.")
P("- Les corrélations de la partie 4 portent sur 299 points sur la grille donnée, sans test de signification autre que l'ordre de grandeur 1/sqrt(299) ≈ 0,058 ; l'écart relatif utilisé dépend du bruit des termes croisés avec la queue, non séparé ici.")
P("- Rien ici n'est une borne ni une preuve ; ce sont des mesures sur x ≤ 1e7 pour 300 zéros.")
P(f"Durée d'exécution : {time.time()-t0:.1f} s.")
txt = "\n".join(out)
open(os.path.join(HERE, "e169_marginal_refinement_per_zero_output.md"), "w").write(txt + "\n")
print(txt)
