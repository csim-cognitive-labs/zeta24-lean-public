"""E170 : la Tour du premier zéro encapsule-t-elle la contribution des suivants ? (numérique, numpy seul)
Normalisation : tout divisé par sqrt(x), u = log x ; Tour n (lissée) : a_n(u) = -2 Re( e^{i T_n u} / (rho_n (rho_n+1)) ),
Tour n (brute) : -2 Re( e^{i T_n u} / rho_n ). Amplitude A_n = 2/|rho_n(rho_n+1)| (resp. 2/|rho_n|).
Zéros : data/odlyzko_zeros1_first5000.txt (5000 hauteurs). Grille uniforme en u, x de 2 à 1e13.
LIMITES : voir le fichier de sortie (maximum observé sur grille finie, troncature à 5000 zéros, queue estimée).
"""
import os, time, numpy as np
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
NZ = len(T)
rho = 0.5 + 1j * T
NPTS = 500001
U0, U1 = np.log(2.0), 13 * np.log(10.0)
u = np.linspace(U0, U1, NPTS)
du = u[1] - u[0]
SIGMA = 0.003                                   # noyau gaussien court en u pour la version "kern" : poids exp(-(T sigma)^2/2)
cs = 1.0 / (rho * (rho + 1))
cr = 1.0 / rho
ck = cr * np.exp(-0.5 * (T * SIGMA) ** 2)
VERS = {"smooth": cs, "raw": cr, "kern": ck}
COEF = {k: (-2 * c.real, 2 * c.imag) for k, c in VERS.items()}      # a_n = Er*A + Ei*B
AMP = {k: 2 * np.abs(c) for k, c in VERS.items()}
NS = [1, 2, 3, 5, 10, 20, 50, 100, 300, 1000]
bounds = np.array([0] + NS)                                         # segments [0,1),[1,2),[2,3),[3,5),...,[1000,5000)
# segments : seg j = zéros d'indices bounds[j] .. bounds[j+1]-1 ; dernier segment jusqu'à NZ
K = len(bounds)
segs = {k: np.zeros((NPTS, K)) for k in VERS}
a1 = {k: np.zeros(NPTS) for k in VERS}
a2 = {k: np.zeros(NPTS) for k in VERS}
B = 400
for s in range(0, NPTS, B):
    ub = u[s:s + B]
    E = np.exp(1j * np.outer(ub, T))
    Er, Ei = E.real, E.imag
    for k in VERS:
        A_, B_ = COEF[k]
        M = Er * A_ + Ei * B_
        segs[k][s:s + B] = np.add.reduceat(M, bounds, axis=1)
        a1[k][s:s + B] = M[:, 0]
        a2[k][s:s + B] = M[:, 1]
t_grid = time.time() - t0
total = {k: segs[k].sum(axis=1) for k in VERS}
cum = {k: np.cumsum(segs[k], axis=1) for k in VERS}                 # cum[:, j] = somme des zéros d'indice < bounds[j+1] = N=NS[j]

def tail_after(k, N):   # S_{>N}
    return total[k] - cum[k][:, NS.index(N)]

def rms(x): return float(np.sqrt(np.mean(x ** 2)))
def quant(x, qs=(50, 90, 99, 99.9)): return [float(np.percentile(np.abs(x), q)) for q in qs]

out = []
P = out.append
P("# E170 : la Tour du premier zéro encapsule-t-elle les suivantes ? (sortie du script `e170_first_tower_encapsulation.py`)")
P("")
P(f"Grille : {NPTS} points uniformes en u = log x, x de 2 à 1e13 (pas du = {du:.3e}) ; période de la plus rapide Tour (T = {T[-1]:.1f}) = {2*np.pi/T[-1]:.3e} en u, "
  f"soit {2*np.pi/T[-1]/du:.1f} points par période. 5000 zéros (T_1 = {T[0]:.4f} … T_5000 = {T[-1]:.2f}).")
P("Tout est divisé par sqrt(x). Lissée = coefficient 1/(rho(rho+1)) ; brute = 1/rho ; noyau = brute × exp(-(T·σ)²/2), σ = 0,003 (lissage gaussien en u, largeur 0,003).")
P("")

# ---------------- A
P("## A. Individuel : amplitude de chaque Tour")
for k, lab in [("smooth", "lissée 2/|rho(rho+1)|"), ("raw", "brute 2/|rho|")]:
    mono = bool(np.all(np.diff(AMP[k]) < 0))
    P(f"- {lab} : strictement décroissante en n sur les 5000 zéros : **{mono}**.")
P("")
idx = [1, 2, 3, 5, 10, 20, 50, 100, 300, 1000, 5000]
P("| n | T_n | A_n lissée | A_n/A_1 lissée | A_n brute | A_n/A_1 brute |")
P("|---|---|---|---|---|---|")
for n in idx:
    P(f"| {n} | {T[n-1]:.3f} | {AMP['smooth'][n-1]:.4e} | {AMP['smooth'][n-1]/AMP['smooth'][0]:.4f} | {AMP['raw'][n-1]:.4e} | {AMP['raw'][n-1]/AMP['raw'][0]:.4f} |")
P("")

# ---------------- B
Tm = T[-1]
tail_est_s = (1 / np.pi) * (np.log(Tm / (2 * np.pi)) + 1) / Tm          # ∫_{Tm}^∞ (1/2π) log(T/2π) · 2/T² dT
bud_s = AMP["smooth"][1:].sum()
P("## B. Collectif contre la première Tour (lissée, absolument convergente)")
S2 = total["smooth"] - a1["smooth"]
A1 = AMP["smooth"][0]
qs = quant(S2)
P(f"A_1 = 2/|rho_1(rho_1+1)| = {A1:.5f}.")
P("")
P("| quantité | valeur |")
P("|---|---|")
P(f"| sup grille |S_>=2| | {np.max(np.abs(S2)):.5f} (= {np.max(np.abs(S2))/A1:.3f} A_1) |")
for q, v in zip((50, 90, 99, 99.9), qs):
    P(f"| quantile {q} % de |S_>=2| | {v:.5f} ({v/A1:.3f} A_1) |")
P(f"| fraction de la grille où |S_>=2| > A_1 | {np.mean(np.abs(S2) > A1):.5f} |")
P(f"| fraction où |S_>=2| > |a_1(x)| (instantané) | {np.mean(np.abs(S2) > np.abs(a1['smooth'])):.5f} |")
P(f"| RMS(S_>=2) | {rms(S2):.5f} ; A_1/sqrt2 = {A1/np.sqrt(2):.5f} ; ratio = {rms(S2)/(A1/np.sqrt(2)):.4f} |")
P(f"| RMS(a_1) sur la grille (contrôle) | {rms(a1['smooth']):.5f} |")
P(f"| RMS incohérent prédit sqrt(Σ_(n=2..5000) A_n²/2) | {np.sqrt(np.sum(AMP['smooth'][1:]**2)/2):.5f} |")
P(f"| budget d'amplitude Σ_(n=2..5000) A_n | {bud_s:.5f} ({bud_s/A1:.3f} A_1) |")
P(f"| queue estimée n>5000 (densité (1/2π)log(T/2π), A≈2/T²) | {tail_est_s:.3e} |")
P(f"| budget estimé total Σ_(n>=2) A_n | {bud_s+tail_est_s:.5f} ({(bud_s+tail_est_s)/A1:.3f} A_1) |")
P("")
P("Lecture du budget : si le budget d'amplitude dépasse A_1, l'encapsulation par amplitude seule n'est pas garantie ; l'observé dépend des phases (sup sur grille).")
P("")

# ---------------- C
def cascade(k, label, est_tail):
    P(f"### {label}")
    P("")
    P("| N | A_N | sup|S_>N|/A_N | RMS(S_>N)/(A_N/√2) | frac |S_>N|>A_N | budget Σ_(n>N)A_n / A_N | frac |S_>N|>|a_N| (N=1,2) |")
    P("|---|---|---|---|---|---|---|")
    res = []
    for N in NS:
        S = tail_after(k, N)
        AN = AMP[k][N - 1]
        bud = AMP[k][N:].sum() + (est_tail if est_tail else 0.0)
        inst = ""
        if N == 1: inst = f"{np.mean(np.abs(S) > np.abs(a1[k])):.5f}"
        if N == 2: inst = f"{np.mean(np.abs(S) > np.abs(a2[k])):.5f}"
        r_sup = np.max(np.abs(S)) / AN
        r_rms = rms(S) / (AN / np.sqrt(2))
        fr = np.mean(np.abs(S) > AN)
        res.append((N, r_sup, r_rms, fr))
        P(f"| {N} | {AN:.4e} | {r_sup:.3f} | {r_rms:.3f} | {fr:.5f} | {bud/AN:.2f} | {inst} |")
    P("")
    return res

P("## C. Emboîtement en cascade : la Tour N encapsule-t-elle la somme de toutes les suivantes ?")
P("(budget : pour la lissée, queue estimée n>5000 incluse ; pour brute et noyau, budget tronqué à 5000, sans estimation.)")
P("")
resC = cascade("smooth", "C. lissée", tail_est_s)
for N, rs, rr, fr in resC:
    pass
firstN_break = [N for N, rs, rr, fr in resC if fr > 0.0]
P(f"Lissée : plus petit N de la liste avec un dépassement (|S_>N| > A_N) observé sur la grille : {min(firstN_break) if firstN_break else 'aucun'} ; "
  f"liste des N sans dépassement : {[N for N,rs,rr,fr in resC if fr==0.0]}.")
P("")

# ---------------- D
P("## D. Version brute (1/rho) et version à noyau court")
P("**ATTENTION** : la somme brute tronquée à 5000 zéros n'est pas la somme (série conditionnellement convergente ; Σ 1/|rho| diverge) ; près des puissances de premiers "
  "elle présente un phénomène de Gibbs (dépassement ~ 9 % du saut de ψ). Les résultats D-brute décrivent la somme partielle, pas la fonction.")
P("")
for k, lab in [("raw", "brute tronquée 5000")]:
    S2k = total[k] - a1[k]
    A1k = AMP[k][0]
    qk = quant(S2k)
    P(f"### D-B. {lab} : première Tour contre S_>=2")
    P("")
    P("| quantité | valeur |")
    P("|---|---|")
    P(f"| A_1 = 2/|rho_1| | {A1k:.5f} |")
    P(f"| sup grille |S_>=2| | {np.max(np.abs(S2k)):.4f} ({np.max(np.abs(S2k))/A1k:.2f} A_1) |")
    for q, v in zip((50, 90, 99, 99.9), qk):
        P(f"| quantile {q} % | {v:.4f} ({v/A1k:.2f} A_1) |")
    P(f"| fraction |S_>=2| > A_1 | {np.mean(np.abs(S2k) > A1k):.5f} |")
    P(f"| fraction |S_>=2| > |a_1(x)| | {np.mean(np.abs(S2k) > np.abs(a1[k])):.5f} |")
    P(f"| RMS(S_>=2) / (A_1/√2) | {rms(S2k)/(A1k/np.sqrt(2)):.3f} |")
    P(f"| budget tronqué Σ_(n=2..5000) A_n | {AMP[k][1:].sum():.3f} ({AMP[k][1:].sum()/A1k:.1f} A_1), divergent en log |")
    P("")
resD = cascade("raw", "D-C. brute tronquée, cascade", None)
P("")
S2k = total["kern"] - a1["kern"]
A1k = AMP["kern"][0]
P("### D-K. noyau court (σ = 0,003 en u) : première Tour contre S_>=2")
P("")
P("| quantité | valeur |")
P("|---|---|")
P(f"| A_1 (pondérée) | {A1k:.5f} |")
P(f"| sup grille |S_>=2| | {np.max(np.abs(S2k)):.4f} ({np.max(np.abs(S2k))/A1k:.2f} A_1) |")
for q, v in zip((50, 90, 99, 99.9), quant(S2k)):
    P(f"| quantile {q} % | {v:.4f} ({v/A1k:.2f} A_1) |")
P(f"| fraction |S_>=2| > A_1 | {np.mean(np.abs(S2k) > A1k):.5f} |")
P(f"| fraction |S_>=2| > |a_1(x)| | {np.mean(np.abs(S2k) > np.abs(a1['kern'])):.5f} |")
P(f"| RMS(S_>=2) / (A_1/√2) | {rms(S2k)/(A1k/np.sqrt(2)):.3f} |")
P(f"| poids du noyau à T_5000 | {np.exp(-0.5*(T[-1]*SIGMA)**2):.2e} (troncature négligeable pour la somme à noyau) |")
P("")
resK = cascade("kern", "D-K. noyau court, cascade", None)

# ---------------- E
P("## E. Monde hypothétique : zéro 2 remplacé par une paire 1/2 ± d à la hauteur T_2")
P("**Ce spectre modifié n'est pas celui d'une fonction ayant l'identité arithmétique de zêta** (ni équation fonctionnelle sous forme de quatre zéros, ni poids premiers Λ(n) ; "
  "chaque membre est ici simplement un terme -2Re(x^(β+iT)/(ρ(ρ+1)))/√x ajouté à la main). Version lissée seulement.")
P("")
W = int(round(1.0 / du))                       # fenêtre de largeur 1 en u
nwin = NPTS // W
def window_sup(S): return np.abs(S[:nwin * W]).reshape(nwin, W).max(axis=1)
uwin = u[:nwin * W].reshape(nwin, W)[:, 0]
def durable(S, A):
    ws = window_sup(S)
    below = np.where(ws <= A)[0]
    first_exc = np.where(ws > A)[0]
    fe = float(np.exp(uwin[first_exc[0]])) if len(first_exc) else None
    if len(below) == 0: return fe, float(np.exp(uwin[0])), ws
    if below[-1] == nwin - 1: return fe, None, ws
    return fe, float(np.exp(uwin[below[-1] + 1])), ws
fe0, du0, ws0 = durable(S2, A1)
bud3 = AMP["smooth"][2:].sum() + tail_est_s
decs = list(range(0, 13))
def dec_frac(S, A):
    r = []
    for k in decs:
        m = (u >= max(U0, k * np.log(10))) & (u < (k + 1) * np.log(10)) if k < 12 else (u >= 12 * np.log(10))
        r.append(np.mean(np.abs(S[m]) > A))
    return r
P("| scénario | 1er x avec fenêtre-sup > A_1 | x à partir duquel TOUTES les fenêtres (largeur 1 en u) ont sup > A_1 | fraction grille |S|>A_1 | sup|S|/A_1 sur x>1e10 | horizon prédit amplitude membre haut = A_1 | horizon prédit membre haut = budget (n>=3, queue incluse) |")
P("|---|---|---|---|---|---|---|")
rowsE = []
ZER = np.where(u > 10 * np.log(10))[0][0]
P(f"| zêta (aucune modif) | {fe0 if fe0 else 'jamais'} | {du0 if du0 else 'jamais'} | {np.mean(np.abs(S2) > A1):.5f} | {np.max(np.abs(S2[ZER:]))/A1:.3f} | - | - |")
decE = {"zêta": dec_frac(S2, A1)}
T2 = T[1]
for d in (0.05, 0.1, 0.3):
    SE = S2 - a2["smooth"]
    for beta in (0.5 - d, 0.5 + d):
        r = beta + 1j * T2
        c = 1.0 / (r * (r + 1))
        SE = SE - 2 * np.real(np.exp((beta - 0.5) * u) * np.exp(1j * T2 * u) * c)
    fe, dur, ws = durable(SE, A1)
    Aup = 2 / abs((0.5 + d + 1j * T2) * (1.5 + d + 1j * T2))
    hA = np.exp(np.log(A1 / Aup) / d)
    hB = np.exp(np.log(bud3 / Aup) / d)
    P(f"| paire d = {d} | {fe:.3e} | {('%.3e' % dur) if dur else 'jamais durablement'} | {np.mean(np.abs(SE) > A1):.5f} | {np.max(np.abs(SE[ZER:]))/A1:.3f} | {hA:.3e} | {hB:.3e} |")
    decE[f"d={d}"] = dec_frac(SE, A1)
    rowsE.append((d, fe, dur, hA, hB))
P("")
P("Fraction de la grille où |somme des suivants| > A_1, par décade de x (décade k = x dans [10^k, 10^(k+1)[ ; la décade 0 commence à x = 2 ; la décade 12 va jusqu'à 1e13) :")
P("")
P("| scénario | " + " | ".join(f"1e{k}" for k in decs) + " |")
P("|---|" + "---|" * len(decs))
for lab, fr in decE.items():
    P(f"| {lab} | " + " | ".join(f"{v:.3f}" for v in fr) + " |")
P("")
P(f"Budget Σ_(n>=3) A_n (queue incluse) = {bud3:.5f} ; A_1 = {A1:.5f} ; A_2 = {AMP['smooth'][1]:.5f}. Horizon prédit = x tel que 2e^(d·u)/|rho'(rho'+1)| (rho' = 1/2+d+iT_2) = A_1, resp. = budget.")
P("")

# ---------------- F
P("## F. Où se produisent les plus grands |S_>=2| (lissée et brute tronquée)")
# sieve
LIM = 10 ** 7
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
pr = np.nonzero(sv)[0]
pp = [pr]
for p in pr[pr <= int(LIM ** 0.5)]:
    q = int(p) * int(p)
    while q <= LIM:
        pp.append(np.array([q])); q *= int(p)
ppw = np.sort(np.concatenate(pp)); lpp = np.log(ppw.astype(float))
def peaks(S, nmax=10, sep=0.3):
    y = np.abs(S)
    lm = np.where((y[1:-1] > y[:-2]) & (y[1:-1] >= y[2:]))[0] + 1
    lm = lm[np.argsort(-y[lm])]
    chosen = []
    for i in lm:
        if all(abs(u[i] - u[j]) > sep for j in chosen):
            chosen.append(i)
            if len(chosen) == nmax: break
    return chosen
for k, lab, S, A in [("smooth", "lissée", S2, A1), ("raw", "brute tronquée 5000", total["raw"] - a1["raw"], AMP["raw"][0])]:
    P(f"### F. {lab} : 10 plus grands pics de |S_>=2| (séparés d'au moins 0,3 en u)")
    P("")
    P("| rang | x | u | |S_>=2| | /A_1 | puissance de premier la plus proche (x ≤ 1e7) | écart en u | espacement moyen local des puissances de premiers (≈ log x / x) |")
    P("|---|---|---|---|---|---|---|---|")
    for r_, i in enumerate(peaks(S), 1):
        x = np.exp(u[i])
        if x <= LIM:
            j = np.argmin(np.abs(lpp - u[i]))
            near, dd = int(ppw[j]), abs(lpp[j] - u[i])
            sp = np.log(x) / x
            P(f"| {r_} | {x:.5g} | {u[i]:.4f} | {abs(S[i]):.4f} | {abs(S[i])/A:.3f} | {near} | {dd:.2e} | {sp:.2e} |")
        else:
            P(f"| {r_} | {x:.5g} | {u[i]:.4f} | {abs(S[i]):.4f} | {abs(S[i])/A:.3f} | hors crible | - | - |")
    P("")
# répartition par décade du top 0.1%
for k, lab, S in [("smooth", "lissée", S2), ("raw", "brute tronquée", total["raw"] - a1["raw"])]:
    thr = np.percentile(np.abs(S), 99.9)
    top = np.abs(S) >= thr
    cnt = []
    for kk in decs:
        m = (u >= max(U0, kk * np.log(10))) & (u < (kk + 1) * np.log(10)) if kk < 12 else (u >= 12 * np.log(10))
        cnt.append((top & m).sum() / max(1, m.sum()))
    P(f"Part de chaque décade de x dans les points du top 0,1 % de |S_>=2| ({lab}), rapportée à la part de grille (1 = uniforme) : "
      + ", ".join(f"1e{kk}: {c/ (top.sum()/NPTS):.2f}" for kk, c in zip(decs, cnt)))
P("")
# valeurs aux puissances de premiers (x <= 2e4) contre grille sur la même plage
mask_pp = ppw <= 20000
upp = np.log(ppw[mask_pp].astype(float))
def eval_at(uu, k):
    A_, B_ = COEF[k]
    res = np.zeros(len(uu))
    for s in range(0, len(uu), 300):
        E = np.exp(1j * np.outer(uu[s:s + 300], T))
        M = E.real * A_ + E.imag * B_
        res[s:s + 300] = M.sum(axis=1) - M[:, 0]
    return res
P("Valeurs de |S_>=2| exactement en x = puissance de premier (x ≤ 2·10⁴, " + str(int(mask_pp.sum())) + " points) contre la grille sur x ∈ [2, 2·10⁴] :")
P("")
P("| version | médiane aux p^k | q99 aux p^k | max aux p^k | médiane grille | q99 grille | max grille |")
P("|---|---|---|---|---|---|---|")
gm = u <= np.log(20000)
for k, S in [("smooth", S2), ("raw", total["raw"] - a1["raw"])]:
    v = np.abs(eval_at(upp, k)); g = np.abs(S[gm])
    P(f"| {k} | {np.median(v):.4f} | {np.percentile(v,99):.4f} | {v.max():.4f} | {np.median(g):.4f} | {np.percentile(g,99):.4f} | {g.max():.4f} |")
P("")

# ---------------- LIMITES
P("## LIMITES")
P("- Grille finie (500001 points, 29,2 unités de u) : tous les « sup » sont des maxima observés sur la grille, pas des bornes ; un pic plus fin que le pas peut échapper (pas ≈ 1/10 de la période la plus rapide, donc erreur de sup de l'ordre de quelques % de l'amplitude de chaque composante rapide, non mesurée).")
P("- Troncature à 5000 zéros : la lissée omet une queue d'amplitude estimée à peine " + f"{tail_est_s:.2e} (estimation par la densité moyenne, pas calculée sur les zéros) ; la brute et le noyau ne s'y comparent pas : la brute tronquée n'est pas la somme (Gibbs, divergence en log), et les phénomènes à x grand (> ~1e13, ou fines structures) ne sont pas représentés.")
P("- Les quantiles et fractions décrivent la mesure uniforme en u = log x, pas la densité naturelle en x.")
P("- La notion « durablement » en E est définie par des fenêtres de largeur 1 en u ; un autre choix donne une autre date. L'horizon d'amplitude prédit compare deux amplitudes, ce n'est pas un franchissement certifié.")
P("- E n'est pas un monde arithmétique cohérent (voir plus haut) ; ses résultats ne disent rien sur l'existence d'un tel zéro dans zêta.")
P("- Distance aux puissances de premiers en F : au-delà de x ≈ 1e3 l'espacement des puissances de premiers (≈ log x / x) est plus petit que le pas de la grille, la proximité n'y est pas discriminante.")
P("- Cette mesure ne dit rien de RH ; elle teste uniquement la phrase d'encapsulation sur 5000 zéros publiés.")
P("")
P(f"Durée : grille {t_grid:.0f} s ; total {time.time()-t0:.0f} s.")
open(os.path.join(HERE, "e170_first_tower_encapsulation_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
