"""E171 : « la contribution du premier zéro raffine le PLUS le reste de li(x) ; elle s'affaiblit à chaque zéro ;
la première Tour encapsule toutes les autres » -- test direct sur pi(x), Pi(x), li(x), puis dans des mondes témoins.
Partie 1 : formule de Riemann Pi(x) = li(x) - sum_rho li(x^rho) - log 2 + int_x^oo dt/(t(t^2-1)log t), x de 1e2 à 1e7
  (6000 points log-uniformes, crible exact), 5000 zéros publiés.  li(x^rho) = Ei(rho log x), calculé par fraction continue de E1
  (Ei(z) = -E1(-z) + i pi, la partie imaginaire disparaît dans -2 Re), validée contre mpmath.
Partie 2 : mondes témoins, contributions lissées a_n(x) = 2 Re( x^rho / (-rho(rho+1)) ) / sqrt(x), x de 1e1 à 1e13.
Partie 3 : écart relatif entre énergie de deux zéros consécutifs et somme de leurs énergies, contre (T_{n+1}-T_n)*L.
LIMITES : voir la section finale du fichier de sortie."""
import os, time, numpy as np
from scipy.special import expi, exp1
from scipy.stats import spearmanr
try:
    import mpmath as mp
    HAVE_MP = True
except Exception:
    HAVE_MP = False
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []
def P(s=""): out.append(s)
LN10 = np.log(10.0)

# ---------------------------------------------------------------- outils
def E1cf(w, depth):
    f = w + 2 * depth + 1
    for k in range(depth, 0, -1):
        f = w + 2 * (k - 1) + 1 - (k * k) / f
    return np.exp(-w) / f
def depth_for(minz): return 12 if minz >= 60 else (20 if minz >= 25 else 40)
def tterm(Tn, ylog, depth):               # -2 Re li(y^rho) = 2 Re E1(-z), z = rho log y
    z = (0.5 + 1j * Tn) * ylog
    return 2 * np.real(E1cf(-z, depth))

P("# E171 : raffinement de li(x) par les zéros, première Tour, mondes témoins")
P("")
P("Sortie générée par `e171_li_refinement_and_witness_worlds.py` (voir LIMITES en fin de document).")
P("")
# ---------------------------------------------------------------- validation de li(x^rho)
P("## 0. Validation de l'évaluation de li(x^rho)")
if HAVE_MP:
    mp.mp.dps = 30
    worst = 0.0
    for (n, y) in [(0, 6.0), (0, 2.0), (0, 100.0), (0, 1e7), (9, 6.0), (99, 6.0), (999, 6.0), (4999, 6.0), (4999, 1e7), (499, 1234.5), (1, 10.0)]:
        mpv = -2 * float(mp.re(mp.ei(mp.mpc(0.5, T[n]) * mp.log(y))))
        yl = np.array([np.log(y)])
        dp = depth_for(T[n] * np.log(y))
        v = tterm(T[n], yl, dp)[0]
        worst = max(worst, abs(v - mpv) / max(1e-300, abs(mpv)) if abs(mpv) > 1e-8 * np.sqrt(y) else abs(v - mpv) / np.sqrt(y))
    P(f"mpmath {mp.__version__} disponible : 11 couples (zéro, y) comparés, y de 2 à 1e7, profondeur de fraction continue choisie comme dans le calcul ; "
      f"écart maximal (relatif, ou absolu/sqrt(y) si la valeur est ~0) = {worst:.2e}.")
else:
    P("mpmath absent : fraction continue non validée.")
P("")

# ---------------------------------------------------------------- crible et Pi exact
NMAX = 10 ** 7
sv = np.ones(NMAX + 1, bool); sv[:2] = False
for i in range(2, int(NMAX ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
pi_arr = np.cumsum(sv, dtype=np.int32)
def Pi_exact(y):
    s = np.zeros_like(y, dtype=float)
    for j in range(1, 40):
        r = np.floor(y ** (1.0 / j))
        m = r >= 2
        if not m.any(): break
        s[m] += pi_arr[r[m].astype(np.int64)] / j
    return s
def Iint(y):
    ly = np.log(y); s = np.zeros_like(ly)
    for m in range(1, 40): s += exp1(2 * m * ly)
    return s
def rem_fn(y): return Pi_exact(y) - expi(np.log(y)) + np.log(2) - Iint(y)       # = sum_n t_n(y)
def mobius(n):
    r = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

NG = 6000
xs = np.logspace(2, 7, NG); ug = np.log(xs)
pi_true = pi_arr[np.floor(xs).astype(np.int64)].astype(float)
pi_mob = sum(mobius(k) / k * Pi_exact(xs ** (1.0 / k)) for k in range(1, 25))
chk = np.max(np.abs(pi_mob - pi_true))
norm = np.sqrt(xs) / ug
KS = [k for k in (1, 2, 3, 5, 6, 7)]
acc = {}; msk = {}; ylog = {}
for k in KS:
    y = xs ** (1.0 / k); m = y >= 6.0
    msk[k] = m; ylog[k] = ug[m] / k; acc[k] = rem_fn(y[m])
mu = {k: mobius(k) / k for k in KS}
decs = [2, 3, 4, 5, 6]
edges = [np.searchsorted(ug, d * LN10) for d in decs]
dec_slices = [(edges[i], edges[i + 1] if i + 1 < len(edges) else NG) for i in range(len(decs))]
NM = 5000
rms = np.zeros(NM + 1); rms_dec = np.zeros((NM + 1, len(decs)))
supPi = np.zeros(NM + 1); supPi_dec = np.zeros((NM + 1, len(decs)))
supPk = np.zeros(NM + 1); supPk_dec = np.zeros((NM + 1, len(decs)))
tn_rms = np.zeros(NM + 1)
def stats(N):
    e1 = acc[1]
    pe = np.zeros(NG)
    for k in KS: pe[msk[k]] += mu[k] * acc[k]
    rn = e1 / norm
    rms[N] = np.sqrt(np.mean(rn ** 2))
    ae = np.abs(e1); ap = np.abs(pe)
    supPi[N] = ae.max(); supPk[N] = ap.max()
    for i, (a, b) in enumerate(dec_slices):
        rms_dec[N, i] = np.sqrt(np.mean(rn[a:b] ** 2)); supPi_dec[N, i] = ae[a:b].max(); supPk_dec[N, i] = ap[a:b].max()
stats(0)
tcheck_tn = None
for n in range(NM):
    Tn = T[n]
    for k in KS:
        yl = ylog[k]
        t = tterm(Tn, yl, depth_for(Tn * yl.min()))
        acc[k] = acc[k] - t
        if k == 1: tn_rms[n + 1] = np.sqrt(np.mean((t / norm) ** 2))
    stats(n + 1)
t_loop = time.time() - t0
final_norm_rms = rms[NM]

# ---------------------------------------------------------------- Partie 1a
P("## Partie 1. pi(x) et la formule de Riemann (x de 1e2 à 1e7, 6000 points log-uniformes, 5000 zéros)")
P(f"Contrôle du crible : pi(x) = sum_k mu(k)/k Pi(x^(1/k)) exact, écart maximal sur la grille = {chk:.2e}. "
  f"Reste normalisé r(x) = (Pi - li + log 2 - I)/(sqrt(x)/log x) ; RMS à N=0 : {rms[0]:.4f} ; après 5000 zéros : {rms[NM]:.4f}.")
P("")
P("### 1a. RMS du résidu normalisé après N zéros")
P("| N | RMS résidu (global) | " + " | ".join(f"décade 1e{d}" for d in decs) + " |")
P("|---|---|" + "---|" * len(decs))
for N in [0, 1, 2, 3, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000]:
    P(f"| {N} | {rms[N]:.4f} | " + " | ".join(f"{rms_dec[N, i]:.4f}" for i in range(len(decs))) + " |")
P("")
v2 = rms ** 2
v = v2[:-1] - v2[1:]                       # v[n-1] = réduction de variance par le zéro n
vd = rms_dec[:-1] ** 2 - rms_dec[1:] ** 2
P("Réduction marginale par zéro (réduction de l'énergie moyenne r², et de la RMS), zéros 1 à 12, et comparaison à l'énergie propre du zéro")
P("(E[t_n²] normalisée ; pour un zéro isolé orthogonal au reste la réduction serait exactement E[t_n²]).")
P("")
P("| zéro n | T_n | réduction de r² | réduction de RMS | E[t_n²] propre | réduction/propre | RMS_propre·|ρ_n|/√2 |")
P("|---|---|---|---|---|---|---|")
for n in range(1, 13):
    rho_abs = np.hypot(0.5, T[n - 1])
    P(f"| {n} | {T[n-1]:.3f} | {v[n-1]:.5f} | {rms[n-1]-rms[n]:.5f} | {tn_rms[n]**2:.5f} | {v[n-1]/tn_rms[n]**2:.3f} | {tn_rms[n]*rho_abs/np.sqrt(2):.3f} |")
P("")
def inversions(seq):
    idx = np.where(seq[1:] > seq[:-1])[0]
    return idx
v200 = v[:200]
inv200 = inversions(v200); invall = inversions(v)
strongest200 = int(np.argmax(v200)) + 1; strongestall = int(np.argmax(v)) + 1
neg200 = int(np.sum(v200 < 0)); negall = int(np.sum(v < 0))
P(f"- Zéro de plus forte réduction de variance : rang {strongest200} parmi les 200 premiers, rang {strongestall} parmi les 5000.")
P(f"- Réductions négatives (le zéro AUGMENTE la RMS globale) : {neg200} sur 200, {negall} sur 5000.")
P(f"- Décroissance de la réduction marginale (globale) : {len(inv200)} inversions sur 199 couples consécutifs (n ≤ 200), {len(invall)} sur 4999 ; "
  f"premiers couples invertis (rang n+1 réduit plus que n) : {[int(i)+2 for i in inv200[:12]]}.")
tn_inv = inversions(tn_rms[1:201]); tn_inv_all = inversions(tn_rms[1:])
P(f"- Énergie propre E[t_n²] : {len(tn_inv)} inversions (n ≤ 200), {len(tn_inv_all)} (5000).")
P("")
P("Par décade de x (zéros ≤ 200) :")
P("")
P("| décade | zéro de plus forte réduction | inversions (n ≤ 200) | rangs 1..5 : réduction de r² | réductions négatives (n ≤ 200) |")
P("|---|---|---|---|---|")
dec_first_ok = True
for i, d in enumerate(decs):
    vv = vd[:200, i]
    s = int(np.argmax(vv)) + 1
    if s != 1: dec_first_ok = False
    P(f"| 1e{d} | {s} | {len(inversions(vv))} | " + ", ".join(f"{vv[j]:.4f}" for j in range(5)) + f" | {int(np.sum(vv < 0))} |")
P("")
# ---------------------------------------------------------------- 1b
P("### 1b. Erreur maximale (sup sur la grille) après N zéros")
P("Erreur de Pi(x) (somme sur k=1 seule) et de pi(x) = sum_k mu(k)/k Pi(x^(1/k)) reconstruite (les termes k avec x^(1/k) < 6 sont pris exacts, erreur 0), en unités de premiers.")
P("")
P("| N | sup |Pi - Pi_N| | sup |pi - pi_N| |")
P("|---|---|---|")
for N in [0, 1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000]:
    P(f"| {N} | {supPi[N]:.3f} | {supPk[N]:.3f} |")
P("")
incP = int(np.sum(supPi[1:] > supPi[:-1])); incK = int(np.sum(supPk[1:] > supPk[:-1]))
incP200 = int(np.sum(supPi[1:201] > supPi[:200])); incK200 = int(np.sum(supPk[1:201] > supPk[:200]))
P(f"- Monotonie du sup global : Pi : {incP200} hausses sur 200 pas, {incP} sur 5000 ; pi : {incK200} sur 200, {incK} sur 5000.")
P("")
P("Plus petit N tel que le sup sur la décade passe sous un seuil (« >5000 » si jamais) ; ce N est le premier passage, le sup peut remonter ensuite.")
P("")
def first_below(arr, th):
    w = np.where(arr < th)[0]
    return int(w[0]) if len(w) else None
def stay_below(arr, th):
    w = np.where(arr >= th)[0]
    return (int(w[-1]) + 1 if len(w) else 0) if (len(w) == 0 or w[-1] < len(arr) - 1) else None
P("| décade | quantité | N pour sup < 1 (premier / définitif) | sup < 2 | sup < 5 |")
P("|---|---|---|---|---|")
for i, d in enumerate(decs):
    for lab, arr in [("pi", supPk_dec[:, i]), ("Pi", supPi_dec[:, i])]:
        cells = []
        for th in (1, 2, 5):
            f = first_below(arr, th); s = stay_below(arr, th)
            cells.append(f"{f if f is not None else '>5000'} / {s if s is not None else '>5000'}")
        P(f"| 1e{d}..1e{d+1} | {lab} | " + " | ".join(cells) + " |")
P("")
# ---------------------------------------------------------------- 1c
P("### 1c. Résolution : localisation d'un saut de Pi par la reconstruction à N zéros")
P("Dérivée de la reconstruction : Pi_N'(u) = [e^u - 2 e^(u/2) sum_{n<=N} cos(T_n u) - 1/(e^(2u)-1)]/u, u = log x (identique à la dérivée de la formule de Riemann tronquée). "
  "Sauts de Pi : puissances de premiers p^m (hauteur 1/m). Primes isolés p dans [20, 3000] : aucun autre saut à moins de 3π/T_N en u. "
  "Pour chaque prime : position u* du maximum de la dérivée reconstruite dans ±2π/T_N, erreur |u*−log p|, et largeur à mi-hauteur de ce pic (au-dessus du fond −e^u/u de la tendance lisse ; contiguë).")
P("")
pp = np.where(sv[:3001])[0]; pp = pp[pp >= 20]
jumps = []
for p in np.where(sv[:3001])[0]:
    m = 1; q = int(p)
    while q <= 3000 * 3000 and q < 10 ** 7:
        jumps.append((np.log(q), p)); q *= int(p); m += 1
jl = np.array(sorted(j[0] for j in jumps))
def cosdrv(u, N):
    return -2 * np.exp(u / 2) * np.cos(np.outer(u, T[:N])).sum(axis=1)
P("| N | T_N | π/T_N | primes isolés utilisés | médiane |u*−log p| /(π/T_N) | max | médiane FWHM/(π/T_N) | 10e–90e centile FWHM/(π/T_N) |")
P("|---|---|---|---|---|---|---|---|")
res_c = {}
for N in [10, 20, 50, 100, 200, 500, 1000, 2000]:
    w = np.pi / T[N - 1]
    cand = []
    for p in pp:
        lp = np.log(p)
        i = np.searchsorted(jl, lp - 1e-9)
        others = np.concatenate([jl[:i], jl[i + 1:]]) if True else None
        # saut propre = le plus proche de lp
        d = np.abs(jl - lp); j0 = int(np.argmin(d)); oth = np.delete(jl, j0)
        if np.min(np.abs(oth - lp)) > 3 * w: cand.append(p)
    if len(cand) > 40: cand = [cand[i] for i in np.linspace(0, len(cand) - 1, 40).astype(int)]
    errs = []; fw = []
    for p in cand:
        lp = np.log(p); h = w / 40
        uu = lp + h * np.arange(-80, 81)
        G = cosdrv(uu, N) + np.exp(uu) - 1.0 / (np.exp(2 * uu) - 1)
        Hh = G / uu                          # Pi_N'(u)
        bg = np.exp(uu) / uu - Hh.mean() * 0  # tendance lisse (li'): le fond de la dérivée des sauts est 0 une fois li' retiré
        D = Hh - np.exp(uu) / uu             # partie oscillante = delta lissé - li'  -> on la compare à -li'(u)
        base = -np.exp(lp) / lp
        j = int(np.argmax(D)); pk = D[j]
        errs.append(abs(uu[j] - lp) / w)
        half = base + (pk - base) / 2
        a = j
        while a > 0 and D[a - 1] >= half: a -= 1
        b = j
        while b < len(D) - 1 and D[b + 1] >= half: b += 1
        fw.append((b - a + 1) * h / w)
    if len(errs) >= 3:
        res_c[N] = (len(cand), np.median(errs), max(errs), np.median(fw))
        P(f"| {N} | {T[N-1]:.1f} | {w:.5f} | {len(cand)} | {np.median(errs):.3f} | {max(errs):.3f} | {np.median(fw):.3f} | {np.percentile(fw,10):.3f}–{np.percentile(fw,90):.3f} |")
    else:
        P(f"| {N} | {T[N-1]:.1f} | {w:.5f} | {len(cand)} | n/a (trop peu d'isolés) | | | |")
P("")

# ---------------------------------------------------------------- Partie 2 & 3
NZ2 = 1500; NP2 = 5000
Tz = T[:NZ2]
rho0 = 0.5 + 1j * Tz
c0 = -1.0 / (rho0 * (rho0 + 1)); absc = np.abs(rho0 * (rho0 + 1))
def coef(beta, Tn):
    r = beta + 1j * Tn
    return -1.0 / (r * (r + 1))
worlds = [("W0 zêta", None)]
for dl in (0.1, 0.25): worlds.append((f"W1 δ={dl}", ("W1", dl)))
for r in (2, 10, 100):
    for d in (0.1, 0.3): worlds.append((f"W2 rang {r}, d={d}", ("W2", r, d)))
dec2 = list(range(1, 13))
W = {name: {} for name, _ in worlds}
rel_all = []; X_all = []; Tn_all = []; Lall = []
q_stats = []
for k in dec2:
    u = np.linspace(k * LN10, (k + 1) * LN10, NP2, endpoint=False)
    E = np.exp(1j * Tz[:, None] * u[None, :])
    A0 = 2 * np.real(c0[:, None] * E)
    ms0 = (A0 ** 2).mean(axis=1)
    S0 = A0.sum(axis=0)
    rowcache = {}
    for name, spec in worlds:
        if spec is None:
            ms = ms0; ES2 = (S0 ** 2).mean(); A = None
        elif spec[0] == "W1":
            dl = spec[1]
            Ap = 2 * np.real(coef(0.5 + dl, Tz)[:, None] * E) * np.exp(dl * u)[None, :]
            Am = 2 * np.real(coef(0.5 - dl, Tz)[:, None] * E) * np.exp(-dl * u)[None, :]
            Aw = Ap + Am; del Ap, Am
            ms = (Aw ** 2).mean(axis=1); ES2 = (Aw.sum(axis=0) ** 2).mean(); del Aw
        else:
            _, r, d = spec; i = r - 1
            row = 2 * np.real(coef(0.5 + d, Tz[i]) * E[i]) * np.exp(d * u) + 2 * np.real(coef(0.5 - d, Tz[i]) * E[i]) * np.exp(-d * u)
            ms = ms0.copy(); ms[i] = (row ** 2).mean()
            S = S0 - A0[i] + row; ES2 = (S ** 2).mean()
        W[name][k] = dict(share1=ms[0] / ES2, shareSum=ms[0] / ms.sum(), rank=int(np.argmax(ms)) + 1,
                          inv200=int(np.sum(ms[1:200] > ms[:199])), invall=int(np.sum(ms[1:] > ms[:-1])),
                          firstinv=[int(j) + 2 for j in np.where(ms[1:] > ms[:-1])[0][:6]], top=float(ms.max() / ms[0]))
    # Partie 3 : décade entière : dépendance en 1/|rho(rho+1)|
    q = np.sqrt(ms0) * absc / np.sqrt(2)
    gaps = np.diff(Tz); gmin = np.minimum(np.concatenate([[gaps[0]], gaps]), np.concatenate([gaps, [gaps[-1]]]))
    sp_gap = spearmanr(np.abs(q - 1), gmin)[0]; sp_TL = spearmanr(np.abs(q - 1), 1.0 / (Tz * LN10))[0]
    q_stats.append((k, np.mean(np.abs(q - 1)), np.max(np.abs(q - 1)), sp_gap, sp_TL, np.max(1.0 / (2 * Tz * LN10))))
    for m in (1, 2, 4, 8, 16, 32):
        wdt = NP2 // m; L = LN10 / m
        for s in range(m):
            B = A0[:, s * wdt:(s + 1) * wdt]
            e = (B ** 2).mean(axis=1); cr = 2 * (B[:-1] * B[1:]).mean(axis=1)
            rel_all.append(cr / (e[:-1] + e[1:])); X_all.append(np.diff(Tz) * L); Tn_all.append(Tz[:-1]); Lall.append(np.full(NZ2 - 1, L))
    del E, A0
rel = np.abs(np.concatenate(rel_all)); X = np.concatenate(X_all); Tn_ = np.concatenate(Tn_all); Lc = np.concatenate(Lall)

P("## Partie 2. Mondes témoins (contributions lissées a_n, x de 1e1 à 1e13, 1500 premiers zéros, 5000 points par décade)")
P("Étiquette de décade « 1e k » = x ∈ [10^k, 10^(k+1)[. « Variance » = énergie moyenne E[·²] sur la fenêtre (uniforme en log x), non centrée. Une Tour = le(s) membre(s) à la hauteur T_n (dans W1 et pour le zéro remplacé de W2 : la paire 1/2 ± δ à cette hauteur, sommée). "
  "part1 = E[a_1²]/E[S²], S = somme de toutes les Tours ; Σ = part de E[a_1²] dans Σ_n E[a_n²] ; rang = rang de la Tour d'énergie maximale ; inv = nombre de couples consécutifs (n,n+1) où E[a_{n+1}²] > E[a_n²].")
P("")
summary = []
for name, spec in worlds:
    P(f"### {name}")
    P("")
    P("| décade x | part1 (% de E[S²]) | Σ part1 (%) | rang de la Tour la plus forte | max_n E[a_n²]/E[a_1²] | inv (n≤200) | inv (n≤1500) | premiers couples invertis |")
    P("|---|---|---|---|---|---|---|---|")
    first_loss = None
    for k in dec2:
        d = W[name][k]
        if d["rank"] != 1 and first_loss is None: first_loss = k
        P(f"| 1e{k} | {100*d['share1']:.2f} | {100*d['shareSum']:.2f} | {d['rank']} | {d['top']:.3f} | {d['inv200']} | {d['invall']} | {d['firstinv']} |")
    inv_tot = sum(W[name][k]['invall'] for k in dec2); inv200_tot = sum(W[name][k]['inv200'] for k in dec2)
    P("")
    P(f"→ Première décade où la Tour 1 cesse d'être la plus forte : {('1e%d' % first_loss) if first_loss else 'jamais sur 1e1..1e13 (1500 zéros)'} ; "
      f"inversions cumulées sur les 12 décades : {inv200_tot} (n ≤ 200), {inv_tot} (n ≤ 1500).")
    P("")
    summary.append((name, first_loss, inv200_tot, inv_tot, W[name][1]['share1'], W[name][12]['share1']))
P("### Synthèse Partie 2")
P("")
P("| monde | décade où la Tour 1 cesse d'être la plus forte | inversions n≤200 (12 décades) | inversions n≤1500 | part1 en 1e1 (%) | part1 en 1e12 (%) |")
P("|---|---|---|---|---|---|")
for s in summary:
    P(f"| {s[0]} | {('1e%d' % s[1]) if s[1] else 'jamais'} | {s[2]} | {s[3]} | {100*s[4]:.2f} | {100*s[5]:.2f} |")
P("")

P("## Partie 3. Hauteurs irrégulières : dépendance en 1/|ρ(ρ+1)| seul, ou aussi de l'écart aux voisins ?")
P("")
P("### 3a. Énergie d'un zéro isolé sur une décade complète : q_n = sqrt(E[a_n²])·|ρ_n(ρ_n+1)|/√2 (vaut 1 si seule l'amplitude 1/|ρ(ρ+1)| compte)")
P("")
P("| décade | moyenne |q−1| | max |q−1| | borne 1/(2 T_n L) la plus large (n=1) | Spearman(|q−1|, écart min aux voisins) | Spearman(|q−1|, 1/(T_n L)) |")
P("|---|---|---|---|---|---|")
for s in q_stats:
    P(f"| 1e{s[0]} | {s[1]:.2e} | {s[2]:.2e} | {s[5]:.2e} | {s[3]:+.3f} | {s[4]:+.3f} |")
P("")
P("### 3b. Écart relatif ε = (E[(a_n+a_{n+1})²] − E[a_n²] − E[a_{n+1}²]) / (E[a_n²]+E[a_{n+1}²]) contre X = (T_{n+1} − T_n)·L")
P(f"Tous les couples consécutifs n=1..{NZ2-1}, décades 1e1..1e13, fenêtres de longueur L = ln10/m, m ∈ {{1,2,4,8,16,32}} (2.30 à 0.072 en log x) : {len(rel)} mesures. "
  "Enveloppe attendue pour deux cosinus : |ε| ≤ min(1, 2/X) + 1/(T_n L).")
P("")
bins = [(0, 0.5), (0.5, 1), (1, 2), (2, 5), (5, 10), (10, 30), (30, 100), (100, 1e9)]
P("| X = ΔT·L | nombre | médiane |ε| | 90e centile | max |ε| | médiane |ε|·X | max |ε| / enveloppe |")
P("|---|---|---|---|---|---|---|")
env = np.minimum(1, 2 / np.maximum(X, 1e-12)) + 1.0 / (Tn_ * Lc)
for a, b in bins:
    m = (X >= a) & (X < b)
    if m.sum() == 0: continue
    P(f"| [{a}, {b if b < 1e8 else '∞'}) | {int(m.sum())} | {np.median(rel[m]):.3e} | {np.percentile(rel[m],90):.3e} | {rel[m].max():.3e} | {np.median(rel[m]*X[m]):.3f} | {np.max(rel[m]/env[m]):.3f} |")
frac_env = float(np.mean(rel <= env * 1.0001))
sp_X = spearmanr(rel, X)[0]
P("")
P(f"- Fraction des mesures sous l'enveloppe : {100*frac_env:.3f} %. Spearman(|ε|, X) = {sp_X:+.3f}.")
mA = X < 1
P(f"- Pour X < 1 (écart de hauteur petit devant 1/L) : médiane |ε| = {np.median(rel[mA]):.3f}, c'est-à-dire les deux zéros ne s'additionnent PAS en énergie (cohérence). "
  + (f"Pour X ≥ 10 : médiane |ε| = {np.median(rel[X >= 10]):.2e} ({int(np.sum(X >= 10))} mesures ; X maximal atteint = {X.max():.1f}, aucune mesure à X ≥ 30)." if (X >= 10).any() else "Aucune mesure à X ≥ 10."))
P("")

# ---------------------------------------------------------------- verdicts
P("## Verdicts (calculés par le script à partir des mesures ci-dessus)")
P("")
w0 = [s for s in summary if s[0].startswith("W0")][0]
P(f"1. Partie 1a, « le zéro 1 raffine le plus » : zéro de plus forte réduction de variance = rang {strongestall} (global, 5000), {strongest200} (≤ 200) ; "
  f"réduction du zéro 1 : {v[0]:.4f}, du zéro 2 : {v[1]:.4f}, du zéro 3 : {v[2]:.4f}. Décroissance monotone de la réduction marginale : "
  f"{'oui' if len(invall)==0 else 'non'} ({len(inv200)} inversions n ≤ 200, {len(invall)} sur 5000). Zéro 1 le plus fort dans toutes les décades : {'oui' if dec_first_ok else 'non'}.")
P(f"2. Partie 1b : sup de l'erreur monotone en N : {'oui' if incP==0 else 'non'} ({incP} hausses sur 5000 pas pour Pi, {incK} pour pi). sup après 200 zéros : Pi {supPi[200]:.2f}, pi {supPk[200]:.2f} ; après 5000 : Pi {supPi[5000]:.2f}, pi {supPk[5000]:.2f}.")
P(f"3. Partie 1c : voir tableau (rapport médiane d'erreur de position et FWHM à π/T_N).")
P(f"4. Partie 2 : zêta, première Tour la plus forte dans toutes les décades : {'oui' if w0[1] is None else 'non'} ; inversions cumulées n ≤ 1500 : {w0[3]}. "
  "Mondes témoins : voir la synthèse (la propriété « première Tour la plus forte » sépare un monde de zêta seulement si la colonne « décade » y est non vide).")
P(f"5. Partie 3 : la mesure isolée dépend de 1/|ρ(ρ+1)| à max |q−1| = {max(s[2] for s in q_stats):.2e} près ; l'écart aux voisins intervient dans la somme de deux zéros (|ε| décroît avec X, médiane {np.median(rel[mA]):.2f} pour X<1).")
P("")
P("## LIMITES")
P("")
P(f"- Grille finie : 6000 points log-uniformes pour 1e2..1e7 ; les sup sont des sup sur cette grille, pas des bornes, et x générique (π et Π sont des marches, aux sauts l'erreur d'une reconstruction continue est ≥ 1/2 par nature : un seuil < 1 en unités de premiers est contraint par cela).")
P("- Troncature : 5000 zéros (partie 1) et 1500 zéros (parties 2 et 3). Le résidu après 5000 zéros n'est pas nul (série conditionnellement convergente) ; les réductions marginales pour n grand sont dominées par le bruit des zéros omis.")
P("- li(x^ρ) = Ei(ρ log x) est calculé par fraction continue de E1 (pas d'asymptotique tronquée), validée contre mpmath à la précision de la section 0, sur 11 couples seulement ; la partie imaginaire iπ de Ei disparaît dans −2 Re.")
P("- L'intégrale ∫_x^∞ dt/(t(t²−1) log t) est calculée exactement par Σ_m E1(2m log x) (40 termes) ; elle est négligeable aux grands x.")
P("- π(x) reconstruit : les termes μ(k)/k Π(x^{1/k}) avec x^{1/k} < 6 sont pris exacts (erreur 0), ce qui sous-estime l'erreur sur π pour les petites racines ; seuls k ∈ {1,2,3,5,6,7} (μ ≠ 0, x^{1/k} ≥ 6 dans la grille) comptent.")
P("- 1c : la résolution est mesurée sur des primes isolés de [20, 3000] seulement, à partir de la dérivée de la reconstruction (fond de tendance li' retiré pour la mi-hauteur) ; les sauts sont des puissances de premiers ; pour N grand, peu de primes sont isolés au sens 3π/T_N. Ce n'est pas la résolution de π(x) pour x ~ 1e7 (où l'espacement des premiers est inférieur à π/T_N pour tout N ≤ 5000).")
P("- Parties 2 et 3 : x ≤ 1e13 sur les contributions LISSÉES a_n (poids 1/(ρ(ρ+1)), non la formule de π ni de li) ; l'énergie est la moyenne uniforme sur chaque décade en log x ; 5000 points par décade résolvent les cosinus jusqu'à T ≈ 2000 (≈ 7 points par période) ; moyenne non centrée.")
P("- W0 est zêta (données publiées). W1 est le spectre de ζ(s−δ)ζ(s+δ), seul monde ayant une identité arithmétique (poids Λ(n)(n^δ+n^{-δ})). W2 (un zéro remplacé par une paire 1/2 ± d) et son spectre ne sont PAS ceux d'une fonction ayant l'identité arithmétique de zêta (aucune équation fonctionnelle/produit d'Euler démontré) ; ils testent seulement le comportement des sommes de contributions.")
P("- Dans W1 chaque Tour est multipliée par le même type de facteur (x^{±δ}) : l'ordre des énergies par hauteur n'est modifié qu'à travers la différence des coefficients 1/(ρ(ρ+1)) entre β = 1/2 ± δ ; le résultat ne dit rien sur l'ordre des contributions dans la formule de π.")
P("- Les enveloppes de 3b sont des bornes élémentaires pour deux cosinus, vérifiées empiriquement ; elles ne contiennent aucune information sur les zéros hors ligne.")
P("")
dur = time.time() - t0
P(f"Durée totale du script : {dur:.0f} s (dont boucle des 5000 zéros de la partie 1 : {t_loop:.0f} s).")
open(os.path.join(HERE, "e171_li_refinement_and_witness_worlds_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out)); print("durée", dur)
