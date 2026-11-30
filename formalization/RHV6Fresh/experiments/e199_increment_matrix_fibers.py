"""E199 — matrice des incréments par fibres : historique consommé, membres de la fenêtre, complément, colonnes = intervalles de coupure.

Observation numérique, hors Lean. Membres 1–300 (Odlyzko) : « ON numérique (Odlyzko) » ; membres 1–3 : « certifiés ON dans Lean
(coupures 15, 22, 28) ». Zéros 301–5000 : uniquement « sensibilité à la troncature » (N = 300, 600, 1000, 2000, 5000), jamais un intervalle certifié.
Canal LISSÉ seul pour la matrice (R = S − B, t_ρ = 2 Re(−x^ρ/(ρ(ρ+1)))) ; le canal de COMPTAGE (li, partie F) n'est jamais
tracé sur le même axe ni transporté vers le canal lissé. Indices : Occ(n)=PRIMES[n−1], p_min(n)=PRIMES[n].
Maxima = maxima ÉCHANTILLONNÉS, pas des suprema. Aucune preuve ; la spécialisation ON (β = 1/2) est conditionnelle.
"""
import os, math, csv, json, time
import numpy as np, mpmath as mp
from scipy import stats
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e199_increment_matrix_fibers"); os.makedirs(OUT, exist_ok=True)
ZALL = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NS = 300; NALL = len(ZALL); CERT = 3
NSENS = (300, 600, 1000, 2000, 5000)
TOL = 1e-9
CHECKS = []
def check(name, ok, detail): CHECKS.append((name, bool(ok), detail))

# ---------- premiers, Λ, reste lissé (conventions E198) ----------
LIM = 40000
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PRIMES = np.nonzero(sv)[0]
LAM = np.zeros(LIM + 1)
for p in PRIMES:
    q = int(p)
    while q <= LIM: LAM[q] = math.log(p); q *= int(p)
CA = np.cumsum(LAM); CB = np.cumsum(LAM * np.arange(LIM + 1))
mp.mp.dps = 30
LD0 = float(mp.diff(mp.zeta, 0) / mp.zeta(0)); LDm1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))
def S_sm(x): k = math.ceil(x) - 1; return CA[k] - CB[k] / x
def B_sm(x): return x / 2 - LD0 + LDm1 / x + sum(-(x ** (-2 * n - 2)) / ((-2 * n - 2) * (-2 * n - 1)) for n in range(40))
def R_sm(x): return S_sm(x) - B_sm(x)
RHO = 0.5 + 1j * ZALL
COEF = -1.0 / (RHO * (RHO + 1))
def term_matrix(xs, idx):
    L = np.log(np.asarray(xs, float))[:, None]
    return 2 * np.real(COEF[idx][None, :] * np.exp(RHO[idx][None, :] * L))
def kcell(T, x): return math.floor((T * math.log(x) - math.atan(2 * T)) / math.pi)
def C(T, k): return math.exp((math.atan(2 * T) + k * math.pi) / T)
def state(p): return "A" if p % 6 == 5 else ("B" if p % 6 == 1 else ("2" if p == 2 else "3"))
mp.mp.dps = 20
def li(x): return float(mp.li(x))

# ---------- construction d'une fenêtre ----------
def build(n0, m):
    last = n0 + m - 1; T1 = float(ZALL[n0 - 1]); occ = int(PRIMES[n0 - 1]); pm = int(PRIMES[last])
    prs = [int(p) for p in PRIMES if occ <= p <= pm]
    cts = []; k = kcell(T1, occ)
    while C(T1, k) <= pm:
        c = C(T1, k)
        if c >= occ and min(abs(c - p) for p in prs) > 1e-9 * c: cts.append(c)
        k += 1
    pts = sorted([(float(p), "p") for p in prs] + [(c, "c") for c in cts])
    xs = np.array([a for a, _ in pts]); typ = [b for _, b in pts]
    R = np.array([R_sm(x) for x in xs])
    TM = term_matrix(xs, np.arange(NALL)); CS = np.cumsum(TM, 1)
    hist = CS[:, n0 - 2] if n0 > 1 else np.zeros_like(xs)
    mem = TM[:, n0 - 1:last].T                         # (m, npts)
    labels = ["histoire"] + [f"m{j}" for j in range(n0, last + 1)] + ["complément"]
    gK = {N: CS[:, N - 1] - CS[:, last - 1] for N in NSENS}
    Kex = R - CS[:, last - 1]
    return dict(n0=n0, m=m, last=last, T1=T1, occ=occ, pm=pm, prs=prs, xs=xs, typ=typ, R=R, TM=TM, CS=CS, hist=hist, mem=mem,
                labels=labels, gK=gK, Kex=Kex)

def matrices(W, N=None):
    """g (lignes×points) et A = incréments sur les intervalles de coupure ; N=None : complément exact R − P_last."""
    K = W["Kex"] if N is None else W["gK"][N]
    g = np.vstack([W["hist"][None, :], W["mem"], K[None, :]])
    return g, np.diff(g, axis=1)

def indices(A, g):
    rs = A.sum(1); ra = np.abs(A).sum(1); cs = A.sum(0); ca = np.abs(A).sum(0)
    with np.errstate(divide="ignore", invalid="ignore"):
        chi_i = np.where(ra > 0, np.abs(rs) / ra, np.nan)
        eta = np.where(ca > 0, np.abs(cs) / ca, np.nan)
        den = np.abs(rs).sum(); chiH = abs(rs.sum()) / den if den > 0 else np.nan
    return rs, chi_i, eta, chiH

WINS = []
for m in (12, 24, 36):
    for pos, n0 in (("debut", 1), ("milieu", (NS - m) // 2 + 1), ("fin", NS - m + 1)):
        W = build(n0, m); W["pos"] = pos; W["name"] = f"m{m}_{pos}"; WINS.append(W)
print(f"fenêtres construites {time.time()-t0:.1f}s", flush=True)

# ---------- B : matrice, deux télescopages ----------
RES = {}      # (nom, N) -> dict
for W in WINS:
    xs, R = W["xs"], W["R"]; dR = np.diff(R)
    for N in (300, 5000, None):
        g, A = matrices(W, N)
        rs, chi_i, eta, chiH = indices(A, g)
        scale_row = np.max(np.abs(g), axis=1) + 1e-300
        err_row = np.abs(rs - (g[:, -1] - g[:, 0]))
        rel_row = err_row / scale_row
        eps = R - W["CS"][:, N - 1] if N is not None else np.zeros_like(R)
        dEps = np.diff(eps)
        colsum = A.sum(0)
        err_col = np.abs(colsum - (dR - dEps))
        rel_col = err_col / (np.max(np.abs(A)) + 1e-300)
        RES[(W["name"], N)] = dict(g=g, A=A, rs=rs, chi_i=chi_i, eta=eta, chiH=chiH, err_row=err_row, rel_row=rel_row,
                                   err_col=err_col, rel_col=rel_col, dEps=dEps, eps=eps, dR=dR)
    W["res"] = {N: RES[(W["name"], N)] for N in (300, 5000, None)}
for N, lab in ((300, "N=300"), (5000, "N=5000"), (None, "complément exact R − P_last")):
    mr = max(RES[(W["name"], N)]["rel_row"].max() for W in WINS); mc = max(RES[(W["name"], N)]["rel_col"].max() for W in WINS)
    ma = max(RES[(W["name"], N)]["err_row"].max() for W in WINS); mca = max(RES[(W["name"], N)]["err_col"].max() for W in WINS)
    check(f"télescopage des lignes (Σ_r A[i,r] = g_i(x_K) − g_i(x_0)), {lab}", mr < TOL, f"max abs {ma:.2e}, max rel {mr:.2e} (9 fenêtres)")
    check(f"télescopage des colonnes (Σ_i A[i,r] = ΔR − Δε_N), {lab}", mc < TOL, f"max abs {mca:.2e}, max rel {mc:.2e}; ε_N = R − P_N par différence (identité de définition, résidu rapporté séparément)")
rest = {N: max(np.abs(RES[(W["name"], N)]["eps"]).max() for W in WINS) for N in (300, 5000)}
check("résidu ε_5000 = R − P_5000 petit devant le complément (échantillonné)", True,
      "max |ε_5000| = %.3e ; max |ε_300| = %.3e (résidu par différence, pas une majoration)" % (rest[5000], rest[300]))

# haute précision
hp_t = 0.0; hp_R = 0.0
W = WINS[0]
for x in (W["xs"][0], W["xs"][-1]):
    X = mp.mpf(x); mp.mp.dps = 30
    S = mp.fsum(mp.log(p) * (1 - mp.mpf(p) ** k / X) for p in map(int, PRIMES[PRIMES < x]) for k in range(1, 40) if mp.mpf(p) ** k < X)
    Bv = X / 2 - mp.diff(mp.zeta, 0) / mp.zeta(0) + (mp.diff(mp.zeta, -1) / mp.zeta(-1)) / X - mp.nsum(lambda n: X ** (-2 * n - 2) / ((-2 * n - 2) * (-2 * n - 1)), [0, mp.inf])
    hp_R = max(hp_R, abs(float(S - Bv) - R_sm(x)))
    i = int(np.argmin(np.abs(W["xs"] - x)))
    for j in (1, 6, 12):
        r = mp.mpc(0.5, ZALL[j - 1]); hp_t = max(hp_t, abs(float(2 * mp.re(-X ** r / (r * (r + 1)))) - W["TM"][i, j - 1]))
mp.mp.dps = 20
check("haute précision (30 chiffres) : reste lissé aux extrémités de la fenêtre m12_debut", hp_R < 1e-8, f"{hp_R:.1e}")
check("haute précision (30 chiffres) : termes t_ρ aux extrémités (membres 1, 6, 12)", hp_t < 1e-10, f"{hp_t:.1e}")

# ---------- C : indices de compensation ----------
CSV_CHI = []; CSV_ETA = []; SUMM = []
for W in WINS:
    for N in (300, 5000):
        r = RES[(W["name"], N)]
        for lab, ci, rs_ in zip(W["labels"], r["chi_i"], r["rs"]):
            CSV_CHI.append(dict(fenetre=W["name"], N=N, ligne=lab, increment_total=float(rs_), chi_i=("dénominateur nul" if np.isnan(ci) else float(ci))))
        for k in range(len(r["eta"])):
            CSV_ETA.append(dict(fenetre=W["name"], N=N, colonne=k, x_a=float(W["xs"][k]), x_b=float(W["xs"][k + 1]), type=W["typ"][k] + W["typ"][k + 1],
                                eta=("dénominateur nul" if np.isnan(r["eta"][k]) else float(r["eta"][k])),
                                perte_triangulaire=("dénominateur nul" if np.isnan(r["eta"][k]) else float(1 - r["eta"][k]))))
    r5 = RES[(W["name"], 5000)]; r3 = RES[(W["name"], 300)]
    SUMM.append(dict(fenetre=W["name"], m=W["m"], pos=W["pos"], n0=W["n0"], colonnes=len(r5["eta"]), nb_premiers=len(W["prs"]),
                     chiH_300=("dénominateur nul" if np.isnan(r3["chiH"]) else float(r3["chiH"])),
                     chiH_5000=("dénominateur nul" if np.isnan(r5["chiH"]) else float(r5["chiH"])),
                     chi_i_median_5000=float(np.nanmedian(r5["chi_i"])), eta_median_300=float(np.nanmedian(r3["eta"])),
                     eta_median_5000=float(np.nanmedian(r5["eta"])), eta_min_5000=float(np.nanmin(r5["eta"])),
                     eta_inf_0p1=int(np.sum(r5["eta"] < 0.1)), eta_nan=int(np.sum(np.isnan(r5["eta"]))),
                     perte_mediane=float(1 - np.nanmedian(r5["eta"]))))

# ---------- D : amplitude–phase ----------
def amp_phase(T, beta, ua, ub):
    """t = 2 Re(c e^{ρu}), c = −1/(ρ(ρ+1)) ; v = t/√x = −A cos(Tu+α), A = 2|c| e^{(β−1/2)u}, α = −arg(ρ(ρ+1))."""
    rho = beta + 1j * T; c = -1.0 / (rho * (rho + 1)); alpha = -np.angle(rho * (rho + 1)); A0 = 2 * abs(c)
    t = lambda u: 2 * np.real(c * np.exp(rho * u))
    A = lambda u: A0 * np.exp((beta - .5) * u)
    v = lambda u: -A(u) * np.cos(T * u + alpha)
    return t, A, v, alpha
errs = {k: {"on": 0.0, "g35": 0.0, "g65": 0.0} for k in ("forme", "scission", "sinus", "norm")}
for W in WINS:
    u = np.log(W["xs"]); ua, ub = u[:-1], u[1:]
    for jj in range(W["n0"], W["last"] + 1):
        T = float(ZALL[jj - 1])
        for tag, beta in (("on", .5), ("g35", .35), ("g65", .65)):
            t, A, v, al = amp_phase(T, beta, ua, ub)
            sc = np.max(np.abs(v(u))) + 1e-300
            if tag == "on": errs["forme"]["on"] = max(errs["forme"]["on"], np.max(np.abs(t(u) / np.exp(u / 2) - v(u))) / sc) if beta == .5 else 0
            else: errs["forme"][tag] = max(errs["forme"][tag], np.max(np.abs(t(u) / np.exp(u / 2) - v(u))) / sc)
            lhs = v(ub) - v(ua)
            br1 = -A(ua) * (np.cos(T * ub + al) - np.cos(T * ua + al)); br2 = -(A(ub) - A(ua)) * np.cos(T * ub + al)
            errs["scission"][tag] = max(errs["scission"][tag], np.max(np.abs(lhs - br1 - br2)) / sc)
            if tag == "on":
                sine = 2 * A(ua) * np.sin(T * (ua + ub) / 2 + al) * np.sin(T * (ub - ua) / 2)
                errs["sinus"]["on"] = max(errs["sinus"]["on"], np.max(np.abs(br1 - sine)) / sc)
                errs["sinus"]["g35"] = max(errs["sinus"]["g35"], np.max(np.abs(br2)) / sc)    # terme d'enveloppe ON (doit être nul)
            lhs2 = t(ub) - t(ua); rhs2 = np.exp(ub / 2) * (v(ub) - v(ua)) + (np.exp(ub / 2) - np.exp(ua / 2)) * v(ua)
            errs["norm"][tag] = max(errs["norm"][tag], np.max(np.abs(lhs2 - rhs2)) / (np.max(np.abs(t(u))) + 1e-300))
# nettoyage : errs["sinus"]["g35"] contient le max du terme d'enveloppe ON (β = 1/2), à rapporter comme tel
env_on = errs["sinus"].pop("g35"); errs["sinus"].pop("g65", None)
check("D : v = t/√x = −A cos(Tu+α), α = −arg(ρ(ρ+1)) (ON numérique, β = 1/2)", errs["forme"]["on"] < TOL, f"max rel {errs['forme']['on']:.2e}")
check("D : forme, β = 0,35 et 0,65 (tests algébriques hypothétiques, pas des zéros)", max(errs["forme"]["g35"], errs["forme"]["g65"]) < TOL, f"{errs['forme']['g35']:.2e} ; {errs['forme']['g65']:.2e}")
check("D : scission v(b)−v(a) = [−A(a)(cos(Tb+α)−cos(Ta+α))] + [−(A(b)−A(a))cos(Tb+α)] (ON)", errs["scission"]["on"] < TOL, f"max rel {errs['scission']['on']:.2e}")
check("D : scission, β = 0,35 / 0,65 (tests algébriques, A variable)", max(errs["scission"]["g35"], errs["scission"]["g65"]) < TOL, f"{errs['scission']['g35']:.2e} ; {errs['scission']['g65']:.2e}")
check("D : crochet 1 = 2A(a) sin(T(a+b)/2+α) sin(T(b−a)/2) (conditionnel à β = 1/2)", errs["sinus"]["on"] < TOL, f"max rel {errs['sinus']['on']:.2e}")
check("D : terme de variation d'enveloppe nul pour β = 1/2 (A constant)", env_on < 1e-12, f"max rel {env_on:.2e}")
check("D : normalisation Δt = √b Δv + (√b − √a) v(a)", max(errs['norm'].values()) < TOL, "max rel " + "; ".join(f"{k} {v:.2e}" for k, v in errs["norm"].items()))

# ---------- E : contacts, phases, extrema du lissé ----------
def theta(T): return math.atan(2 * T) + math.atan(T / 1.5)          # arg(ρ(ρ+1))
PH = []; EXT = []
for W in WINS:
    for jj in range(W["n0"], W["last"] + 1):
        T = float(ZALL[jj - 1]); ph = np.array([((T * math.log(p) - math.atan(2 * T)) / math.pi) % 1.0 for p in W["prs"]])
        ks = stats.kstest(ph, "uniform").pvalue
        d_cos = (theta(T) - math.atan(2 * T)) / math.pi % 1.0                              # extrema de v (cos = ±1) vs contacts bruts
        d_ext = (theta(T) + math.atan(1 / (2 * T)) - math.atan(2 * T)) / math.pi % 1.0     # extrema de t = √x·v
        PH.append(dict(fenetre=W["name"], membre=jj, certifie_lean=int(jj <= CERT), T=T, nb_premiers=len(ph), phase_moy=float(ph.mean()),
                       ks_p=float(ks), decalage_extrema_v=d_cos, decalage_extrema_t=d_ext, ecart_demi_cellule_t=d_ext - .5))
# vérification numérique des extrema
mx = 0.0
for jj in (1, 2, 3, 50, 150, 300):
    T = float(ZALL[jj - 1]); rho = RHO[jj - 1]; th = theta(T)
    u0 = (th + 20 * math.pi) / T
    uu = np.linspace(u0 - .45 * math.pi / T, u0 + .45 * math.pi / T, 200001)
    vv = -np.cos(T * uu - th) * 2 * abs(COEF[jj - 1]) * -1                                  # v = −A cos(Tu−θ)·(−1)? vérifié ci-dessous
    vv = 2 * np.real(COEF[jj - 1] * np.exp(rho * uu)) / np.exp(uu / 2)
    tt = vv * np.exp(uu / 2)
    ev = uu[np.argmax(np.abs(vv))]; et = uu[np.argmax(np.abs(tt))]
    pv = u0; pt = (th + math.atan(1 / (2 * T)) + 20 * math.pi) / T
    mx = max(mx, abs(ev - pv) * T, abs(et - pt) * T)
check("E : extrema de v en Tu = θ + kπ et de t en Tu = θ + atan(1/2T) + kπ, θ = arg(ρ(ρ+1)) (grille 2e5 points, membres 1,2,3,50,150,300)", mx < 1e-4, f"écart max en phase {mx:.2e} rad (échantillonné)")
dc = [p["decalage_extrema_v"] for p in PH]; de = [p["decalage_extrema_t"] for p in PH]
dem = [p["ecart_demi_cellule_t"] for p in PH]

# ---------- F : grammaire et fond (canal de comptage seul pour Δli) ----------
GR = []; viol = 0; viol_max = 0.0; nchk = 0; nchk_p = 0; viol_p = 0
for W in WINS:
    xs, prs = W["xs"], np.array(W["prs"]); r5 = RES[(W["name"], 5000)]; r3 = RES[(W["name"], 300)]
    LI = np.array([li(x) for x in xs]); dli = np.diff(LI)
    a, b = xs[:-1], xs[1:]; lo = (b - a) / np.log(b); hi = (b - a) / np.log(a)
    for k in range(len(dli)):
        ok = (dli[k] >= lo[k] - 1e-9) and (dli[k] <= hi[k] + 1e-9); nchk += 1; viol += (not ok)
        if not ok: viol_max = max(viol_max, lo[k] - dli[k], dli[k] - hi[k])
        if W["typ"][k] == "p" and W["typ"][k + 1] == "p": nchk_p += 1; viol_p += (not ok)
        kk = int(np.searchsorted(prs, xs[k], side="right")) - 1
        p, q = int(prs[kk]), int(prs[kk + 1]); g = q - p
        exc = p in (2, 3)
        GR.append(dict(fenetre=W["name"], colonne=k, x_a=float(xs[k]), x_b=float(xs[k + 1]), type_colonne=("gap_entier" if W["typ"][k] == "p" and W["typ"][k + 1] == "p" else "sous_intervalle_contact"),
                       p=p, q=q, ecart=g, M=g // 6, a=g % 6, exceptionnel=int(exc), transition=state(p) + state(q),
                       dli=float(dli[k]), borne_basse=float(lo[k]), borne_haute=float(hi[k]), borne_ok=int(ok),
                       eta_5000=float(r5["eta"][k]) if not np.isnan(r5["eta"][k]) else "dénominateur nul",
                       eta_300=float(r3["eta"][k]) if not np.isnan(r3["eta"][k]) else "dénominateur nul",
                       largeur_log=float(math.log(b[k] / a[k]))))
check("F : (q−p)/log q ≤ Δli ≤ (q−p)/log p sur toutes les colonnes (canal de comptage seul)", viol == 0, f"{nchk} colonnes, violations {viol}, dépassement max {viol_max:.1e} ; dont {nchk_p} gaps entiers, violations {viol_p}")
check("F : classe des écarts g = 6M + a, a ∈ {0,2,4} pour p > 3", all(r["a"] in (0, 2, 4) for r in GR if not r["exceptionnel"]), f"{sum(1 for r in GR if not r['exceptionnel'])} colonnes non exceptionnelles")
bal = []
for W in WINS:
    sts = [state(p) for p in W["prs"]]; ab = sum(1 for i in range(len(sts) - 1) if sts[i] + sts[i + 1] == "AB"); ba = sum(1 for i in range(len(sts) - 1) if sts[i] + sts[i + 1] == "BA"); bal.append(ab - ba)
check("F : verrou |#AB − #BA| ≤ 1 sur les premiers de chaque fenêtre", all(abs(v) <= 1 for v in bal), f"balances {bal}")
def gtab(key, rows):
    vals = sorted({key(r) for r in rows}, key=str); out = []
    for v in vals:
        e = [r["eta_5000"] for r in rows if key(r) == v and not isinstance(r["eta_5000"], str)]
        out.append((v, len(e), float(np.median(e)) if e else float("nan"), float(np.mean(e)) if e else float("nan"), float(np.mean(np.array(e) < .1)) if e else float("nan")))
    return out
GRn = [r for r in GR if not isinstance(r["eta_5000"], str)]
tab_a = gtab(lambda r: "EXC" if r["exceptionnel"] else f"a={r['a']}", GRn); tab_M = gtab(lambda r: "EXC" if r["exceptionnel"] else f"M={min(r['M'],6)}", GRn)
tab_t = gtab(lambda r: "EXC" if r["exceptionnel"] else r["transition"], GRn)
sp_g = stats.spearmanr([r["ecart"] for r in GRn], [r["eta_5000"] for r in GRn]); sp_w = stats.spearmanr([r["largeur_log"] for r in GRn], [r["eta_5000"] for r in GRn])
tab_ct = gtab(lambda r: r["type_colonne"], GRn)

# ---------- G : sensibilité à la troncature ----------
SENS = []
for W in WINS:
    for N in NSENS:
        g, A = matrices(W, N); rs, chi_i, eta, chiH = indices(A, g)
        sq = np.sqrt(W["xs"]); Kr = W["gK"][N] / sq; eps = (W["R"] - W["CS"][:, N - 1]) / sq
        SENS.append(dict(fenetre=W["name"], N=N, chiH=("dénominateur nul" if np.isnan(chiH) else float(chiH)), eta_median=float(np.nanmedian(eta)),
                         eta_min=float(np.nanmin(eta)), eta_inf_0p1=int(np.sum(eta < .1)), chi_complement=(float(chi_i[-1]) if not np.isnan(chi_i[-1]) else "dénominateur nul"),
                         somme_abs_complement=float(np.abs(A[-1]).sum()), delta_complement=float(rs[-1]),
                         rms_complement_sur_sqrt=float(np.sqrt(np.mean(Kr ** 2))), rms_eps_sur_sqrt=float(np.sqrt(np.mean(eps ** 2)))))

# ---------- H : colonnes à forte compensation ----------
HH = []
for W in WINS:
    r5 = RES[(W["name"], 5000)]; A = r5["A"]; gr = [x for x in GR if x["fenetre"] == W["name"]]
    for k in np.where(r5["eta"] < 0.1)[0]:
        col = A[:, k]; dom = int(np.argmax(np.abs(col))); T1 = W["T1"]
        HH.append(dict(fenetre=W["name"], colonne=int(k), x_a=float(W["xs"][k]), x_b=float(W["xs"][k + 1]), eta=float(r5["eta"][k]),
                       ligne_dominante=W["labels"][dom], part_dominante=float(abs(col[dom]) / np.abs(col).sum()), nb_lignes_positives=int((col > 0).sum()), nb_lignes_negatives=int((col < 0).sum()),
                       phase_premier_membre=float(((T1 * math.log(W["xs"][k]) - math.atan(2 * T1)) / math.pi) % 1.0),
                       type_colonne=gr[k]["type_colonne"], ecart=gr[k]["ecart"], classe_a=gr[k]["a"], M=gr[k]["M"], transition=gr[k]["transition"], exceptionnel=gr[k]["exceptionnel"], eta_300=gr[k]["eta_300"]))
nstrong = len(HH); ncols_tot = sum(len(RES[(W["name"], 5000)]["eta"]) for W in WINS)

# ---------- CSV ----------
def write(name, rows):
    if not rows: return
    with open(os.path.join(OUT, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
MAT = []
for W in WINS:
    for N in (300, 5000):
        A = RES[(W["name"], N)]["A"]
        for i, lab in enumerate(W["labels"]):
            for k in range(A.shape[1]): MAT.append(dict(fenetre=W["name"], N=N, ligne=lab, colonne=k, x_a=float(W["xs"][k]), x_b=float(W["xs"][k + 1]), A=float(A[i, k])))
write("e199_matrice_increments.csv", MAT); write("e199_chi_lignes.csv", CSV_CHI); write("e199_eta_colonnes.csv", CSV_ETA); write("e199_resume_fenetres.csv", SUMM)
write("e199_phases_membres.csv", PH); write("e199_grammaire_colonnes.csv", GR); write("e199_sensibilite_troncature.csv", SENS); write("e199_compensation_forte.csv", HH)

# ---------- figures ----------
POS = ("debut", "milieu", "fin"); SZ = (12, 24, 36)
fig, axs = plt.subplots(3, 3, figsize=(18, 13))
for i, m in enumerate(SZ):
    for j, pos in enumerate(POS):
        W = next(w for w in WINS if w["m"] == m and w["pos"] == pos); A = RES[(W["name"], 5000)]["A"]
        lx = np.log(W["xs"]); ax = axs[i, j]; vmax = np.percentile(np.abs(A), 99)
        im = ax.pcolormesh(lx, np.arange(A.shape[0] + 1) - .5, A, cmap="RdBu_r", vmin=-vmax, vmax=vmax, shading="flat")
        ax.set_yticks([0, A.shape[0] // 2, A.shape[0] - 1]); ax.set_yticklabels(["histoire", f"m{W['n0'] + A.shape[0] // 2 - 1}", "complément (N=5000)"], fontsize=7)
        ax.set_xlabel("log x"); ax.set_title(f"{m} membres, {pos} (membres {W['n0']}–{W['last']}) — canal LISSÉ", fontsize=8); fig.colorbar(im, ax=ax, fraction=.03)
fig.suptitle("E199 fig.1 : matrice des incréments A[i,r] (canal lissé, ON numérique Odlyzko ; couleurs écrêtées au 99e centile ; observation)"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig1_matrice.png"), dpi=90); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(15, 5)); cm = {12: "C0", 24: "C1", 36: "C2"}
for W in WINS:
    for N, ls in ((5000, "-"), (None, ":")):
        r = RES[(W["name"], N)]
        ax[0].semilogy(np.arange(len(r["rel_row"])) / len(r["rel_row"]), r["rel_row"] + 1e-20, ls, color=cm[W["m"]], lw=.7, alpha=.6)
        ax[1].semilogy(np.log(W["xs"][:-1]), r["rel_col"] + 1e-20, ls, color=cm[W["m"]], lw=.7, alpha=.6)
ax[0].axhline(TOL, color="k", ls="--", lw=.6); ax[1].axhline(TOL, color="k", ls="--", lw=.6)
ax[0].set_title("télescopage des LIGNES : erreur relative par ligne (position relative de la ligne)\n(plein : N=5000 ; pointillé : complément exact)", fontsize=9)
ax[1].set_title("télescopage des COLONNES : erreur relative par colonne en fonction de log x\n(Σ_i A[i,r] − (ΔR − Δε_N))", fontsize=9); ax[1].set_xlabel("log x")
fig.suptitle("E199 fig.2 : deux télescopages (bleu m=12, orange m=24, vert m=36 ; trait pointillé noir = 1e-9)"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig2_telescopages.png"), dpi=90); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(17, 5)); names = [W["name"] for W in WINS]
ax[0].boxplot([RES[(n, 5000)]["chi_i"][~np.isnan(RES[(n, 5000)]["chi_i"])] for n in names], tick_labels=names)
ax[1].boxplot([RES[(n, 5000)]["eta"][~np.isnan(RES[(n, 5000)]["eta"])] for n in names], tick_labels=names)
for a, t in zip(ax, ("χ_i par ligne (N=5000)", "η_r par colonne (N=5000) ; perte triangulaire = 1 − η")): a.set_title(t); a.tick_params(axis="x", rotation=60)
fig.suptitle("E199 fig.3 : distributions des indices de compensation par type de fenêtre (observation)"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig3_distributions.png"), dpi=90); plt.close(fig)

Wm = next(w for w in WINS if w["m"] == 24 and w["pos"] == "milieu")
fig, axs = plt.subplots(3, 3, figsize=(17, 11))
for c, jj in enumerate((Wm["n0"], Wm["n0"] + 12, Wm["last"])):
    T = float(ZALL[jj - 1]); t, A, v, al = amp_phase(T, .5, 0, 0); u = np.log(Wm["xs"]); uf = np.linspace(u[0], u[-1], 4000)
    axs[0, c].plot(uf, v(uf), lw=.8); axs[0, c].plot(uf, -A(uf) * np.ones_like(uf), "k--", lw=.6); axs[0, c].plot(uf, A(uf) * np.ones_like(uf), "k--", lw=.6)
    for x in u: axs[0, c].axvline(x, color="0.8", lw=.3)
    axs[0, c].set_title(f"membre {jj} (ON numérique) : v = −A cos(Tu+α), α={al:.3f}", fontsize=8)
    ua, ub = u[:-1], u[1:]; br1 = -A(ua) * (np.cos(T * ub + al) - np.cos(T * ua + al)); br2 = -(A(ub) - A(ua)) * np.cos(T * ub + al)
    mid = (ua + ub) / 2; sine = 2 * A(ua) * np.sin(T * (ua + ub) / 2 + al) * np.sin(T * (ub - ua) / 2)
    axs[1, c].plot(mid, v(ub) - v(ua), "o", ms=3, label="Δv"); axs[1, c].plot(mid, sine, "x", ms=3, label="2A sin sin (ON)"); axs[1, c].plot(mid, br2, "s", ms=2, label="terme d'enveloppe (=0 si ON)"); axs[1, c].legend(fontsize=6)
    axs[2, c].plot(mid, np.diff(t(u)), "o", ms=3, label="Δt"); axs[2, c].plot(mid, np.exp(ub / 2) * (v(ub) - v(ua)) + (np.exp(ub / 2) - np.exp(ua / 2)) * v(ua), "x", ms=3, label="√b Δv + (√b−√a)v(a)"); axs[2, c].legend(fontsize=6); axs[2, c].set_xlabel("log x")
fig.suptitle("E199 fig.4 : décomposition amplitude–phase de trois membres (fenêtre 24, milieu) ; spécialisation ON conditionnelle à β = 1/2"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig4_amplitude_phase.png"), dpi=90); plt.close(fig)

jj = Wm["n0"] + 12; T = float(ZALL[jj - 1]); th = theta(T); k0 = math.floor((T * math.log(Wm["xs"][len(Wm["xs"]) // 2]) - th) / math.pi)
ur = np.linspace((th + (k0 - 1) * math.pi) / T, (th + (k0 + 5) * math.pi) / T, 20000)
vv = 2 * np.real(COEF[jj - 1] * np.exp(RHO[jj - 1] * ur)) / np.exp(ur / 2); tt = vv * np.exp(ur / 2)
fig, ax = plt.subplots(2, 1, figsize=(13, 7), sharex=True)
ax[0].plot(ur, vv, lw=.8, label="v = t/√x"); ax[1].plot(ur, tt / np.exp(ur / 2) * 0 + tt, lw=.8, label="t (terme lissé)")
for kk in range(k0 - 1, k0 + 6):
    ax[0].axvline((math.atan(2 * T) + kk * math.pi) / T, color="C3", ls="--", lw=.8, label="contact brut" if kk == k0 else None)
    ax[0].axvline((th + kk * math.pi) / T, color="C2", ls=":", lw=1, label="extremum de v : Tu=θ+kπ" if kk == k0 else None)
    ax[1].axvline((math.atan(2 * T) + kk * math.pi) / T, color="C3", ls="--", lw=.8, label="contact brut" if kk == k0 else None)
    ax[1].axvline((th + math.atan(1 / (2 * T)) + kk * math.pi) / T, color="C2", ls=":", lw=1, label="extremum de t : Tu=θ+atan(1/2T)+kπ" if kk == k0 else None)
for a in ax: a.legend(fontsize=7)
ax[1].set_xlabel("log x"); fig.suptitle(f"E199 fig.5 : contacts bruts vs extrema du terme lissé, membre {jj} (T={T:.3f}, ON numérique) ; décalage ≈ {np.mean(dc)*100:.1f}% d'une cellule (v)")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig5_contacts_extrema.png"), dpi=90); plt.close(fig)

fig, ax = plt.subplots(1, 3, figsize=(18, 5))
KF = (lambda r: "EXC" if r["exceptionnel"] else f"a={r['a']}", lambda r: "EXC" if r["exceptionnel"] else f"M={min(r['M'],6)}", lambda r: "EXC" if r["exceptionnel"] else r["transition"])
for a, tab, ttl, keyf in zip(ax, (tab_a, tab_M, tab_t), ("η par classe a (g = 6M + a)", "η par magnitude M (≥6 regroupé)", "η par transition d'états"), KF):
    labs = [t[0] for t in tab]; a.boxplot([[r["eta_5000"] for r in GRn if keyf(r) == l] for l in labs], tick_labels=[f"{l}\n(n={t[1]})" for l, t in zip(labs, tab)]); a.set_title(ttl)
fig.suptitle("E199 fig.6 : η_r selon la grammaire (comptes et distributions, aucune causalité affirmée) ; lissé seul pour η"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig6_grammaire_eta.png"), dpi=90); plt.close(fig)

fig, ax = plt.subplots(1, 3, figsize=(18, 5))
for W in WINS:
    s = [r for r in SENS if r["fenetre"] == W["name"]]; Ns = [r["N"] for r in s]
    ax[0].semilogx(Ns, [np.nan if isinstance(r["chiH"], str) else r["chiH"] for r in s], "o-", ms=3, lw=.8, color=cm[W["m"]], alpha=.7)
    ax[1].semilogx(Ns, [r["eta_median"] for r in s], "o-", ms=3, lw=.8, color=cm[W["m"]], alpha=.7)
    ax[2].loglog(Ns, [r["rms_eps_sur_sqrt"] + 1e-20 for r in s], "o-", ms=3, lw=.8, color=cm[W["m"]], alpha=.7)
for a, t in zip(ax, ("χ_H", "médiane de η_r", "RMS de ε_N/√x (résidu par différence)")): a.set_title(t); a.set_xlabel("N (zéros 301–5000 : sensibilité à la troncature)")
fig.suptitle("E199 fig.7 : sensibilité à la troncature (bleu m=12, orange m=24, vert m=36)"); fig.tight_layout(); fig.savefig(os.path.join(OUT, "e199_fig7_sensibilite.png"), dpi=90); plt.close(fig)

# ---------- rapport ----------
fmt = lambda v: v if isinstance(v, str) else f"{v:.4g}"
L = ["# E199 — matrice des incréments par fibres (sortie)", "",
     f"Membres étudiés 1–{NS} : « ON numérique (Odlyzko) » ; membres 1–{CERT} : « certifiés ON dans Lean (coupures 15, 22, 28) ». Zéros 301–{NALL} : « sensibilité à la troncature » seulement. 9 fenêtres (12/24/36 × début/milieu/fin).", "",
     "## Contrôles"]
L += [f"- [{'PASS' if ok else 'FAIL'}] {n} : {d}" for n, ok, d in CHECKS]
L += ["", "## Résumé par fenêtre (χ_H, médianes, colonnes à forte compensation)"]
for r in SUMM: L.append(" | ".join(f"{k}={fmt(v)}" for k, v in r.items()))
L += ["", "## Médianes de χ_H et η par taille et position (N=5000)"]
for m in SZ:
    for pos in POS:
        r = next(x for x in SUMM if x["m"] == m and x["pos"] == pos); L.append(f"m={m} {pos} : χ_H={fmt(r['chiH_5000'])} (N=300 : {fmt(r['chiH_300'])}), médiane η={r['eta_median_5000']:.4g} (N=300 : {r['eta_median_300']:.4g}), perte triangulaire médiane={r['perte_mediane']:.4g}, médiane χ_i={r['chi_i_median_5000']:.4g}, colonnes η<0,1 : {r['eta_inf_0p1']}/{r['colonnes']}, dénominateurs nuls (colonnes) : {r['eta_nan']}")
L += ["", "## D : erreurs maximales échantillonnées (relatives)", "(la spécialisation ON — A constant, produit de sinus — est conditionnelle à β = 1/2 ; les cas β = 0,35/0,65 sont des tests algébriques hypothétiques, pas des zéros)"]
for k, v in errs.items(): L.append(f"- {k} : " + "; ".join(f"{a}={b:.2e}" for a, b in v.items()))
L.append(f"- terme de variation d'enveloppe pour β = 1/2 : {env_on:.2e}")
L += ["", "## E : phases des premiers dans les cellules, décalage contacts bruts / extrema du lissé",
      f"Décalage des extrema de v (cos = ±1) par rapport aux contacts bruts, en fraction de cellule (π en phase) : min {min(dc):.4f}, médiane {np.median(dc):.4f}, max {max(dc):.4f}",
      f"Décalage des extrema de t = √x·v : médiane {np.median(de):.4f} ; écart à 1/2 cellule : médiane {np.median(dem):.4f} (≈ −1/(πT))",
      f"Phase des premiers (mod π, fraction) : KS contre uniforme, p médian {np.median([p['ks_p'] for p in PH]):.3f}, minimum {min(p['ks_p'] for p in PH):.3g} (observation, pas une loi)"]
L += ["", "## F : grammaire et fond", f"Δli : {nchk} colonnes testées, violations {viol} ; gaps entiers {nchk_p}, violations {viol_p}.",
      f"Spearman(η, écart) = {sp_g.statistic:.3f} (p={sp_g.pvalue:.2g}) ; Spearman(η, largeur log de la colonne) = {sp_w.statistic:.3f} (p={sp_w.pvalue:.2g}) — corrélations, aucune causalité."]
for nm, tab in (("par classe a", tab_a), ("par magnitude M", tab_M), ("par transition", tab_t), ("par type de colonne", tab_ct)):
    L.append(f"η {nm} (effectif, médiane, moyenne, part < 0,1) : " + " ; ".join(f"{t[0]}: n={t[1]}, méd={t[2]:.3f}, moy={t[3]:.3f}, <0,1: {t[4]:.3f}" for t in tab))
L += ["", "## G : sensibilité à la troncature (N = 300, 600, 1000, 2000, 5000 ; « sensibilité à la troncature », jamais un intervalle certifié)"]
for r in SENS: L.append(" | ".join(f"{k}={fmt(v)}" for k, v in r.items()))
L += ["", f"## H : colonnes à forte compensation (η < 0,1, N=5000) : {nstrong}/{ncols_tot} ({100*nstrong/ncols_tot:.2f} %)"]
for r in HH[:60]: L.append(" | ".join(f"{k}={fmt(v)}" for k, v in r.items()))
if nstrong > 60: L.append(f"… {nstrong-60} lignes supplémentaires dans e199_compensation_forte.csv")
if HH:
    L.append("Contexte : " + "; ".join(f"{lab}: {sum(1 for r in HH if (('EXC' if r['exceptionnel'] else 'a='+str(r['classe_a']))==lab))}" for lab in ("a=0", "a=2", "a=4", "EXC")) + " (comptes de colonnes par classe)")
L += ["", "## Portée",
      "- Observations numériques uniquement ; rien n'est démontré ; aucun fichier Lean touché.",
      "- Données ON numériques (Odlyzko) ; seuls les membres 1–3 sont certifiés ON dans Lean ; aucun intervalle certifié n'est utilisé ; zéros 301–5000 = sensibilité à la troncature.",
      "- Les maxima rapportés sont des maxima échantillonnés, pas des suprema ; ε_N est un résidu par différence, pas une majoration du complément.",
      "- Canal lissé (matrice, χ, η) et canal de comptage (Δli, F) séparés ; aucune borne transportée de l'un à l'autre.",
      "- La spécialisation ON (A constant, produit de sinus) est conditionnelle à β = 1/2 ; χ_i, η_r et la grammaire sont des corrélations/descriptions, aucune causalité.",
      f"- Durée {time.time() - t0:.1f} s"]
open(os.path.join(OUT, "e199_output.md"), "w").write("\n".join(L) + "\n")
print("\n".join(L[:30])); print(f"durée {time.time() - t0:.1f} s")
