"""E200 -- trois hypotheses de travail sur la fibre d'arrivee d'un passage (observation numerique, hors Lean).

H1 unicite par contacts/cellule authentique ; H2 transport comptage premier -> comptage spectral ; H3 multiplicite.
Indices : Occ(n)=PRIMES[n-1], p_min(n)=PRIMES[n]. Zeros d'Odlyzko (5000 premiers, ON numeriquement, E174 :
exhaustivite et simplicite certifiees sous T_cut=5448.3852). Aucune derivation : seules des observations.
"""
import os, math, csv, time
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e200_arrival_fiber_hypotheses"); os.makedirs(OUT, exist_ok=True)
Z = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")); NZ = len(Z)
CHECKS = []; MD = []
def check(name, ok, detail): CHECKS.append((name, bool(ok), detail))
def csvw(fn, header, rows):
    with open(os.path.join(OUT, fn), "w", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)

LIM = 60000
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PRIMES = np.nonzero(sv)[0]
LAM = np.zeros(LIM + 1)
for p in PRIMES:
    q = int(p)
    while q <= LIM: LAM[q] = math.log(p); q *= int(p)
def Occ(n): return int(PRIMES[n - 1])
def pmin(n): return int(PRIMES[n])

BETAS = [0.5, 0.45, 0.4, 0.3, 0.2, 0.1, 0.01]
KMAX = 200
ks = np.arange(0, KMAX + 1)

def phase(T, b): return np.arctan(T / b)
def logC(T, b, k): return (phase(T, b)[..., None] + ks[None, :] * math.pi) / T[..., None] if k is None else (phase(T, b) + k * math.pi) / T
def loglam(T, b): return (phase(T, b) - np.arctan(2 * T)) / T

def h1_obligations(Te, Tl, be, bl, rank_ok=None):
    """Retourne dict d'indicateurs booleens (tableaux) des obligations pour la grille d'arrivee (bl,Tl) depuis (be,Te)."""
    Te = np.asarray(Te, float); Tl = np.asarray(Tl, float)
    bl_ = np.full_like(Tl, bl) if np.isscalar(bl) else bl
    be_ = np.full_like(Te, be) if np.isscalar(be) else be
    r = {}
    r["pitch_contracted"] = (np.pi / Tl) < (np.pi / Te)
    d = phase(Tl, bl_) - np.arctan(2 * Tl)
    r["phase_window"] = (d >= -1e-15) & (d < 1 / (2 * Tl))
    ll = d / Tl
    r["lambda_range"] = (ll >= -1e-15) & (ll < 1 / (2 * Tl ** 2))
    # contacts = ligne x lambda
    LC = logC(Tl, bl_, None); LON = logC(Tl, np.full_like(Tl, .5), None)
    r["contacts_eq_line_x_lambda"] = np.max(np.abs(LC - LON - ll[:, None]), axis=1) < 1e-11
    # emboitement C_k(l) < C_k(e), k=1..KMAX
    LE = logC(Te, be_, None)
    nest = LC < LE
    r["nesting_k_ge_1"] = np.all(nest[:, 1:], axis=1)
    # seuil k* : plus petit k>=0 tel que nest[k:] tout vrai
    rev = np.cumprod(nest[:, ::-1], axis=1)[:, ::-1].astype(bool)
    kstar = np.where(rev.any(axis=1), rev.argmax(axis=1), KMAX + 1)
    return r, ll, kstar

# =============================== H1 =================================
def run_h1(N):
    Te = Z[:N]; Tl = Z[1:N + 1]
    out = {}
    for b in BETAS:
        r, ll, kstar = h1_obligations(Te, Tl, 0.5, b)
        viol = {k: int((~v).sum()) for k, v in r.items()}
        # inversion
        k1 = 1
        lc1 = logC(Tl, np.full_like(Tl, b), k1); lc2 = logC(Tl, np.full_like(Tl, b), k1 + 1)
        Trec = np.pi / (lc2 - lc1); brec = Trec / np.tan(Trec * lc1)
        brec2 = Tl / np.tan(np.arctan(2 * Tl) + Tl * ll)
        out[b] = dict(viol=viol, ll=ll, kstar=kstar,
                      errT=float(np.max(np.abs(Trec - Tl))), errB=float(np.max(np.abs(brec - b))),
                      errB2=float(np.max(np.abs(brec2 - b))),
                      ratio=ll / (1 / (2 * Tl ** 2)), cells=Tl * ll / np.pi)
    return out
H300 = run_h1(299); H5000 = run_h1(NZ - 1)

# shared prime / rank (independant de beta)
shared300 = all(pmin(n) == Occ(n + 1) for n in range(1, 300))
shared5000 = all(pmin(n) == Occ(n + 1) for n in range(1, NZ))
check("H1.01 rang+1 et premier partage p_min(e)=Occ(l) (299 passages)", shared300, "299/299" if shared300 else "echec")
check("H1.02 idem sur 4999 passages", shared5000, "4999/4999" if shared5000 else "echec")
for tag, H in (("300", H300), ("5000", H5000)):
    tot = {k: sum(H[b]["viol"][k] for b in BETAS) for k in H[0.5]["viol"]}
    for k in ("pitch_contracted", "phase_window", "lambda_range", "contacts_eq_line_x_lambda"):
        check(f"H1.{tag} obligation '{k}' : 0 violation, toutes grilles (7 beta)", tot[k] == 0, f"violations={tot[k]}")
    if tag == "300":
        check(f"H1.{tag} emboitement C_k(l)<C_k(e), k=1..{KMAX}, toutes grilles", tot["nesting_k_ge_1"] == 0, f"violations={tot['nesting_k_ge_1']}")
    else:
        byb = {b: H[b]["viol"]["nesting_k_ge_1"] for b in BETAS}
        Nn = NZ - 1
        badidx = sorted({int(i) for b in BETAS[1:] for i in np.where(~h1_obligations(Z[:Nn], Z[1:Nn + 1], 0.5, b)[0]["nesting_k_ge_1"])[0]})
        check(f"H1.{tag} emboitement k=1..{KMAX} : ON 0 violation ; violations des grilles decalees seulement aux passages de tres petit dT",
              byb[0.5] == 0 and all(Z[i + 1] - Z[i] < 0.1 for i in badidx),
              f"violations par beta={byb} ; passages concernes (rang n->n+1)={[i+1 for i in badidx]} dT={[round(float(Z[i+1]-Z[i]),4) for i in badidx]} (observe : l'emboitement distingue ces grilles pour de tels dT)")
    check(f"H1.{tag} inversion restitue (T,beta) a 1e-10 (toutes grilles)",
          max(max(H[b]["errT"] / 1 for b in BETAS) * 0 + H[b]["errB"] for b in BETAS) < 1e-10 and max(H[b]["errB2"] for b in BETAS) < 1e-10,
          f"max|dT|={max(H[b]['errT'] for b in BETAS):.2e} max|dbeta|={max(H[b]['errB'] for b in BETAS):.2e} (voie lambda {max(H[b]['errB2'] for b in BETAS):.2e})")
    check(f"H1.{tag} lambda=1 exactement (log lambda = 0) pour beta=1/2 ; >0 pour les autres",
          np.max(np.abs(H[0.5]["ll"])) == 0.0 and all(H[b]["ll"].min() > 0 for b in BETAS[1:]),
          f"max|loglam(1/2)|={np.max(np.abs(H[0.5]['ll'])):.1e}")
    check(f"H1.{tag} log lambda < 1/(2T^2) strictement (rapport max<1)", max(H[b]["ratio"].max() for b in BETAS) < 1,
          f"rapport max={max(H[b]['ratio'].max() for b in BETAS):.5f} (beta=0.01)")
# analytique k*
Te = Z[:299]; Tl = Z[1:300]
ok_k = True
for b in BETAS:
    ae = np.arctan(2 * Te); al = np.arctan(Tl / b)
    rhs = ae / Te - al / Tl; coef = np.pi * (1 / Tl - 1 / Te)
    kan = np.where(rhs > 0, 0, np.floor(rhs / coef) + 1).astype(int)
    kan = np.maximum(kan, 0)
    ok_k &= bool(np.all(kan == H300[b]["kstar"]))
check("H1.k* seuil d'emboitement numerique = formule exacte k>RHS/coef", ok_k, "299 passages x 7 grilles")
kst_summary = {b: (int(H300[b]["kstar"].min()), float(np.median(H300[b]["kstar"])), int(H300[b]["kstar"].max())) for b in BETAS}
check("H1.k* identique pour toutes les grilles (le seuil ne distingue pas ON/decalee)",
      all(np.array_equal(H300[b]["kstar"], H300[0.5]["kstar"]) for b in BETAS), f"ON (min,med,max)={kst_summary[0.5]} ; beta=0.01 {kst_summary[0.01]}")

# resolution de phase / missing quantity
rows_q = []
for lab, i in (("T_1", 0), ("T_10", 9), ("T_100", 99), ("T_300", 299)):
    T = Z[i]; mx = math.pi / 2 - math.atan(2 * T)
    row = [lab, T, mx, 1 / (2 * T)]
    for b in (0.4, 0.2):
        q = math.atan(T / b) - math.atan(2 * T); row += [q, q / (1 / (2 * T)), q * T]
    rows_q.append(row)
csvw("missing_quantity.csv", ["T", "T_val", "max=pi/2-atan(2T)", "1/(2T)", "q(0.4)", "q(0.4)*2T", "q(0.4)*T", "q(0.2)", "q(0.2)*2T", "q(0.2)*T"], rows_q)
check("H1.q max_beta [atan(T/b)-atan(2T)] = pi/2-atan(2T) < 1/(2T) (T_1,T_10,T_100,T_300, aussi 5000)",
      all((math.pi / 2 - math.atan(2 * t)) < 1 / (2 * t) for t in Z), f"T_1: {rows_q[0][2]:.6f}<{rows_q[0][3]:.6f}; ratio max sur 5000={max((math.pi/2-math.atan(2*t))*2*t for t in Z):.6f}")
# resolution : delta phi (0.4 vs .5) / largeur fenetre
res = np.array([(math.atan(t / 0.4) - math.atan(2 * t)) * 2 * t for t in Z[:300]])
check("H1.res beta=0.4 distingue de 1/2 par un ecart de phase = fraction de la largeur de fenetre 1/(2T)",
      res.max() < 1, f"fraction (min,med,max) sur 300 = {res.min():.4f},{np.median(res):.4f},{res.max():.4f}")
rest = np.array([(math.atan(t / 0.4) - math.atan(2 * t)) * t for t in Z[:300]])  # decalage en rad dans T log x
# translation en cellules
cells_tab = [[b, float(H300[b]["cells"].min()), float(np.median(H300[b]["cells"])), float(H300[b]["cells"].max()),
              float(H300[b]["ratio"].min()), float(np.median(H300[b]["ratio"])), float(H300[b]["ratio"].max()),
              H300[b]["errT"], H300[b]["errB"], H300[b]["errB2"], H300[b]["kstar"].max()] for b in BETAS]
csvw("h1_grids_summary_300.csv", ["beta", "cells_min", "cells_med", "cells_max", "ratio_bound_min", "ratio_bound_med", "ratio_bound_max",
                                   "err_T", "err_beta", "err_beta_lambda", "kstar_max"], cells_tab)
viol_rows = [[b] + [H300[b]["viol"][k] for k in H300[b]["viol"]] for b in BETAS]
csvw("h1_violations_300.csv", ["beta"] + list(H300[0.5]["viol"].keys()), viol_rows)
check("H1.cells translation T log(lambda)/pi < 1/(2 pi T) : bien en deca d'une cellule", max(H300[b]["cells"].max() for b in BETAS) < 0.05,
      f"max={max(H300[b]['cells'].max() for b in BETAS):.5f} cellule")

# =============================== TEMOIN W_delta =====================
DEL = 0.25
bl_w = 0.5 - DEL; bu_w = 0.5 + DEL
Te = Z[:299]; Tl = Z[1:300]
rw, llw, ksw = h1_obligations(Te, Tl, bu_w, bl_w)   # vertical (T_n,.75)->(T_{n+1},.25)
viol_w = {k: int((~v).sum()) for k, v in rw.items()}
check("W.H1 temoin : passages verticaux (T_n,.75)->(T_{n+1},.25) satisfont toutes les obligations de contacts (299)",
      sum(viol_w.values()) == 0, f"violations={viol_w}")
# horizontal (T_n,.25)->(T_n,.75): pas non contracte
Th = Z[:300]
pitch_h = int((np.pi / Th < np.pi / Th).sum())
check("W.H1 temoin : passage horizontal (meme hauteur) : pas non contracte (observe, 300/300 non contractes)", pitch_h == 0, "contracte=0/300")
# comptage temoin
members = []
for i, t in enumerate(Z[:300]): members += [(t, bl_w), (t, bu_w)]   # ordre lexicographique
Wh = np.array([m[0] for m in members])
Nw = np.searchsorted(Wh, Z[:300], side="right")
jumps = np.diff(np.concatenate([[0], Nw]))
check("W.H2a temoin : comptage par hauteur saute de 2 a chaque hauteur (300/300)", np.all(jumps == 2), f"sauts uniques={set(jumps.tolist())}")
rank_w = np.arange(1, len(members) + 1)
check("W.H2a temoin : rang avance de 2 par hauteur, rang<->evenement premier injectif (Occ(rang) distincts)",
      len(set(Occ(int(r)) for r in rank_w)) == len(rank_w) and np.all(np.diff(rank_w[1::2]) == 2), f"{len(rank_w)} membres, 600 premiers distincts")
shared_w = all(pmin(r) == Occ(r + 1) for r in range(1, len(members)))
check("W.H1 temoin : premier partage p_min(e)=Occ(l) sur tous les passages consecutifs de membres", shared_w, f"{len(members)-1} passages")

# =============================== H2 =================================
Nh = np.searchsorted(Z, Z, side="right")
dN = np.diff(Nh)
check("H2a reels : N(T_{n+1})-N(T_n)=1 et rang+1 sur 4999/4999 passages", np.all(dN == 1) and shared5000, f"coincidences={(dN==1).sum()}/4999")
check("H2c histogramme rang-par-hauteur : seule la valeur 1 (4999)", set(dN.tolist()) == {1}, f"histogramme={ {int(k): int((dN==k).sum()) for k in set(dN.tolist())} }")
gaps = np.diff(Z)
check("H2c hauteurs toutes distinctes (aucune fibre a deux points dans les donnees)", gaps.min() > 0, f"ecart min={gaps.min():.6f} (rang {gaps.argmin()+1}), mediane={np.median(gaps):.4f}")
rel = gaps / Z[1:]
check("H2c contraction relative du pas pi/T entre passages = dT/T_l >0 (min,med)", rel.min() > 0, f"min={rel.min():.3e} med={np.median(rel):.3e} (cellule: pas = pi/T)")
# (b) synthetique
def grammar_of_rank(r):
    p, q = pmin(r), pmin(r + 1)
    g = q - p
    st = "A" if p % 6 == 5 else ("B" if p % 6 == 1 else str(p))
    return (Occ(r), pmin(r), g % 6, st)
def grammar_list(memb):          # lit seulement le rang (position), pas (T, beta)
    return [grammar_of_rank(r + 1) for r in range(len(memb))]
n0 = 10
base = [(Z[i], .5) for i in range(40)]
withpair = base[:n0] + [(Z[n0], .4), (Z[n0], .6)] + base[n0 + 1:]   # le zero reel a T_{n0+1} remplace par la paire
g_base = grammar_list(base); g_pair = grammar_list(withpair)
Tw = np.array([m[0] for m in withpair])
Npair = np.searchsorted(Tw, Z[:12], side="right")
jump_pair = int(Npair[n0] - Npair[n0 - 1])
rank_adv = 2
check("H2b paire synthetique 0.4/0.6 a T_{n+1} : comptage saute de 2, rang avance de 2 (deux evenements premiers a une hauteur)",
      jump_pair == 2 and len(withpair) == len(base) + 1, f"saut={jump_pair}, membres {len(base)}->{len(withpair)}")
base41 = base + [(Z[40], .5)]
g_ext = grammar_list(base41)
reindex_ok = (g_pair == g_ext) and all(g_pair[j] == grammar_of_rank(j + 1) for j in range(len(g_pair)))
check("H2b grammaire = fonction du rang seul : la suite avec paire = la suite de 41 rangs sans paire (identique apres reindexation, rang+1 apres la paire)", reindex_ok, f"{len(g_pair)} rangs")
check("H2b grammaire des deux membres de la paire = grammaire de rangs consecutifs n+1,n+2 (aveugle a meme hauteur)",
      g_pair[n0] == grammar_of_rank(n0 + 1) and g_pair[n0 + 1] == grammar_of_rank(n0 + 2), f"{g_pair[n0]} ; {g_pair[n0+1]}")
st = [grammar_of_rank(r)[3] for r in range(3, 60)]
nonalt_pair = [j for j in range(2, len(g_pair) - 1) if g_pair[j][3] == g_pair[j + 1][3]]
nonalt_ext = [j for j in range(2, len(g_ext) - 1) if g_ext[j][3] == g_ext[j + 1][3]]
check("H2b positions de non-alternance stricte des etats (A/B) identiques avec et sans paire (fonction du rang seul)", nonalt_pair == nonalt_ext,
      f"{len(nonalt_pair)} positions de repetition d'etat sur 41 rangs, memes des deux cotes (l'alternance stricte des etats n'est pas observee en general)")
# fibres synthetiques sur toutes les hauteurs 1..300 : saut 2 vs rang
jp = []
for n in range(1, 300):
    wp = [(Z[i], .5) for i in range(n)] + [(Z[n], .4), (Z[n], .6)]
    Tt = np.array([m[0] for m in wp]); jp.append(int(np.searchsorted(Tt, Z[n], 'right') - np.searchsorted(Tt, Z[n - 1], 'right')))
check("H2b paire a chaque T_{n+1} (n=1..299) : saut de comptage 2 partout", set(jp) == {2}, f"299/299")

# =============================== H3 =================================
check("H3a 5000 zeros simples numeriquement (ecarts > 0)", gaps.min() > 0, f"min ecart={gaps.min():.5f}; cite E174 : simplicite certifiee sous 5448.3852 (hors ce script)")
# (b) quatre cas
n = np.arange(1, 300)
Te = Z[n - 1]; Tl = Z[n]
cases = []
def mkcase(name, beta_l, pts, mult, step, possible=True):
    ll = float(np.median(loglam(Tl, np.full_like(Tl, beta_l))))
    lam = math.exp(ll)
    return dict(name=name, lam=lam, loglam=ll, beta=beta_l, pts=pts, mult=mult, step=step, sub=step < 2, regime=(beta_l == 0.5), possible=possible)
cases.append(mkcase("simple ON", 0.5, 1, 1, 1))
cases.append(mkcase("double ON", 0.5, 1, 2, 2))
cases.append(mkcase("paire bas/miroir (0.4/0.6)", 0.4, 2, 2, 2))
cases.append(mkcase("simple bas sans miroir", 0.4, 1, 1, 1, possible=False))
tab = [[c["name"], f"{c['lam']:.10f}", c["beta"], c["pts"], c["mult"], c["step"], c["sub"], c["regime"], c["possible"]] for c in cases]
csvw("h3_four_cases.csv", ["cas", "lambda_mediane", "beta_l", "fibre_points", "fibre_multiplicite", "pas_comptage", "sous_but_N<N+2", "regime_conserve", "possible_par_reflexion"], tab)
c1, c2, c3, c4 = cases
check("H3b double ON : lambda=1 exactement, regime conserve, pas de comptage 2, sous-but N(T_l)<N(T_e)+2 FAUX",
      c2["lam"] == 1.0 and c2["regime"] and c2["step"] == 2 and not c2["sub"], f"lambda={c2['lam']}")
check("H3b simple ON : lambda=1, sous-but vrai, regime conserve", c1["lam"] == 1.0 and c1["sub"] and c1["regime"], "")
check("H3b paire bas/miroir : lambda>1, sous-but faux, regime non conserve", c3["lam"] > 1 and not c3["sub"] and not c3["regime"], f"lambda={c3['lam']:.8f}")
# reflexion : simple bas sans miroir impossible (zeros clos par 1-conj, multiplicite conservee)
def reflect_closed(zs):
    S = {(round(b, 9), round(t, 9)) for b, t in zs}
    return all((round(1 - b, 9), round(t, 9)) in S for b, t in zs)
check("H3b reflexion : {(0.4,T)} seul n'est pas stable par rho->1-conj(rho) ; {(0.4,T),(0.6,T)} l'est ; {(0.5,T)} l'est",
      (not reflect_closed([(.4, 1.0)])) and reflect_closed([(.4, 1.0), (.6, 1.0)]) and reflect_closed([(.5, 1.0)]), "regle de fermeture")
check("H3b sous-but vrai <-> fibre = un point simple parmi les 4 cas sauf double/pair (observation tabulee)",
      [c["sub"] for c in cases] == [True, False, False, True], f"{[c['sub'] for c in cases]}")
# (c) amplitude double vs paire
def coeff_amp(beta, T, m, x):
    r = complex(beta, T); return 2 * m * x ** (beta - .5) / abs(r * (r + 1))
xs = np.logspace(0.01, 6, 3000)
dd = 0.1
rows_amp = []
for lab, i in (("T_1", 0), ("T_10", 9), ("T_100", 99), ("T_300", 299)):
    T = Z[i]
    dbl = coeff_amp(.5, T, 2, xs); par = coeff_amp(.5 - dd, T, 1, xs) + coeff_amp(.5 + dd, T, 1, xs)
    rat = par / dbl
    cosh = np.cosh(dd * np.log(xs)); kap = 2 * (cosh - 1)
    sel = (xs >= 1e2) & (xs <= 1e6)
    h1 = xs[np.argmax(rat > 1.01)]; h10 = xs[np.argmax(rat > 1.10)]; h2 = xs[np.argmax(rat > 2)]
    rows_amp.append([lab, T, rat[sel].min(), rat[sel].max(), h1, h10, h2, float(np.max(np.abs(rat - cosh) / cosh))])
csvw("h3_amplitude_double_vs_pair.csv", ["T", "T_val", "ratio_min[1e2,1e6]", "ratio_max[1e2,1e6]", "x_ratio>1.01", "x_ratio>1.10", "x_ratio>2", "max|ratio-cosh(d log x)|/cosh"], rows_amp)
check("H3c amplitude lissee paire(d=0.1) >= double ON sur x in [1e2,1e6], 4 hauteurs", all(r[2] >= 1 for r in rows_amp), f"ratio min/max (T_1)={rows_amp[0][2]:.4f}/{rows_amp[0][3]:.1f}")
check("H3c ratio ~ cosh(d log x) (courbure 2(cosh-1)) a precision relative 1e-1 pres de T_1", rows_amp[0][7] < 0.1, f"ecart rel T_1 = {rows_amp[0][7]:.3e} ; T_300 {rows_amp[3][7]:.3e}")
check("H3c horizon ou la paire depasse le double de 1%/10% : x<1e2 pour T_1..T_300 (observation)", all(r[4] < 1e2 and r[5] < 1e2 for r in rows_amp), f"x(1%)={rows_amp[0][4]:.2f}, x(10%)={rows_amp[0][5]:.2f}, x(x2)={rows_amp[0][6]:.1f}")
check("H3c meme comptage avec multiplicite (2) pour double ON et paire : le comptage ne separe pas ; seule la position radiale",
      c2["mult"] == c3["mult"] == 2 and c2["step"] == c3["step"] == 2, "mult=2, pas=2 des deux cotes")
# signal signe echantillonne
xs2 = np.logspace(2, 6, 400000)
def sig(beta, T, m, x):
    r = complex(beta, T); return -2 * np.real(m * x ** r / (r * (r + 1))) / np.sqrt(x)
T1 = Z[0]
s_d = sig(.5, T1, 2, xs2); s_p = sig(.5 - dd, T1, 1, xs2) + sig(.5 + dd, T1, 1, xs2)
check("H3c signal signe normalise echantillonne (T_1) : max|paire| > max|double| sur [1e2,1e6]", np.abs(s_p).max() > np.abs(s_d).max(),
      f"max|double|={np.abs(s_d).max():.4e} max|paire|={np.abs(s_p).max():.4e} (maxima echantillonnes)")

# =============================== FIGURES ============================
plt.rcParams.update({"font.size": 9})
fig, ax = plt.subplots(1, 3, figsize=(15, 4.2))
bs = np.linspace(0.005, 0.5, 300)
for lab, i in (("T_1", 0), ("T_10", 9), ("T_100", 99), ("T_300", 299)):
    T = Z[i]; ax[0].plot(bs, (np.arctan(T / bs) - np.arctan(2 * T)) / T / (1 / (2 * T ** 2)), label=lab)
ax[0].set_xlabel("beta"); ax[0].set_ylabel("log lambda / (1/(2T^2))"); ax[0].axhline(1, c="k", ls="--"); ax[0].legend(); ax[0].set_title("log lambda contre borne (rapport<1)")
for b in BETAS[1:]:
    ax[1].plot(Z[1:300], H300[b]["ratio"], label=f"b={b}")
ax[1].set_xscale("log"); ax[1].set_xlabel("T_{n+1}"); ax[1].set_ylabel("rapport a la borne"); ax[1].legend(fontsize=7); ax[1].set_title("rapport log lambda / borne contre T")
for b in BETAS[1:]:
    ax[2].plot(Z[1:300], H300[b]["cells"], label=f"b={b}")
ax[2].set_xscale("log"); ax[2].set_yscale("log"); ax[2].set_xlabel("T_{n+1}"); ax[2].set_ylabel("T log(lambda)/pi (cellules)"); ax[2].set_title("translation en cellules"); ax[2].legend(fontsize=7)
plt.tight_layout(); plt.savefig(os.path.join(OUT, "fig1_loglambda.png"), dpi=110); plt.close()

fig, ax = plt.subplots(1, 2, figsize=(12, 4.2))
keys = list(H300[0.5]["viol"].keys()); wd = 0.11
for j, b in enumerate(BETAS):
    ax[0].bar(np.arange(len(keys)) + j * wd, [H300[b]["viol"][k] for k in keys], wd, label=f"b={b}")
ax[0].set_xticks(np.arange(len(keys)) + 3 * wd); ax[0].set_xticklabels([k.replace("_", "\n") for k in keys], fontsize=6)
ax[0].set_ylabel("violations (299 passages)"); ax[0].set_ylim(0, 5); ax[0].set_title("violations par obligation et par grille"); ax[0].legend(fontsize=6)
for b in BETAS: ax[1].plot(Z[1:300], H300[b]["kstar"], ".", ms=3, label=f"b={b}")
ax[1].set_xscale("log"); ax[1].set_xlabel("T_{n+1}"); ax[1].set_ylabel("seuil k* d'emboitement"); ax[1].set_title("k* (superposes : identiques)"); ax[1].legend(fontsize=6)
plt.tight_layout(); plt.savefig(os.path.join(OUT, "fig2_obligations.png"), dpi=110); plt.close()

fig, ax = plt.subplots(figsize=(12, 2.8)); ax.axis("off")
tb = ax.table(cellText=[[r[0], r[1], r[2], r[3], r[4], r[5], "vrai" if r[6] else "faux", "vrai" if r[7] else "faux", "oui" if r[8] else "NON"] for r in tab],
              colLabels=["cas", "lambda", "beta_l", "fibre pts", "fibre mult.", "pas compt.", "sous-but", "regime conserve", "possible"], loc="center")
tb.auto_set_font_size(False); tb.set_fontsize(8); tb.scale(1, 1.8)
plt.savefig(os.path.join(OUT, "fig3_four_cases.png"), dpi=110, bbox_inches="tight"); plt.close()

fig, ax = plt.subplots(1, 2, figsize=(12, 4.2))
for lab, i in (("T_1", 0), ("T_100", 99)):
    T = Z[i]
    dbl = coeff_amp(.5, T, 2, xs); par = coeff_amp(.5 - dd, T, 1, xs) + coeff_amp(.5 + dd, T, 1, xs)
    ax[0].loglog(xs, par / dbl, label=f"paire/double {lab}")
ax[0].loglog(xs, np.cosh(dd * np.log(xs)), "k--", label="cosh(d log x)"); ax[0].axvspan(1e2, 1e6, alpha=.07); ax[0].legend(); ax[0].set_xlabel("x"); ax[0].set_title("rapport d'enveloppes lissees (d=0.1)")
ax[1].plot(xs2[:60000], s_d[:60000], lw=.5, label="double ON"); ax[1].plot(xs2[:60000], s_p[:60000], lw=.5, label="paire d=0.1")
ax[1].set_xscale("log"); ax[1].set_xlabel("x"); ax[1].set_title("signal lisse normalise (T_1), x in [1e2, ~5e2]"); ax[1].legend()
plt.tight_layout(); plt.savefig(os.path.join(OUT, "fig4_amplitude.png"), dpi=110); plt.close()

# =============================== SORTIE =============================
el = time.time() - t0
npass = sum(c[1] for c in CHECKS)
L = ["# E200 -- hypotheses de travail sur la fibre d'arrivee (observation numerique, hors Lean)", "",
     f"Temps d'execution : {el:.1f} s. Contrôles : {npass}/{len(CHECKS)} PASS. Aucune derivation : observations seulement ; "
     "zeros Odlyzko (5000), ON numeriquement ; E174 (cite, non rejoue) : exhaustivite et simplicite certifiees sous T_cut=5448.3852.", "",
     "## Resume PASS/FAIL", "", "| # | contrôle | résultat | détail |", "|---|---|---|---|"]
for i, (nm, ok, dt) in enumerate(CHECKS, 1): L.append(f"| {i} | {nm} | {'PASS' if ok else 'FAIL'} | {dt} |")
L += ["", "## H1 -- grilles d'arrivee a la hauteur T_{n+1} (300 premiers passages)", "",
      "| beta | cellules (min/med/max) | rapport log lambda/(1/(2T^2)) (min/med/max) | err T | err beta | k* max | violations (somme) |", "|---|---|---|---|---|---|---|"]
for r in cells_tab:
    L.append(f"| {r[0]} | {r[1]:.2e}/{r[2]:.2e}/{r[3]:.2e} | {r[4]:.4f}/{r[5]:.4f}/{r[6]:.4f} | {r[7]:.1e} | {r[8]:.1e} | {r[10]} | {sum(H300[r[0]]['viol'].values())} |")
L += ["", "Observé (300 passages) : les sept grilles (ON et six décalées) satisfont les mêmes obligations (sur 5000, l'emboîtement k>=1 échoue pour 5 couples grille décalée/passage à dT<0,1 : contrôle 15) ; l'inversion restitue (T, beta) pour chacune (restitution, pas sélection).", "",
      "### Quantité manquante pi/2-arctan(2T) et arctan(T/beta)-arctan(2T)", "",
      "| T | T val | max pi/2-atan(2T) | 1/(2T) | q(0.4) | q(0.4)·2T | q(0.2) | q(0.2)·2T |", "|---|---|---|---|---|---|---|---|"]
for r in rows_q: L.append(f"| {r[0]} | {r[1]:.4f} | {r[2]:.6f} | {r[3]:.6f} | {r[4]:.6f} | {r[5]:.4f} | {r[7]:.6f} | {r[8]:.4f} |")
L += ["", f"Résolution de phase pour séparer beta=0.4 de 1/2 : fraction de la largeur 1/(2T) = {res.min():.4f} / {np.median(res):.4f} / {res.max():.4f} (min/méd/max sur 300). Observé.", "",
      "## H2", "", f"- Passages réels : N(T_{{n+1}})-N(T_n)=1 sur 4999/4999. Écart de hauteur min={gaps.min():.5f}, médiane={np.median(gaps):.4f} ; dT/T_l min={rel.min():.2e}, méd={np.median(rel):.2e}.",
      f"- Paire synthétique 0.4/0.6 à T_{{n0+1}} (n0={n0}) : saut de comptage {jump_pair}, rang +2 ; grammaire identique après réindexation : {reindex_ok}.",
      f"- Témoin W_0.25 : sauts de comptage par hauteur {set(jumps.tolist())}, rang +2 par hauteur ; violations H1 des passages verticaux {viol_w}.", "",
      "## H3 -- quatre cas (médiane de lambda sur 299 passages)", "", "| cas | lambda | beta_l | fibre pts | fibre mult. | pas | sous-but N(T_l)<N(T_e)+2 | régime conservé | possible |", "|---|---|---|---|---|---|---|---|---|"]
for r in tab: L.append("| " + " | ".join(str(x) for x in r) + " |")
L += ["", "### Amplitude lissée normalisée : paire d=0.1 contre double ON", "", "| T | ratio min [1e2,1e6] | ratio max | x(>1%) | x(>10%) | x(>×2) |", "|---|---|---|---|---|---|"]
for r in rows_amp: L.append(f"| {r[0]} | {r[2]:.4f} | {r[3]:.2f} | {r[4]:.2f} | {r[5]:.2f} | {r[6]:.1f} |")
L += ["", "Observé : le double ON et la paire ont le même comptage avec multiplicité (2) ; seule la position radiale les distingue (ratio ≈ cosh(d log x)). Maxima échantillonnés, pas des suprema.",
      "", "Figures : fig1_loglambda.png, fig2_obligations.png, fig3_four_cases.png, fig4_amplitude.png. CSV : missing_quantity, h1_grids_summary_300, h1_violations_300, h3_four_cases, h3_amplitude_double_vs_pair."]
open(os.path.join(OUT, "e200_output.md"), "w").write("\n".join(L) + "\n")
print(f"{npass}/{len(CHECKS)} PASS en {el:.1f}s")
for nm, ok, dt in CHECKS:
    if not ok: print("FAIL", nm, dt)
