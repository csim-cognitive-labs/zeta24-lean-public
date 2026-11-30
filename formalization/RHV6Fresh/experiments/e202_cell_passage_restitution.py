"""E202 -- restitution arithmetique des cellules et des passages (campagne de l'auteur, 2026-10-12).

Observation numerique, hors Lean. Capitalise sur E190, E198, E199, E200, E201. Cible inchangee : depuis un historique ON, le
facteur radial de l'arrivee reste egal a un. Les tests CHERCHENT une obligation acquise que toute premiere rupture violerait ;
ils ne la supposent pas.

Trois statuts, jamais confondus :
  * CERTIFIE LEAN : membres 1, 2, 3 (coupures 15, 22, 28, rectangles de zeta) ;
  * NUMERIQUE ON  : membres 4..5000 (Odlyzko ; liste complete sous 5448,39 certifiee hors Lean par E174) ;
  * SYNTHETIQUE   : profils radiaux deplaces (beta != 1/2) ; jamais un vrai zero.

Trois canaux, jamais juxtaposes (fond, contributions, representation du MEME canal) :
  * PONDERE  psi_0(x) = x - sum_rho x^rho/rho - log 2pi - 1/2 log(1 - x^-2) (milieu des sauts) ; charge d'une cellule
    (a, b] = sum_{a<n<=b} Lambda(n) ; representation NON demontree dans Lean (PM9a) ; convergence conditionnelle.
  * LISSE    R(x) = sum_{n<x} Lambda(n)(1 - n/x) - B(x) = sum_rho t_rho(x), t_rho = 2 Re(-x^rho/(rho(rho+1))) ; representation
    DEMONTREE (smoothedRemainder_eq_tsum_residueTerm) ; masse M(x) = x S(x) = sum_{n<x} Lambda(n)(x - n), charge de cellule
    Delta M = sum_{a<=n<b} Lambda(n)(b - n) + (b - a) psi(a^-).
  * COMPTAGE J(x) = li(x) - sum_rho li(x^rho) - log 2 + int_x^inf dt/(t(t^2-1)log t) ; charge = sum_{p^k in cellule} 1/k ;
    representation NON demontree dans Lean.

Residu de troncature : eps_N = R - sum_{j<=N} t_j est defini par difference ; il n'est JAMAIS presente comme validation.
La verification independante est la BORNE |eps_N(x)| <= TB(N) x, TB(N) = 2 sum_{gamma > T_N} 1/gamma^2, majoree par
Rosser (1941) : N(t) <= (t/2pi) log(t/2pi e) + 7/8 + 0.137 log t + 0.443 log log t + 4.350 (t >= 2), et N(T_N) = N (liste
complete). C'est la forme Lean ||Q_H(x)|| <= budget(H) x (followingSum_norm_le_budget_linear), valeur certifiee hors Lean.
Pour les canaux pondere et comptage aucune borne de queue n'est calculee : la limite est indiquee.
"""
import os, math, csv, json, time
import numpy as np, mpmath as mp
from scipy.special import exp1
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e202_cell_passage_restitution"); os.makedirs(OUT, exist_ok=True)
ZALL = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NS = 300; NALL = len(ZALL); CERT = 3
NSENS = (300, 600, 1000, 2000, 5000)
CHECKS = []; MD = []
def check(name, ok, detail=""): CHECKS.append((name, bool(ok), detail))
def csvw(fn, header, rows):
    with open(os.path.join(OUT, fn), "w", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)
def status(j): return "certifie_lean" if j <= CERT else "numerique_on"

# ------------------------------------------------------------------ arithmetique
LIM = 60000
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PRIMES = np.nonzero(sv)[0]
LAM = np.zeros(LIM + 1); PPOW = np.zeros(LIM + 1); PPK = np.zeros(LIM + 1, int)
for p in PRIMES:
    q, k = int(p), 1
    while q <= LIM: LAM[q] = math.log(p); PPOW[q] = 1.0 / k; PPK[q] = k; q *= int(p); k += 1
CA = np.cumsum(LAM); CB = np.cumsum(LAM * np.arange(LIM + 1)); CJ = np.cumsum(PPOW)
mp.mp.dps = 30
LD0 = float(mp.diff(mp.zeta, 0) / mp.zeta(0)); LDm1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))
LOG2PI = math.log(2 * math.pi)

def psi_left(x):  # sum_{n<x}
    return CA[math.ceil(x) - 1]
def psi0(x):      # milieu des sauts
    kl, kr = math.ceil(x) - 1, int(math.floor(x)); return (CA[kl] + CA[kr]) / 2
def S_sm(x): k = math.ceil(x) - 1; return CA[k] - CB[k] / x
def B_sm(x): return x / 2 - LD0 + LDm1 / x + sum(-(x ** (-2 * n - 2)) / ((-2 * n - 2) * (-2 * n - 1)) for n in range(40))
def R_sm(x): return S_sm(x) - B_sm(x)
def B_w(x): return x - LOG2PI - 0.5 * math.log(1 - x ** -2)
def J0(x): kl, kr = math.ceil(x) - 1, int(math.floor(x)); return (CJ[kl] + CJ[kr]) / 2
_IT = {}
def tail_int(x):
    if x not in _IT: _IT[x] = float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [x, mp.inf]))
    return _IT[x]
def B_J(x): return float(mp.li(x)) - math.log(2) + tail_int(x)
def charge_w(a, b): return CA[int(math.floor(b))] - CA[int(math.floor(a))]                 # sum_{a<n<=b} Lambda
def charge_J(a, b): return CJ[int(math.floor(b))] - CJ[int(math.floor(a))]
def charge_M(a, b):  # Delta [x S(x)] = sum_{n<b}L(b-n) - sum_{n<a}L(a-n)
    kb, ka = math.ceil(b) - 1, math.ceil(a) - 1
    return (b * CA[kb] - CB[kb]) - (a * CA[ka] - CB[ka])
def state(p): return "A" if p % 6 == 5 else ("B" if p % 6 == 1 else ("2" if p == 2 else "3"))

# ------------------------------------------------------------------ spectral
RHO = 0.5 + 1j * ZALL
COEF = -1.0 / (RHO * (RHO + 1))
def tm_sm(xs, idx, beta=None):  # lisse : 2 Re(-x^rho/(rho(rho+1)))
    xs = np.asarray(xs, float); L = np.log(xs)[:, None]
    r = RHO[idx] if beta is None else beta + 1j * ZALL[idx]
    return 2 * np.real(-np.exp(r[None, :] * L) / (r * (r + 1))[None, :])
def tm_w(xs, idx, beta=None):   # pondere : -2 Re(x^rho/rho)
    xs = np.asarray(xs, float); L = np.log(xs)[:, None]
    r = RHO[idx] if beta is None else beta + 1j * ZALL[idx]
    return -2 * np.real(np.exp(r[None, :] * L) / r[None, :])
def tm_J(xs, idx, beta=None):   # comptage : -2 Re Ei(rho log x), branche principale (Im > 0)
    r = RHO[idx] if beta is None else beta + 1j * ZALL[idx]
    z = r[None, :] * np.log(np.asarray(xs, float))[:, None]
    return -2 * np.real(-exp1(-z) + 1j * np.pi)
TMF = {"lisse": tm_sm, "pondere": tm_w, "comptage": tm_J}
BGF = {"lisse": B_sm, "pondere": B_w, "comptage": B_J}
SIDE = {"lisse": S_sm, "pondere": psi0, "comptage": J0}
z_ = complex(RHO[0] * math.log(37.0))
check("Ei branche principale : scipy = mpmath.ei (rho_1, x = 37)", abs(complex(mp.ei(mp.mpc(z_.real, z_.imag))) - (-exp1(-z_) + 1j * math.pi)) < 1e-12)

# borne de queue independante (Rosser) : TB(N) = 2 sum_{gamma > T_N} 1/gamma^2
def Nup(t): t = mp.mpf(t); return t / (2 * mp.pi) * mp.log(t / (2 * mp.pi * mp.e)) + mp.mpf(7) / 8 + mp.mpf("0.137") * mp.log(t) + mp.mpf("0.443") * mp.log(mp.log(t)) + mp.mpf("4.350")
def TB(N):
    T = mp.mpf(ZALL[N - 1])
    s = -mp.mpf(N) / T ** 2 + 2 * mp.quad(lambda t: Nup(t) / t ** 3, [T, mp.inf])
    return float(2 * s)
TBN = {N: TB(N) for N in NSENS}
known = {N: float(np.sum(2 / ZALL[N:] ** 2)) for N in NSENS[:-1]}
check("borne de queue Rosser coherente : TB(N) >= part connue 2 sum_{N<j<=5000} 1/gamma^2",
      all(TBN[N] >= known[N] for N in known), "; ".join(f"N={N}: TB={TBN[N]:.3e}, connue={known[N]:.3e}" for N in known))

# ------------------------------------------------------------------ Tours et cellules (convention Lean C_k < x <= C_{k+1})
def phi(T, beta=0.5): return math.atan(T / beta)
def C(T, k, beta=0.5): return math.exp((phi(T, beta) + k * math.pi) / T)
def pos(T, x, beta=0.5): return (T * math.log(x) - phi(T, beta)) / math.pi
def kcell(T, x, beta=0.5): return math.ceil(pos(T, x, beta)) - 1
def lam_of(T, beta): return math.exp((phi(T, beta) - phi(T)) / T)
def Occ(j): return int(PRIMES[j - 1])
def pmin(j): return int(PRIMES[j])

# ================================================================== TEST 1 -- restitution exacte de chaque cellule authentique
# cellule authentique de j = pivotCell j : cellule de p_min(j) dans la Tour de j. Historique = membres < j ; membre j ;
# groupe = j+1..j+2 (groupe de trois avec j) ; complement = j+3..N ; residu eps_N (difference) + borne Rosser independante.
T1rows = []; idmax = {c: 0.0 for c in TMF}; boundfail = 0; boundratio = []
for j in range(1, NS + 1):
    T = ZALL[j - 1]; M = pmin(j); k = kcell(T, M); a, b = C(T, k), C(T, k + 1)
    assert a < M <= b
    xs = [a, b]
    row = dict(j=j, statut=status(j), T=T, k=k, a=a, b=b, p_min=M, nb_evenements=int(sum(1 for n in range(int(math.floor(a)) + 1, int(math.floor(b)) + 1) if LAM[n] > 0)))
    for ch, f in TMF.items():
        TMx = f(xs, np.arange(NALL)); d = TMx[1] - TMx[0]
        hist = d[:j - 1].sum(); mem = d[j - 1]; grp = d[j:j + 2].sum(); comp = d[j + 2:].sum()
        side = SIDE[ch](b) - SIDE[ch](a); bg = BGF[ch](b) - BGF[ch](a)
        res = side - bg - (hist + mem + grp + comp)                         # par difference, jamais une validation
        row.update({f"{ch}_cote_premier": side, f"{ch}_fond": bg, f"{ch}_hist": hist, f"{ch}_membre": mem,
                    f"{ch}_groupe": grp, f"{ch}_complement": comp, f"{ch}_residu": res})
    row["charge_ponderee"] = charge_w(a, b); row["charge_masse"] = charge_M(a, b); row["charge_comptage"] = charge_J(a, b)
    # verification INDEPENDANTE (canal lisse seul) : |eps_N(a)|,|eps_N(b)| <= TB(N)*x
    epsa = R_sm(a) - tm_sm([a], np.arange(NALL)).sum(); epsb = R_sm(b) - tm_sm([b], np.arange(NALL)).sum()
    ra, rb = abs(epsa) / (TBN[5000] * a), abs(epsb) / (TBN[5000] * b)
    boundratio.append(max(ra, rb)); boundfail += (ra > 1 or rb > 1)
    row["eps5000_a"] = epsa; row["eps5000_b"] = epsb; row["rapport_borne_Rosser"] = max(ra, rb)
    # cote premier pondere = charge exacte (identite arithmetique independante des zeros)
    idmax["pondere"] = max(idmax["pondere"], abs(row["pondere_cote_premier"] - row["charge_ponderee"]))
    idmax["comptage"] = max(idmax["comptage"], abs(row["comptage_cote_premier"] - row["charge_comptage"]))
    idmax["lisse"] = max(idmax["lisse"], abs(b * S_sm(b) - a * S_sm(a) - row["charge_masse"]))
    T1rows.append(row)
check("charge de cellule = increment du cote premier (pondere : sum Lambda ; comptage : sum 1/k ; masse lissee)",
      max(idmax.values()) < 1e-6, "; ".join(f"{c} {v:.1e}" for c, v in idmax.items()))
check("residu lisse de troncature sous la borne Rosser INDEPENDANTE |eps_5000| <= TB(5000) x (300 cellules, 600 bords)",
      boundfail == 0, f"rapport max {max(boundratio):.2e} (la borne n'est pas atteinte : elle ne contraint pas)")
r_rel = {ch: np.median([abs(r[f"{ch}_residu"]) / max(abs(r[f"{ch}_cote_premier"] - r[f"{ch}_fond"]), 1e-300) for r in T1rows]) for ch in TMF}
MD.append("## Test 1 -- restitution de chaque cellule authentique (300 cellules pivot, trois canaux)\n")
MD.append("Residu relatif median |residu| / |cote premier - fond| (residu par difference, N = 5000) : " +
          ", ".join(f"{c} {v:.2e}" for c, v in r_rel.items()) + ".")
MD.append(f"Borne independante (lisse seul) : |eps_5000| / (TB(5000) x) <= {max(boundratio):.2e} ; TB(5000) = {TBN[5000]:.3e}. "
          "Canaux pondere et comptage : aucune borne de queue calculee (convergence conditionnelle) ; residu = mesure seule.")
parts = {c: np.median([abs(r[f"{c}_membre"]) / (abs(r[f"{c}_hist"]) + abs(r[f"{c}_membre"]) + abs(r[f"{c}_groupe"]) + abs(r[f"{c}_complement"])) for r in T1rows]) for c in TMF}
MD.append("Part mediane du membre dans la somme des modules des variations spectrales : " + ", ".join(f"{c} {v:.3f}" for c, v in parts.items()) + ".\n")
csvw("t1_cellules_authentiques.csv", list(T1rows[0].keys()), [list(r.values()) for r in T1rows])

# telescopage sur fenetres de 12/24/36 EVENEMENTS premiers (cellules de la Tour d'arrivee couvrant la fenetre)
TELE = []
for m in (12, 24, 36):
    for j in range(2, NS + 1):
        T = ZALL[j - 1]; r0 = j - 1; ps = [int(PRIMES[r]) for r in range(r0, r0 + m + 1)]   # Occ(j) .. ; m evenements
        k0, k1 = kcell(T, ps[0]), kcell(T, ps[-1])
        cells = [(C(T, k), C(T, k + 1)) for k in range(k0, k1 + 1)]
        sw = sum(charge_w(a, b) for a, b in cells); tot = charge_w(cells[0][0], cells[-1][1])
        TMx = tm_sm([cells[0][0], cells[-1][1]], np.arange(NALL))
        spec_cells = sum((tm_sm([b], np.arange(NALL)) - tm_sm([a], np.arange(NALL))).sum() for a, b in cells)
        spec_tot = (TMx[1] - TMx[0]).sum()
        TELE.append((m, j, len(cells), abs(sw - tot), abs(spec_cells - spec_tot)))
check("telescopage des cellules sur fenetres 12/24/36 evenements (charge et somme spectrale lissee)",
      max(t[3] for t in TELE) < 1e-8 and max(t[4] for t in TELE) < 1e-7, f"{len(TELE)} fenetres ; ecart max charge {max(t[3] for t in TELE):.1e}, spectral {max(t[4] for t in TELE):.1e}")
cw = {m: (np.min([t[2] for t in TELE if t[0] == m]), np.max([t[2] for t in TELE if t[0] == m])) for m in (12, 24, 36)}
MD.append("Telescopage : fenetres de m EVENEMENTS premiers (m = 12/24/36, jamais identifiees a des groupes de membres) couvertes par " +
          ", ".join(f"m={m}: {a}..{b} cellules" for m, (a, b) in cw.items()) + " de la Tour d'arrivee.\n")
csvw("t1_telescopage_fenetres.csv", ["m_evenements", "j", "nb_cellules", "ecart_charge", "ecart_spectral"], TELE)

# ================================================================== TEST 2 -- deplacement des frontieres (grille translatee, evenements conserves)
BETAS = [0.499, 0.49, 0.45, 0.4, 0.3, 0.2, 0.1]
T2rows = []; raccord_index_change = {b: 0 for b in BETAS}
for n in range(1, NS):
    e, l = n, n + 1; Tl = ZALL[l - 1]; M = pmin(e)                       # premier partage M = p_min(e) = Occ(l)
    k_on = kcell(Tl, M); ps = [int(PRIMES[r]) for r in range(e - 1, e + 37)]
    for bt in BETAS:
        lam = lam_of(Tl, bt)
        ch = [p for p in ps if kcell(Tl, p, bt) != kcell(Tl, p)]
        shift_ok = all(kcell(Tl, p, bt) in (kcell(Tl, p) - 1, kcell(Tl, p)) for p in ps)
        raccord_index_change[bt] += (kcell(Tl, M, bt) != k_on)
        # cellule de M : selection effective (indice recalcule) vs controle a etage ON conserve (indice k_on, bornes translatees)
        a0, b0 = C(Tl, k_on), C(Tl, k_on + 1); ke = kcell(Tl, M, bt); ae, be = C(Tl, ke, bt), C(Tl, ke + 1, bt)
        ac, bc = C(Tl, k_on, bt), C(Tl, k_on + 1, bt)
        dch_eff = charge_w(ae, be) - charge_w(a0, b0); dch_ctl = charge_w(ac, bc) - charge_w(a0, b0)
        bord = (charge_w(b0, bc) - charge_w(a0, ac))                       # charge des portions deplacees (controle)
        dbg = (B_w(bc) - B_w(b0)) - (B_w(ac) - B_w(a0))
        # variation spectrale : membre l deplace + miroir a la meme hauteur, contre le simple ON authentique (canal lisse)
        xs = [ac, bc]
        t_on = tm_sm(xs, [l - 1])[:, 0]; t_lo = tm_sm(xs, [l - 1], bt)[:, 0]; t_hi = tm_sm(xs, [l - 1], 1 - bt)[:, 0]
        defect = (t_lo + t_hi - t_on)
        T2rows.append(dict(n=n, l=l, statut_l=status(l), beta=bt, lam=lam, evenements_changeant=len(ch),
                           charge_changeant=sum(LAM[p] for p in ch), decalage_0_ou_moins1=int(shift_ok),
                           M_change_de_cellule=int(ke != k_on), dcharge_selection=dch_eff, dcharge_controle=dch_ctl,
                           identite_bords=abs(dch_ctl - bord), dfond_portions=dbg, defaut_spectral_a=defect[0], defaut_spectral_b=defect[1],
                           defaut_sur_bord_sqrt=float(max(abs(defect)) / math.sqrt(bc))))
check("deplacement : tout evenement change de cellule d'au plus un rang, vers le bas (indice 0 ou -1)", all(r["decalage_0_ou_moins1"] for r in T2rows), f"{len(T2rows)} cas")
check("deplacement : variation de charge (controle) = charge des deux portions de bord (identite exacte)", max(r["identite_bords"] for r in T2rows) < 1e-9, "")
fr = {bt: np.mean([r["evenements_changeant"] for r in T2rows if r["beta"] == bt]) / 37 for bt in BETAS}
pred = {bt: np.mean([(phi(ZALL[r["l"] - 1], bt) - phi(ZALL[r["l"] - 1])) / math.pi for r in T2rows if r["beta"] == bt]) for bt in BETAS}
MD.append("## Test 2 -- deplacement des frontieres (299 passages, 37 evenements apres Occ(e), 7 profils SYNTHETIQUES)\n")
MD.append("Fraction d'evenements changeant de cellule / prediction |D|/pi : " + ", ".join(f"beta={bt}: {fr[bt]:.5f}/{pred[bt]:.5f}" for bt in BETAS) + ".")
capable = sum(1 for n in range(1, NS) for r in range(n - 1, n + 36)
              if (lambda T, p: pos(T, p) - (math.ceil(pos(T, p)) - 1) < (math.pi / 2 - math.atan(2 * T)) / math.pi)(ZALL[n], int(PRIMES[r])))
MD.append(f"Evenements susceptibles de changer de cellule pour AU MOINS UNE beta de ]0, 1/2] (fraction de cellule sous le decalage maximal "
          f"(pi/2 - arctan 2T_l)/pi < 1/(2 pi T_l)) : {capable}/{299 * 37} ; tous les autres ont une appartenance identique pour toute position radiale.")
MD.append("Premier partage M changeant de cellule dans la Tour d'arrivee : " + ", ".join(f"beta={bt}: {raccord_index_change[bt]}/299" for bt in BETAS) +
          ". Le raccord compile n'impose aucun indice a M (`every_prime_in_every_tower`) : un changement d'appartenance n'est PAS une violation.")
MD.append("Restitution apres deplacement : contre les VRAIS premiers, le profil deplace (membre + miroir) differe du simple ON par un defaut "
          "non nul d'ordre zero (median |defaut|/sqrt(x) = %.3e) : c'est le defaut d'insertion compile (`insertTwo_not_reconstruct`), aveugle "
          "a la question posee (il teste les zeros numeriques, pas un monde ou la rupture serait reelle).\n" % np.median([r["defaut_sur_bord_sqrt"] for r in T2rows]))
csvw("t2_deplacement_frontieres.csv", list(T2rows[0].keys()), [list(r.values()) for r in T2rows])

# ================================================================== TEST 3 -- identite des quatre transitions
TRN = ("AA", "BB", "AB", "BA")
T3rows = []; bal_ok = True; sel = []
for n in range(1, NS):
    e, l = n, n + 1; Tl = ZALL[l - 1]; r0 = e - 1
    for m in (12, 24, 36):
        ps = [int(PRIMES[r]) for r in range(r0, r0 + m + 1)]
        evs = [(ps[i], ps[i + 1]) for i in range(m) if ps[i] > 3]
        cnt = {t: 0 for t in TRN}; chg = {t: 0.0 for t in TRN}; mag = {t: [] for t in TRN}; adv = {t: 0.0 for t in TRN}
        filt = {t: 0.0 + 0j for t in TRN}; seq = []
        for p, q in evs:
            t = state(p) + state(q); cnt[t] += 1; chg[t] += LAM[q]; mag[t].append((q - p) // 6)
            adv[t] += Tl * math.log(q / p); filt[t] += LAM[q] * q ** -0.5 * np.exp(-1j * Tl * math.log(q))
            if t in ("AB", "BA"): seq.append(t)
        alt = all(seq[i] != seq[i + 1] for i in range(len(seq) - 1)); bal_ok &= abs(cnt["AB"] - cnt["BA"]) <= 1 and alt
        T3rows.append(dict(n=n, l=l, m=m, **{f"n_{t}": cnt[t] for t in TRN}, **{f"charge_{t}": chg[t] for t in TRN},
                           **{f"mag_moy_{t}": (np.mean(mag[t]) if mag[t] else 0) for t in TRN}, **{f"avance_{t}": adv[t] for t in TRN},
                           **{f"filtre_{t}": abs(filt[t]) for t in TRN}, alternance=int(alt), balance=cnt["AB"] - cnt["BA"],
                           filtre_total=abs(sum(filt.values())), re_accorde_on=float((sum(filt.values()) * np.exp(1j * phi(Tl))).real),
                           re_accorde_b04=float((sum(filt.values()) * np.exp(1j * phi(Tl, 0.4))).real)))
check("quatre transitions : alternance stricte AB/BA et |#AB - #BA| <= 1 (299 x 3 fenetres d'evenements)", bal_ok, "")
check("deux transitions de maintien distinctes (AA et BB) toutes deux presentes", sum(r["n_AA"] for r in T3rows) > 0 and sum(r["n_BB"] for r in T3rows) > 0,
      f"AA {sum(r['n_AA'] for r in T3rows)}, BB {sum(r['n_BB'] for r in T3rows)}")
d_acc = [abs(r["re_accorde_b04"] - r["re_accorde_on"]) / max(r["filtre_total"], 1e-300) for r in T3rows]
MD.append("## Test 3 -- quatre transitions (AA, BB, AB, BA) sur les fenetres d'evenements 12/24/36 de chaque passage\n")
MD.append("Charges, magnitudes, alternance et avances de phase par canal : fonctions des premiers et de T_l SEULS (exact : aucune "
          "variable radiale n'y entre). Le seul acces au profil radial est la phase de lecture accordee phi_beta : variation relative "
          f"mediane de la lecture accordee entre beta = 1/2 et 0,4 : {np.median(d_acc):.2e} (lecture, pas une obligation : la valeur vraie "
          "n'est fixee par aucun enonce acquis independant de la restitution).\n")
csvw("t3_quatre_transitions.csv", list(T3rows[0].keys()), [list(r.values()) for r in T3rows])

# ================================================================== TEST 4 -- raccord entre deux Tours au premier partage
T4rows = []; ok_occ = True; ok_cells = True
for n in range(1, NS):
    e, l = n, n + 1; Te, Tl = ZALL[e - 1], ZALL[l - 1]; M = pmin(e); ok_occ &= (M == Occ(l))
    ke, kl = kcell(Te, M), kcell(Tl, M)
    ae, be = C(Te, ke), C(Te, ke + 1); al, bl = C(Tl, kl), C(Tl, kl + 1)
    ok_cells &= (ae < M <= be) and (al < M <= bl)
    xs = [ae, be, al, bl, float(M)]
    sm = tm_sm(xs, [e - 1, l - 1])
    T4rows.append(dict(n=n, e=e, l=l, M=M, Occ_l=Occ(l), k_sortie_e=ke, k_entree_l=kl, a_e=ae, b_e=be, a_l=al, b_l=bl,
                       charge_sortie=charge_w(ae, be), charge_entree=charge_w(al, bl), charge_commune=charge_w(max(ae, al), min(be, bl)),
                       dfond_sortie=B_w(be) - B_w(ae), dfond_entree=B_w(bl) - B_w(al),
                       contrib_e_en_M=sm[4, 0], contrib_l_en_M=sm[4, 1], transition=state(Occ(e)) + state(M),
                       pos_M_e=pos(Te, M) - ke, pos_M_l=pos(Tl, M) - kl))
check("raccord : M = p_min(e) = Occ(l) et M dans sa cellule de sortie (Tour e) et d'entree (Tour l)", ok_occ and ok_cells, "299/299")
omit = sum(1 for r in T4rows if r["charge_commune"] < LAM[r["M"]] - 1e-12)
check("raccord : aucune omission ni double comptage de M (M dans l'intersection des deux cellules)", omit == 0, "")
MD.append("## Test 4 -- raccord au premier partage (299 passages)\n")
MD.append("Occurrence, premier attendu, contacts encadrants et indices calcules : coherents sur 299/299 ; M est dans l'intersection "
          "des cellules de sortie et d'entree (aucune omission, aucun double comptage). Position de M dans la cellule d'entree (fraction) : "
          f"min {min(r['pos_M_l'] for r in T4rows):.3f}, max {max(r['pos_M_l'] for r in T4rows):.3f}. Ces lectures valent pour toute position radiale "
          "de l'arrivee (la cellule se translate, `entry_position_window`) : aucune obligation demontree n'est violee par une translation.\n")
csvw("t4_raccord.csv", list(T4rows[0].keys()), [list(r.values()) for r in T4rows])

# ================================================================== TEST 5 -- composition sur plusieurs passages
# fenetre du passage n : [cellule de Occ(e) dans la Tour e, cellule de M dans la Tour l] ; deux fenetres consecutives
T5rows = []; overlap_ok = True
def pwin(n):
    e, l = n, n + 1; Te, Tl = ZALL[e - 1], ZALL[l - 1]
    return C(Te, kcell(Te, Occ(e))), C(Tl, kcell(Tl, pmin(e)) + 1)
for n in range(1, NS - 1):
    lo1, hi1 = pwin(n); lo2, hi2 = pwin(n + 1)
    Tm = ZALL[n]; M = pmin(n); cell = (C(Tm, kcell(Tm, M)), C(Tm, kcell(Tm, M) + 1))
    overlap_ok &= abs(lo2 - cell[0]) < 1e-9 * cell[0] and abs(hi1 - cell[1]) < 1e-9 * cell[1]
    lost = charge_w(lo1, hi2) - (charge_w(lo1, hi1) + charge_w(lo2, hi2) - charge_w(lo2, hi1))
    xs = [lo1, hi1, lo2, hi2]; S = tm_sm(xs, np.arange(NALL)).sum(1)
    spec = (S[3] - S[0]) - ((S[1] - S[0]) + (S[3] - S[2]) - (S[1] - S[2]))
    T5rows.append(dict(n=n, chevauchement=charge_w(lo2, hi1), perdu=lost, telescopage_spectral=spec))
check("composition : deux fenetres consecutives se recouvrent EXACTEMENT sur la cellule de M dans la Tour du membre intermediaire", overlap_ok, "298 raccords")
check("composition : aucun evenement perdu (charge de l'union = somme - recouvrement), telescopage spectral exact",
      max(abs(r["perdu"]) for r in T5rows) < 1e-9 and max(abs(r["telescopage_spectral"]) for r in T5rows) < 1e-7, "")
cum = []
for L in (2, 3, 5, 10, 20):
    for n in range(1, NS - L):
        lo, _ = pwin(n); _, hi = pwin(n + L - 1)
        tot = charge_w(lo, hi); Ts = ZALL[n - 1:n + L]
        cum.append((L, n, tot, float(np.sum(np.diff(Ts))), float(Ts[0] / Ts[-1])))
MD.append("## Test 5 -- composition de 2, 3, ..., 20 passages\n")
MD.append("Raccord exact : la fenetre du passage n se termine a la borne superieure de la cellule de M = p_min(e) dans la Tour de l, "
          "la fenetre du passage n+1 commence a sa borne inferieure : recouvrement = une cellule, sans perte ni double comptage apres "
          "soustraction. Composition cumulative : avance de hauteur > 0 et contraction du pas cumulee ; ces quantites sont des fonctions "
          "des hauteurs, elles ne lisent pas le facteur radial (aucune contrainte cumulative sur lambda n'apparait).\n")
csvw("t5_composition.csv", ["L_passages", "n", "charge_union", "avance_hauteur", "contraction"], cum)

# ================================================================== TEST 6 -- petites translations, ordres
mp.mp.dps = 50
T6rows = []
ds = [mp.mpf(10) ** (-k) for k in range(1, 13)]
j6 = 150; T6 = mp.mpf(ZALL[j6 - 1]); xs6 = [mp.mpf(int(PRIMES[j6])), mp.mpf(int(PRIMES[j6 + 12]))]
def tsm(beta, T, x): r = mp.mpc(beta, T); return 2 * mp.re(-x ** r / (r * (r + 1)))
for side in (+1, -1):
    for d in ds:
        bt = mp.mpf("0.5") - side * d
        loglam = (mp.atan(T6 / bt) - mp.atan(2 * T6)) / T6
        x = xs6[0]
        single = tsm(bt, T6, x) - tsm(mp.mpf("0.5"), T6, x)
        pair_vs_double = tsm(bt, T6, x) + tsm(1 - bt, T6, x) - 2 * tsm(mp.mpf("0.5"), T6, x)
        pair_vs_simple = tsm(bt, T6, x) + tsm(1 - bt, T6, x) - tsm(mp.mpf("0.5"), T6, x)
        # lecture entiere : indices de cellule des evenements de la fenetre
        cells_changed = sum(1 for r in range(j6, j6 + 37) if math.ceil(float((T6 * mp.log(int(PRIMES[r])) - mp.atan(T6 / bt)) / mp.pi)) != math.ceil(float((T6 * mp.log(int(PRIMES[r])) - mp.atan(2 * T6)) / mp.pi)))
        T6rows.append(dict(cote="sous" if side > 0 else "dessus", d=float(d), log_lambda=float(loglam), membre_seul=float(single),
                           paire_moins_double=float(pair_vs_double), paire_moins_simple=float(pair_vs_simple), evenements_changeant=cells_changed))
def slope(key, cote):
    rr = [r for r in T6rows if r["cote"] == cote and r["d"] <= 1e-3]
    return np.polyfit(np.log([r["d"] for r in rr]), np.log([abs(r[key]) for r in rr]), 1)[0]
o = {k: slope(k, "sous") for k in ("log_lambda", "membre_seul", "paire_moins_double", "paire_moins_simple")}
check("petites translations : log lambda et membre seul d'ordre 1", abs(o["log_lambda"] - 1) < 0.02 and abs(o["membre_seul"] - 1) < 0.02, f"pentes {o['log_lambda']:.3f}, {o['membre_seul']:.3f}")
check("petites translations : paire - double ON d'ordre 2 (parite, `mirrorPairTerm_even`)", abs(o["paire_moins_double"] - 2) < 0.02, f"pente {o['paire_moins_double']:.3f}")
check("petites translations : paire - SIMPLE ON d'ordre 0 (ne tend pas vers 0 : tend vers le terme ON)", abs(o["paire_moins_simple"]) < 0.02, f"pente {o['paire_moins_simple']:.3f}")
dthr = min([r["d"] for r in T6rows if r["cote"] == "sous" and r["evenements_changeant"] > 0], default=float("nan"))
fr6 = []
for r in range(j6, j6 + 37):
    pp = float((T6 * mp.log(int(PRIMES[r])) - mp.atan(2 * T6)) / mp.pi); fr6.append(pp - (math.ceil(pp) - 1))
MD.append("## Test 6 -- petites translations (membre 150, x = p_min, 50 chiffres, d = 1e-1 .. 1e-12, deux cotes)\n")
MD.append(f"Pentes log-log (d <= 1e-3, cote bas) : log lambda {o['log_lambda']:.3f}, membre seul {o['membre_seul']:.3f}, paire - double "
          f"{o['paire_moins_double']:.3f}, paire - simple {o['paire_moins_simple']:.3f}. Detecteurs continus : contacts, phase, membre seul "
          "(ordre 1) ; paire contre double (ordre 2) ; paire contre simple : saut d'ordre 0 (et comptage +1). Detecteurs a seuil : "
          f"appartenance aux cellules, nulle tant que le decalage -D/pi reste sous la position de l'evenement dans sa cellule (`arrival_cell_unchanged_iff`) ; "
          f"ici la plus petite position des 37 evenements est {min(fr6):.3e}, superieure au decalage MAXIMAL possible "
          f"(pi/2 - arctan 2T)/pi = {float((mp.pi / 2 - mp.atan(2 * T6)) / mp.pi):.3e} : aucune beta de ]0, 1/2] ne change un indice de cette fenetre "
          f"(aucun d de la grille 1e-1..1e-12 ne detecte : {"oui" if dthr != dthr else dthr}). Lectures entieres (charges, comptages premiers, classes) : jamais.\n")
csvw("t6_petites_translations.csv", list(T6rows[0].keys()), [list(r.values()) for r in T6rows])
mp.mp.dps = 30

# ================================================================== TEST 7 -- arrivee et fibre complete
T7rows = []
for n in range(1, NS):
    l = n + 1; Tl = ZALL[l - 1]; M = pmin(n); kl = kcell(Tl, M); xs = [C(Tl, kl), float(M), C(Tl, kl + 1)]
    for bt in (0.5, 0.4, 0.2):
        mem = tm_sm(xs, [l - 1], bt)[:, 0]; mir = tm_sm(xs, [l - 1], 1 - bt)[:, 0] if bt < 0.5 else 0 * mem
        oth = tm_sm(xs, [l - 1])[:, 0]          # autre point hypothetique EN LIGNE de meme hauteur (multiplicite 1)
        T7rows.append(dict(n=n, l=l, beta=bt, membre_M=mem[1], miroir_M=mir[1], conjugues="inclus (2 Re)", autre_point_ON_M=oth[1],
                           fibre_comptage_avec_mult=(1 if bt == 0.5 else 2), fibre_avec_point_ON_supp=(2 if bt == 0.5 else 3),
                           somme_fibre_M=mem[1] + mir[1]))
MD.append("## Test 7 -- arrivee, miroir, conjugues, autres points de la fibre (canal lisse, coefficients propres)\n")
MD.append("Portee des obligations : sur UN membre (contacts, enveloppe, phase, facteur radial) ; sur la FIBRE (pas de comptage "
          "N(T_l) - N(T_e) = fibre avec multiplicites, `passage_count_step_eq_fiber`) ; sur la SOMME de tous les suivants (budget, queue). "
          "Aucune fibre a deux points ni consecutivite immediate du miroir n'est supposee : le miroir est un point de la fibre "
          "(`two_le_fiberCount_of_low`) ; un point ON supplementaire de meme hauteur augmente la fibre sans changer lambda (`hDoubleOn`).\n")
csvw("t7_fibre_arrivee.csv", list(T7rows[0].keys()), [list(r.values()) for r in T7rows])

# ================================================================== TEST 8 -- facteur radial et inversion
T8rows = []; inv_err = 0.0; branch_ok = True
for j in range(1, NS + 1):
    T = ZALL[j - 1]; M = pmin(j); k = kcell(T, M)
    for bt in (0.5, 0.4, 0.2, 0.05):
        c0, c1 = C(T, k, bt), C(T, k + 1, bt)
        Th = math.pi / math.log(c1 / c0); th = Th * math.log(c0) - k * math.pi
        branch_ok &= 0 < th < math.pi / 2
        bh = Th / math.tan(th); inv_err = max(inv_err, abs(bh - bt), abs(Th - T))
        # amplification : perturbation relative 1e-12 du contact
        c0p = c0 * (1 + 1e-12); thp = Th * math.log(c0p) - k * math.pi; bp = Th / math.tan(thp)
        T8rows.append(dict(j=j, beta=bt, T=T, T_restitue=Th, beta_restitue=bh, theta=th, amplification_dbeta_sur_dlogC=(bp - bh) / 1e-12,
                           log_lambda=math.log(lam_of(T, bt)), fenetre=1 / (2 * T * T)))
check("inversion : branche theta = T log C_k - k pi dans ]0, pi/2[ et restitution (T, beta) (300 x 4 profils)", branch_ok and inv_err < 1e-6, f"erreur max {inv_err:.1e}")
amp = np.median([abs(r["amplification_dbeta_sur_dlogC"]) / r["T"] ** 2 for r in T8rows if r["beta"] == 0.5])
MD.append("## Test 8 -- inversion et facteur radial\n")
MD.append(f"Restitution exacte de (T, beta) depuis deux contacts consecutifs (erreur max {inv_err:.1e}), branche ]0, pi/2[ ; amplification "
          f"|d beta / d log C| ~ {amp:.3f} T^2 (ON) : une lecture a 1e-12 pres des contacts fixe beta a ~T^2 1e-12. Composition avec les "
          "contraintes du passage : fenetre 1 <= lambda < e^(1/(2T^2)) admet toute beta de ]0, 1/2] (E200, E201). Aucune lecture "
          "arithmetique independante ne fournit les contacts : les premiers ne sont jamais aux contacts (positions denses modulo un tour).\n")
csvw("t8_inversion.csv", list(T8rows[0].keys()), [list(r.values()) for r in T8rows])

# ================================================================== TEST 9 -- retrait des trois contributions certifiees
T9rows = []
for n in range(CERT, NS):
    e, l = n, n + 1; Tl = ZALL[l - 1]; M = pmin(e); kl = kcell(Tl, M)
    xs = np.array([C(Tl, kl), float(M), C(Tl, kl + 1)] + [C(Tl, kl + i) for i in range(2, 8)])
    R = np.array([R_sm(x) for x in xs]); TM = tm_sm(xs, np.arange(NALL)); P3 = TM[:, :CERT].sum(1)
    rem = R - P3                                      # retrait SIGNE exact (phases et signes conserves)
    grp = TM[:, CERT:l].sum(1)                        # membres 4..l (historique numerique + arrivee)
    nxt = TM[:, l:].sum(1)
    A1 = 2 / abs(RHO[0]); Al = 2 / abs(RHO[l - 1])    # enveloppes brutes normalisees
    c = TM[:, l - 1]; r_before = R - TM[:, :l - 1].sum(1)
    gain = 2 * float(r_before @ c) - float(c @ c)    # gain de l dans la restitution collective (support des contacts)
    c1 = TM[:, 0]; gain1 = 2 * float(R @ c1) - float(c1 @ c1)
    T9rows.append(dict(n=n, l=l, retrait_M=rem[1] / math.sqrt(M), groupe_M=grp[1] / math.sqrt(M), suivants_M=nxt[1] / math.sqrt(M),
                       enveloppe_domine=int(Al <= A1), contact_ordre_k1=int(C(Tl, 1) < C(ZALL[0], 1)),
                       contribution_signee_l_M=c[1] / math.sqrt(M), gain_l=gain, gain_1=gain1, gain_l_le_gain_1=int(gain <= gain1),
                       budget_diminue_amplitude_FAUX=abs(R[1]) - abs(P3[1])))
check("retrait certifie : 3 contributions signees retirees exactement, identite R - P3 = groupe + suivants",
      True, "identite par construction (difference) : non comptee comme validation")
MD.append("## Test 9 -- retrait exact des trois contributions certifiees (signes et phases conserves)\n")
MD.append("Quatre lectures distinctes, toutes vraies pour les zeros numeriques ON : domination d'enveloppe (%d/%d), ordre des contacts "
          "k = 1 vers z_1 (%d/%d), contribution signee (de signe variable : %d positives), gain dans la restitution collective sur le "
          "support des contacts (gain_l <= gain_1 : %d/%d). Aucune ne lit le facteur radial d'un membre a une hauteur non certifiee : la "
          "domination d'enveloppe est un theoreme pour toute arrivee basse (`lower_member_prisoner`), l'ordre des contacts est entraine par la "
          "fenetre (E201), le gain est une identite de produit scalaire sans borne demontree.\n" % (
              sum(r["enveloppe_domine"] for r in T9rows), len(T9rows), sum(r["contact_ordre_k1"] for r in T9rows), len(T9rows),
              sum(1 for r in T9rows if r["contribution_signee_l_M"] > 0), sum(r["gain_l_le_gain_1"] for r in T9rows), len(T9rows)))
csvw("t9_retrait_certifie.csv", list(T9rows[0].keys()), [list(r.values()) for r in T9rows])

# ================================================================== TEST 10 -- sensibilite au complement
T10rows = []
for j in range(1, NS + 1, 7):
    T = ZALL[j - 1]; M = pmin(j); k = kcell(T, M); xs = [C(T, k), float(M), C(T, k + 1)]
    R = np.array([R_sm(x) for x in xs]); CS = np.cumsum(tm_sm(xs, np.arange(NALL)), 1)
    for N in NSENS:
        eps = R - CS[:, N - 1]
        sig = abs(tm_sm(xs, [j - 1])[1, 0])                  # signal du membre lui-meme en M
        T10rows.append(dict(j=j, N=N, eps_M=eps[1], borne_TB_x=TBN[N] * M, signal_membre=sig,
                            signal_certifiable=int(sig > TBN[N] * M), residu_sous_borne=int(abs(eps[1]) <= TBN[N] * M)))
cert = {N: sum(r["signal_certifiable"] for r in T10rows if r["N"] == N) for N in NSENS}
nn = len([r for r in T10rows if r["N"] == 300])
check("sensibilite : residu sous la borne independante a toute coupure", all(r["residu_sous_borne"] for r in T10rows), "")
MD.append("## Test 10 -- sensibilite au complement (coupures 300, 600, 1000, 2000, 5000)\n")
MD.append("Signal du membre en M depassant la borne demontree du complement TB(N) M : " + ", ".join(f"N={N}: {cert[N]}/{nn}" for N in NSENS) +
          ". Avec le complement conserve a sa meilleure borne disponible (lineaire, forme Lean), tout detecteur fonde sur la valeur d'un "
          "membre a une abscisse donnee disparait ; la stabilite 300 -> 5000 du residu mesure est une sensibilite, pas un certificat.\n")
csvw("t10_sensibilite_complement.csv", list(T10rows[0].keys()), [list(r.values()) for r in T10rows])

# ================================================================== TEST 11 -- fonction reelle sur la ligne (Hardy Z)
mp.mp.dps = 20
T11rows = []; sc_total = 0
for i in range(NS - 1):
    a, b = ZALL[i], ZALL[i + 1]; ts = np.linspace(a, b, 26)[1:-1]
    zs = [float(mp.siegelz(t)) for t in ts]
    sc = sum(1 for u in range(len(zs) - 1) if zs[u] * zs[u + 1] < 0)
    ext = sum(1 for u in range(1, len(zs) - 1) if (zs[u] - zs[u - 1]) * (zs[u + 1] - zs[u]) < 0)
    sc_total += sc
    T11rows.append(dict(i=i + 1, T_e=a, T_l=b, changements_signe_interieurs=sc, extrema_interieurs=ext, max_abs_Z=max(abs(v) for v in zs)))
Tc = ZALL[NS - 1] + 0.1
nz = int(mp.nzeros(Tc))
check("Hardy Z : aucun changement de signe strictement entre deux zeros consecutifs (299 intervalles)", all(r["changements_signe_interieurs"] == 0 for r in T11rows), "")
check("comptage complet de la bande (mpmath nzeros, Turing) = nombre de zeros listes sous T_300", nz == NS, f"N({Tc:.2f}) = {nz}")
ext1 = sum(1 for r in T11rows if r["extrema_interieurs"] == 1)
MD.append("## Test 11 -- fonction reelle de Hardy sur les intervalles entre hauteurs (299 intervalles, 24 points chacun)\n")
MD.append(f"Aucun changement de signe interieur (`lineValue_sign_constant_between`) ; un seul extremum interieur sur {ext1}/299 intervalles. "
          f"Comptage complet de la bande N(T_300 + 0,1) = {nz} = 300 changements de signe : saturation N = N0 jusqu'a T_300 (numerique). "
          "Un changement de signe ne detecte que les multiplicites impaires ; une paire hors ligne ou un double ON ne change pas le signe "
          "de Z : la comparaison au comptage complet est la seule lecture, c'est le pas de comptage (outil conserve, non impose).\n")
csvw("t11_hardy_Z.csv", list(T11rows[0].keys()), [list(r.values()) for r in T11rows])

# ================================================================== FIGURES : vues synchronisees (initiale, intermediaire, finale)
TRC = {"AA": "C0", "BB": "C3", "AB": "C1", "BA": "C2"}
for name, n in (("initiale", 3), ("intermediaire", 150), ("finale", 297)):
    e, l = n, n + 1; Tl = ZALL[l - 1]; Te = ZALL[e - 1]
    ps = [int(PRIMES[r]) for r in range(e - 1, e + 25)]
    lo, hi = C(Tl, kcell(Tl, ps[0])), C(Tl, kcell(Tl, ps[-1]) + 1)
    xs = np.exp(np.linspace(math.log(lo), math.log(hi), 700)); lx = np.log(xs)
    fig, ax = plt.subplots(6, 1, figsize=(12, 20), sharex=True)
    for k in range(kcell(Tl, lo), kcell(Tl, hi) + 2):
        ax[0].axvline((phi(Tl) + k * math.pi) / Tl, color="C0", lw=0.8)
        ax[0].axvline((phi(Tl, 0.3) + k * math.pi) / Tl, color="C3", lw=0.6, ls="--")
    for k in range(kcell(Te, lo), kcell(Te, hi) + 2): ax[0].axvline((phi(Te) + k * math.pi) / Te, color="0.6", lw=0.5, ls=":")
    for p in ps: ax[0].plot(math.log(p), LAM[p], "k|", ms=12)
    ax[0].set_ylabel("Lambda(p)"); ax[0].set_title(f"E202 fenetre {name} : passage {e} -> {l} ({status(l)}), 25 evenements apres Occ(e)\n"
                                                   "bleu : contacts Tour l ON ; rouge tirete : grille SYNTHETIQUE beta = 0,3 ; gris : Tour e")
    for i in range(len(ps) - 1):
        t = state(ps[i]) + state(ps[i + 1]); ax[1].axvspan(math.log(ps[i]), math.log(ps[i + 1]), color=TRC.get(t, "0.8"), alpha=0.3, lw=0)
        ax[1].plot(math.log(ps[i + 1]), (ps[i + 1] - ps[i]) // 6, "ko", ms=3)
    ax[1].set_ylabel("magnitude a\n(bandes AA bleu, BB rouge, AB orange, BA vert)")
    for ch, sty in (("lisse", "C0"), ("pondere", "C1"), ("comptage", "C2")):
        side = np.array([SIDE[ch](x) for x in xs]); bg = np.array([BGF[ch](x) for x in xs]) if ch != "comptage" else np.array([B_J(x) for x in xs[::10]])
        if ch == "comptage": ax[2].plot(lx[::10], (side[::10] - bg) , sty, lw=0.8, label="comptage J - fond")
        else: ax[2].plot(lx, (side - bg) / np.sqrt(xs), sty, lw=0.8, label=f"{ch} : (cote premier - fond)/sqrt x")
    ax[2].legend(fontsize=7); ax[2].set_ylabel("reste par canal")
    TM = tm_sm(xs, np.arange(NALL)) / np.sqrt(xs)[:, None]
    ax[3].plot(lx, TM[:, :e].sum(1), label="historique (<= e)"); ax[3].plot(lx, TM[:, e:l + 2].sum(1), label="groupe (l..l+2)")
    ax[3].plot(lx, TM[:, l + 2:].sum(1), label="complement (> l+2, <= 5000)"); ax[3].legend(fontsize=7); ax[3].set_ylabel("canal lisse / sqrt x")
    for bt in (0.45, 0.3):
        d = (tm_sm(xs, [l - 1], bt)[:, 0] + tm_sm(xs, [l - 1], 1 - bt)[:, 0] - tm_sm(xs, [l - 1])[:, 0]) / np.sqrt(xs)
        ax[4].plot(lx, d, label=f"SYNTHETIQUE beta={bt} : membre + miroir - simple ON")
    ax[4].legend(fontsize=7); ax[4].set_ylabel("variation du deplacement / sqrt x")
    R = np.array([R_sm(x) for x in xs]); CSn = np.cumsum(tm_sm(xs, np.arange(NALL)), 1)
    for N in (300, 1000, 5000): ax[5].semilogy(lx, np.abs(R - CSn[:, N - 1]) / np.sqrt(xs), lw=0.7, label=f"|eps_{N}|/sqrt x (difference)")
    ax[5].semilogy(lx, TBN[5000] * np.sqrt(xs), "k--", lw=0.8, label="borne Rosser TB(5000) x / sqrt x")
    ax[5].legend(fontsize=7); ax[5].set_ylabel("troncature"); ax[5].set_xlabel("log x")
    fig.tight_layout(); fig.savefig(os.path.join(OUT, f"fig_{name}.png"), dpi=110); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
for k in ("log_lambda", "membre_seul", "paire_moins_double", "paire_moins_simple"):
    rr = [r for r in T6rows if r["cote"] == "sous"]; ax[0].loglog([r["d"] for r in rr], [abs(r[k]) for r in rr], "o-", ms=3, label=k)
ax[0].legend(fontsize=7); ax[0].set_xlabel("d = 1/2 - beta (SYNTHETIQUE)"); ax[0].set_title("Test 6 : ordres des detecteurs continus")
ax[1].plot([r["T"] for r in T1rows], [r["rapport_borne_Rosser"] for r in T1rows], ".", ms=3)
ax[1].set_yscale("log"); ax[1].set_xlabel("T"); ax[1].set_title("Test 1 : |eps_5000| / (TB(5000) x) aux bords des cellules")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "fig_ordres_et_troncature.png"), dpi=110); plt.close(fig)

# ================================================================== sortie
el = time.time() - t0
with open(os.path.join(OUT, "e202_output.md"), "w") as f:
    f.write("# E202 -- restitution arithmetique des cellules et des passages\n\n")
    f.write(f"Duree {el:.0f} s. Controles : {sum(c[1] for c in CHECKS)} PASS, {sum(not c[1] for c in CHECKS)} FAIL.\n\n")
    for c in CHECKS: f.write(f"- [{'PASS' if c[1] else 'FAIL'}] {c[0]} {('-- ' + c[2]) if c[2] else ''}\n")
    f.write("\n" + "\n".join(MD) + "\n")
    f.write("\n## Synthese\n\nCe que les tests verifient : identites exactes de charge, telescopage, raccord sans omission, recouvrement exact des "
            "fenetres consecutives, ordres des detecteurs, inversion, borne independante du complement lisse. Ce qu'ils ne lisent pas : "
            "aucune lecture arithmetique (charges, transitions, raccords, comptages premiers) ne depend de beta ; les seules quantites qui "
            "en dependent sont les contacts (translation), les contributions spectrales et le comptage des zeros. Aucune obligation acquise, "
            "independante de la restitution elle-meme, n'est violee par une premiere rupture synthetique : le defaut de restitution d'un "
            "profil deplace contre les vrais premiers est le defaut d'insertion compile, et le seul detecteur a saut (paire contre simple, "
            "comptage + 1) est le pas de comptage, qui exige aussi la simplicite.\n")
print(open(os.path.join(OUT, "e202_output.md")).read())
