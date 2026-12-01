#!/usr/bin/env python3
"""E175 -- fenetres de 12, 24 et 36 transitions : progression premiere, hauteur, phase, insertions hypothetiques, contrat (2026-10-05).

Definitions (sans ambiguite) :
  - membre k (k = 1, 2, ...) = k-ieme zero de la liste certifiee (E174/E174b : liste exhaustive, points distincts, simples, en
    ligne sous T_cut) ; nZeroSourceIndex(k) = k - 1 (nombre de membres de hauteur positive strictement en dessous) ;
  - Occ(k) = fnPrimeAtRank(k - 1) = PRIMES[k - 1] (PRIMES indexe a partir de 0 : PRIMES[0] = 2, Nat.nth Nat.Prime) ;
    expectedMinimumPrime(k) = p_min(k) = fnPrimeSuccessor(k - 1) = PRIMES[k] = Occ(k + 1) (premier partage du raccord k -> k+1) ;
  - fenetre W(n, m) : m transitions = m + 1 membres n, ..., n + m = m + 1 occurrences Occ(n), ..., Occ(n + m) ;
  - Tour du membre (beta, T) : position pi*Pi(q) = T log q - phi, phi = arctan(T/beta) ; contacts C_k = exp((phi + k pi)/T),
    produits UNIQUEMENT depuis (beta, T) (aucun premier, rang, kappa ou m injecte) ; cellule de q : k = ceil(Pi(q)) - 1,
    C_k < q <= C_{k+1} (regle du pivot) ;
  - quantites du depot (definitions exactes) :
      DTheta_j = phaseIncrement(member j, rang j) = pi Pi_j(p_{r+1}) - pi Pi_j(p_r) = T_j log(p_{r+1}/p_r)   (GrammarKinematics,
               sommation d'Abel ; c'est une progression de PHASE, non nulle meme si DeltaT_j = 0) ;
      J_j = interTowerExcess = DTheta_e(r) + DTheta_l(r+1) - T_e log(p_{r+2}/p_r) = (T_l - T_e) log(p_{r+2}/p_{r+1})
            (InterTowerExcess.interTowerExcess_eq) ;
      raccordShift(e, l) = pi Pi_l(Occ l) - pi Pi_e(Occ l) = (T_l - T_e) log Occ(l) - (phi_l - phi_e) ;
      occurrencePosition(k) = pi Pi_k(Occ k).
Les configurations hypothetiques (section 4) NE SONT PAS des spectres de zeta : ce sont des listes de points, re-ordonnees
lexicographiquement (hauteur, partie reelle), rangs et raccords recalcules.

Lancer : python3 e175_windows_12_24_36.py (numpy ; ~ 10 s). Sorties : e175_windows_12_24_36_output.md,
data/e175_windows_<N>_m<m>.csv (une ligne par fenetre).
"""
import math, os, sys, time, csv
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT, CHK = [], []
t0 = time.time()


def P(s=""): OUT.append(s)


def check(label, cond, detail=""):
    CHK.append((label, bool(cond)))
    P(f"- [{'PASS' if cond else 'FAIL'}] {label}" + (f" -- {detail}" if detail else ""))


G = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
LIM = 120000
sv = np.ones(LIM + 1, dtype=bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PRIMES = np.nonzero(sv)[0].astype(np.int64)
MS = (12, 24, 36)

P("# E175 -- fenetres de 12, 24, 36 transitions")
P("")
P("Membres : zeros certifies (E174b section 0 : 300 sous T_cut = 543,0857 ; 5000 sous T_cut = 5448,3852 ; points distincts, simples,")
P("en ligne). Les hauteurs d'Odlyzko (9 decimales) sont les valeurs flottantes de ces zeros (ecart aux boules Arb <= 2,9e-9).")
P("Tout ce qui suit sur la hauteur et la phase est NUMERIQUE (flottant) ; les bornes premieres sont des THEOREMES (section 2).")
P("")

# ------------------------------------------------------------------ 1. index
P("## 1. Index : membres, occurrences, premiers partages")
P("")
Occ = lambda k: int(PRIMES[k - 1])
Pmin = lambda k: int(PRIMES[k])
check("Occ(k+1) = p_min(k) pour k = 1..4999 (premier partage du raccord)", all(Occ(k + 1) == Pmin(k) for k in range(1, 5000)))
check("Occ(1) = 2, Occ(2) = 3, Occ(3) = 5 : Occ(k) > 3 <=> k >= 3", (Occ(1), Occ(2), Occ(3)) == (2, 3, 5))
check("hauteurs strictement croissantes (points distincts : chaque passage certifie avance en hauteur)", np.all(np.diff(G) > 0))
P("")

# ------------------------------------------------------------------ 2. progression premiere
P("## 2. Progression premiere minimale (theoremes compiles, Terminal/WindowProgression.lean) et minima observes")
P("")
P("Theoremes (premiers consecutifs > 3, sans alternance supposee) : g_j + g_{j+1} >= 6 ; m pair : p_{n+m} - p_n >= 3m ;")
P("m impair : p_{n+m} - p_n >= 3m - 1 ; L(n, m) = log(p_{n+m}/p_n) >= log(1 + 3m/p_n) (m pair).")
P("")
gaps = np.diff(PRIMES)
idx3 = np.nonzero(PRIMES > 3)[0]
pair_ok = all(gaps[i] + gaps[i + 1] >= 6 for i in idx3[:-2])
check("g_j + g_{j+1} >= 6 pour tous les premiers consecutifs > 3 jusqu'a 1,2e5", pair_ok,
      f"minimum observe {min(gaps[i] + gaps[i + 1] for i in idx3[:-2])}")
g = gaps[2:5040]   # ecarts a partir de p = 5
P("")
P("Ecarts entre premiers consecutifs, de 5 jusqu'au rang 5041 :")
P("")
P("| ecart exactement 2 | exactement 4 | >= 6 | classe 0 mod 6 | classe 2 (5 -> 1 mod 6) | classe 4 (1 -> 5 mod 6) |")
P("|---|---|---|---|---|---|")
P(f"| {np.sum(g==2)} | {np.sum(g==4)} | {np.sum(g>=6)} | {np.sum(g%6==0)} | {np.sum(g%6==2)} | {np.sum(g%6==4)} |")
res = PRIMES[2:5041] % 6
tr_ok = all(((g[i] % 6 == 2) == (res[i] == 5 and res[i + 1] == 1)) and ((g[i] % 6 == 4) == (res[i] == 1 and res[i + 1] == 5))
            and ((g[i] % 6 == 0) == (res[i] == res[i + 1])) for i in range(len(g)))
check("classe d'ecart mod 6 = transition de residus : 2 <=> 5 -> 1, 4 <=> 1 -> 5, 0 <=> meme residu", tr_ok)
P("")
P("Une alternance stricte des ecarts 2, 4 n'a pas lieu : les ecarts >= 6 (et de classe 0) sont majoritaires. Ce qui est compile est")
P("l'alternance des CLASSES NON NULLES (gapClass6_alternates) et la borne g_j + g_{j+1} >= 6 qui n'en depend pas.")
P("")
P("| N | m | fenetres (Occ(n) > 3) | p_{n+m} - p_n >= 3m (toutes) | minimum observe de p_{n+m} - p_n | min / (3m) | min de L - log(1 + 3m/p_n) | fenetres a classes 2/4 strictement alternees |")
P("|---|---|---|---|---|---|---|---|")
for N in (300, 5000):
    for m in MS:
        ns = range(3, N - m + 1)
        sp = [Occ(n + m) - Occ(n) for n in ns]
        Lm = [math.log(Occ(n + m) / Occ(n)) - math.log(1 + 3 * m / Occ(n)) for n in ns]
        alt = 0
        for n in ns:
            cl = [(Occ(k + 1) - Occ(k)) % 6 for k in range(n, n + m)]
            if all(c != 0 for c in cl) and all(cl[i] != cl[i + 1] for i in range(m - 1)): alt += 1
        ok = all(s >= 3 * m for s in sp) and all(v >= -1e-15 for v in Lm)
        check(f"N={N}, m={m} : borne 3m et borne logarithmique sur toutes les fenetres", ok)
        P(f"| {N} | {m} | {len(sp)} | {'oui' if ok else 'NON'} | {min(sp)} | {min(sp)/(3*m):.3f} | {min(Lm):.3e} | {alt} |")
P("")
P("Bornes GARANTIES (theoremes) et minima OBSERVES sont separes : le minimum observe depasse la borne ; la borne seule ne")
P("dit rien de la hauteur.")
P("")

# ------------------------------------------------------------------ 3. hauteur et phase
P("## 3. Hauteur, phase, contacts : fenetres de la liste certifiee (beta = 1/2 partout, certifie)")
P("")


def phi(b, T): return math.atan(T / b)


def pos(b, T, q): return (T * math.log(q) - phi(b, T)) / math.pi        # Pi(q)


def contact(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)


def cell(b, T, q): return math.ceil(pos(b, T, q)) - 1


def window_stats(mem, n0, m):
    """mem : liste de points (T, beta) tries ; n0 : indice 0-based du premier membre ; rangs = indices."""
    W = mem[n0:n0 + m + 1]
    r = list(range(n0, n0 + m + 1))
    occ = [int(PRIMES[k]) for k in r]
    T = [w[0] for w in W]; B = [w[1] for w in W]
    dT = [T[j + 1] - T[j] for j in range(m)]
    dth = [T[j] * math.log(int(PRIMES[r[j] + 1]) / int(PRIMES[r[j]])) for j in range(m)]
    J = [(T[j + 1] - T[j]) * math.log(int(PRIMES[r[j] + 2]) / int(PRIMES[r[j] + 1])) for j in range(m)]
    rac = [(T[j + 1] - T[j]) * math.log(occ[j + 1]) - (phi(B[j + 1], T[j + 1]) - phi(B[j], T[j])) for j in range(m)]
    Pi = [math.pi * pos(B[j], T[j], occ[j]) for j in range(m + 1)]
    ledger = (Pi[m] - Pi[0]) - (sum(rac) + sum(dth))
    abel = sum(dth) + sum(dT[j] * math.log(occ[j + 1]) for j in range(m)) - (T[m] * math.log(occ[m]) - T[0] * math.log(occ[0]))
    Jchk = max(abs((dth[j] + T[j + 1] * math.log(int(PRIMES[r[j] + 2]) / int(PRIMES[r[j] + 1])) - T[j] * math.log(int(PRIMES[r[j] + 2]) / int(PRIMES[r[j]]))) - J[j]) for j in range(m))
    H = sum(1 for x in dT if x == 0)
    cells_M = [(cell(B[j], T[j], occ[j + 1]), cell(B[j + 1], T[j + 1], occ[j + 1])) for j in range(m)]
    piv = all(contact(B[j], T[j], cell(B[j], T[j], occ[j])) < occ[j] <= contact(B[j], T[j], cell(B[j], T[j], occ[j]) + 1) * (1 + 1e-12)
              for j in range(m + 1))
    rac_list = rac
    return dict(rac_list=rac_list, span=T[m] - T[0], dTmin=min(dT), dTmax=max(dT), distinct=len(set(T)), H=H, prime=occ[m] - occ[0],
                L=math.log(occ[m] / occ[0]), dth=sum(dth), J=sum(J), rac=sum(rac), dPi=Pi[m] - Pi[0], ledger=ledger, abel=abel,
                Jchk=Jchk, cells=cells_M, piv=piv, Tmin=min(T))


BASE = [(float(t), 0.5) for t in G]
SUMMARY = {}
P("| N | m | fenetres | ecart de hauteur total (min / med / max) | DeltaT_j min | DeltaT_j max | hauteurs distinctes | H | sum DTheta (med) | sum J (med) | |registre| max | |Abel| max | |J| max err | regle du pivot |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for N in (300, 5000):
    for m in MS:
        rows = []
        for n0 in range(0, N - m):
            s = window_stats(BASE, n0, m)
            rows.append((n0 + 1, s))
        sp = np.array([s["span"] for _, s in rows])
        P(f"| {N} | {m} | {len(rows)} | {sp.min():.3f} / {np.median(sp):.3f} / {sp.max():.3f} | {min(s['dTmin'] for _, s in rows):.4f} | "
          f"{max(s['dTmax'] for _, s in rows):.3f} | {min(s['distinct'] for _, s in rows)} (toujours m+1) | {max(s['H'] for _, s in rows)} | "
          f"{np.median([s['dth'] for _, s in rows]):.2f} | {np.median([s['J'] for _, s in rows]):.3f} | {max(abs(s['ledger']) for _, s in rows):.1e} | "
          f"{max(abs(s['abel']) for _, s in rows):.1e} | {max(s['Jchk'] for _, s in rows):.1e} | {all(s['piv'] for _, s in rows)} |")
        SUMMARY[(N, m)] = rows
        with open(os.path.join(HERE, "data", f"e175_windows_{N}_m{m}.csv"), "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["n", "T_n", "T_n+m", "span", "dT_min", "dT_max", "distinct_heights", "H", "Occ_n", "Occ_n+m", "prime_progress",
                        "L", "floor_log", "sum_DTheta", "sum_J", "sum_raccordShift", "dPi", "ledger_residual", "abel_residual"])
            for n, s in rows:
                w.writerow([n, f"{G[n-1]:.9f}", f"{G[n-1+m]:.9f}", f"{s['span']:.9f}", f"{s['dTmin']:.9f}", f"{s['dTmax']:.9f}",
                            s["distinct"], s["H"], Occ(n), Occ(n + m), s["prime"], f"{s['L']:.12f}",
                            f"{math.log(1 + 3*m/Occ(n)) if Occ(n) > 3 else float('nan'):.12f}", f"{s['dth']:.9f}", f"{s['J']:.9f}",
                            f"{s['rac']:.9f}", f"{s['dPi']:.9f}", f"{s['ledger']:.2e}", f"{s['abel']:.2e}"])
ok_tel = all(abs(s["ledger"]) < 1e-6 and abs(s["abel"]) < 1e-6 and s["Jchk"] < 1e-8 for rows in SUMMARY.values() for _, s in rows)
check("sommes telescopiques : registre de chaine (chain_ledger), Abel (grammar_kinematics_abel), J (interTowerExcess_eq), toutes fenetres", ok_tel)
check("regle du pivot C_k < Occ <= C_{k+1}, contacts depuis (beta, T) seuls, tous les membres", all(s["piv"] for rows in SUMMARY.values() for _, s in rows))
P("")
P("Dependance a la hauteur (N = 5000) : ecart de hauteur total median par tranche de hauteur de depart, rapporte a l'ecart moyen")
P("2 pi m / log(T/2pi) (densite de Riemann-von Mangoldt, valeur moyenne, PAS une borne) :")
P("")
P("| m | T in [14, 100) | [100, 1000) | [1000, 3000) | [3000, 5448) |")
P("|---|---|---|---|---|")
for m in MS:
    cells = []
    for lo, hi in ((14, 100), (100, 1000), (1000, 3000), (3000, 5449)):
        v = [s["span"] / (2 * math.pi * m / math.log(G[n - 1] / (2 * math.pi))) for n, s in SUMMARY[(5000, m)] if lo <= G[n - 1] < hi]
        cells.append(f"{np.median(v):.3f} (min {min(v):.3f}, max {max(v):.3f})")
    P(f"| {m} | " + " | ".join(cells) + " |")
P("")
P("Statut de chaque lien premier / hauteur :")
P("")
P("| lien | statut |")
P("|---|---|")
P("| p_{n+m} - p_n >= 3m (m pair), L >= log(1 + 3m/p_n) | theoreme compile (WindowProgression) |")
P("| DTheta_j > 0 meme si DeltaT_j = 0 (passage de meme hauteur) | theoreme compile (progression de PHASE, non de hauteur) |")
P("| sum DTheta >= T_min * log(1 + 3m/p_n) | theoreme compile (T_min = hauteur minimale de la fenetre, parametre ; heights non decroissantes sur une chaine de passages : passage_height_le) |")
P("| registre de chaine, Abel, J = (T_l - T_e) log(p_{r+2}/p_{r+1}) | identites compilees, vraies pour TOUTE suite de hauteurs |")
P("| progression de hauteur minimale exigee par les premiers | aucune : l'identite d'Abel est satisfaite par toute suite de hauteurs, H = m compris (compile : window_abel_any_heights) |")
P("| ecart de hauteur moyen 2 pi m/log(T/2pi) | resultat experimental (densite moyenne) |")
P("| bornes de l'ecart de hauteur d'une fenetre par le comptage | Rosser 1941 (litterature), section 5 ; non compile |")
P("| « en regime ON, les ecarts de premiers ne sont atteints que par la hauteur » (auteur) | obligation ouverte |")
P("")

# ------------------------------------------------------------------ 4. insertions hypothetiques
P("## 4. Insertions hors ligne hypothetiques dans une fenetre, rangs et raccords recalcules")
P("")
P("Configurations : liste de points (T, beta). Operations : ADD = ajout d'une paire (1/2 - d, 1/2 + d) a la mi-hauteur de deux")
P("membres consecutifs (comptage avec multiplicite + 2) ; MOV = deux membres consecutifs remplaces par une paire a leur mi-hauteur")
P("(comptage avec multiplicite conserve ; changements de signe - 2). d = 0 : la paire devient UN point double (le rang, qui compte")
P("des points, n'avance que de 1). Apres chaque operation la liste est re-triee (hauteur, partie reelle), rangs et premiers")
P("reaffectes (Occ = PRIMES[rang]) : aucune ancienne correspondance premiere n'est conservee. Sous T_cut, toutes ces operations")
P("sont EXCLUES par le comptage certifie ; elles servent de controle du registre, pas de spectre de zeta.")
P("")


def apply_ops(base, ops, d):
    pts = list(base)
    drop = set()
    add = []
    for kind, k in ops:                      # k : indice 0-based du membre inferieur du couple (k, k+1)
        tm = (base[k][0] + base[k + 1][0]) / 2
        if kind == "mov": drop |= {k, k + 1}
        if d == 0: add.append((tm, 0.5))
        else: add += [(tm, 0.5 - d), (tm, 0.5 + d)]
    pts = [p for i, p in enumerate(pts) if i not in drop] + add
    pts.sort()
    return pts


def run(n0, m, ops, d):
    pert = apply_ops(BASE, ops, d)
    start = pert.index(BASE[n0])
    return window_stats(pert, start, m), window_stats(BASE, n0, m)


P("H = passages de meme hauteur DANS la fenetre de m transitions (une insertion poussee hors de la fenetre n'y compte pas).")
P("Deficit = ecart de hauteur de base moins ecart perturbe. Facteur m/(m - H) = avance moyenne que devraient fournir les passages")
P("verticaux restants SI l'ecart de base etait exige ; aucun theoreme ne l'exige (section 3).")
P("")
P("| n (debut) | m | operation | positions (decalage dans la fenetre) | d | H | ecart de hauteur base -> perturbe | deficit | facteur m/(m-H) | progression premiere (base = perturbe ?) | |Abel| |")
P("|---|---|---|---|---|---|---|---|---|---|---|")
INS = []
for n0 in (99, 2999):
    for m in MS:
        plans = [("ADD isolee", [("add", n0 + m // 2)]),
                 ("ADD x2 groupees", [("add", n0 + m // 2), ("add", n0 + m // 2 + 1)]),
                 ("ADD x3 groupees", [("add", n0 + m // 2 + i) for i in range(3)]),
                 ("ADD x3 reparties", [("add", n0 + 1), ("add", n0 + m // 2), ("add", n0 + m - 2)]),
                 ("MOV isolee", [("mov", n0 + m // 2)]),
                 ("MOV x3 reparties", [("mov", n0 + 1), ("mov", n0 + m // 2), ("mov", n0 + m - 3)])]
        for name, ops in plans:
            for d in (0.1,):
                s, b = run(n0, m, ops, d)
                INS.append((n0, m, name, d, s, b))
                P(f"| {n0+1} | {m} | {name} | {', '.join(str(k - n0) for _, k in ops)} | {d} | {s['H']} | {b['span']:.3f} -> {s['span']:.3f} | "
                  f"{b['span']-s['span']:.3f} | {m/(m-s['H']):.3f} | {s['prime'] == b['prime']} | {abs(s['abel']):.1e} |")
check("Abel exact sur toutes les configurations perturbees (identite aveugle aux hauteurs)", all(abs(s["abel"]) < 1e-6 for *_, s, b in INS))
check("progression premiere de la fenetre inchangee par toute insertion (fonction du rang seul)", all(s["prime"] == b["prime"] for *_, s, b in INS))
P("")
P("Meme nombre d'insertions (3), repartition differente : le deficit de hauteur depend de la repartition (memes premiers, meme")
P("progression premiere) ; aucune quantite du registre ne fixe un deficit maximal.")
P("")
P("### 4b. d -> 0 (aucun ecart minimal suppose) : fenetre n = 100, m = 24, une paire ADD au milieu")
P("")
P("| d | points dans la fenetre a la hauteur de la paire | H | deficit de hauteur | raccordShift du passage de meme hauteur | sum raccordShift (fenetre) | cellules de M au raccord de la paire (depart, arrivee) |")
P("|---|---|---|---|---|---|---|")
lim = []
for d in (0.3, 0.1, 0.01, 1e-3, 1e-6, 0.0):
    s, b = run(99, 24, [("add", 99 + 12)], d)
    j = [i for i in range(24) if (s["cells"][i] and True)]
    pert = apply_ops(BASE, [("add", 99 + 12)], d)
    st = pert.index(BASE[99]); W = pert[st:st + 25]
    tm = (BASE[111][0] + BASE[112][0]) / 2
    jj = [i for i in range(24) if W[i + 1][0] == tm][0]
    lim.append((d, s))
    hr = s["rac_list"][jj + 1] if d > 0 else float("nan")
    P(f"| {d:g} | {sum(1 for w in W if w[0] == tm)} | {s['H']} | {b['span']-s['span']:.4f} | {hr:.3e} | {s['rac']:.6f} | {s['cells'][jj]} |")
P("")
P("Pour tout d > 0 : H = 1 et deficit de hauteur INDEPENDANTS de d. Le raccord du passage de meme hauteur (rotation de phase")
P("arctan(T/(1/2 - d)) - arctan(T/(1/2 + d)) > 0) tend vers 0 avec d. La somme des raccords de la fenetre ne depend pas de d : les")
P("termes radiaux interieurs telescopent (chain_raccordShift_eq), seules les extremites les portent. Les cellules de M ne bougent")
P("pas (decalage de position < 1/(pi T) cellule). A d = 0 la paire est UN point double : H = 0 en points, multiplicite 2, rangs")
P("decales de 1 seulement. Aucun ecart minimal d n'entre dans le registre ; la frontiere d = 0 change le compte des POINTS (rang)")
P("sans changer le comptage avec multiplicite.")
P("")

# ------------------------------------------------------------------ 5. contrat
P("## 5. Contrat A / B / C sur les memes objets (comptage de Rosser 1941, litterature, NON compile)")
P("")
P("E(t) = 0,137 log t + 0,443 log log t + 1,588 ; |N(t) - F(t)| <= E(t), F(t) = t/2pi log(t/2pi) - t/2pi + 7/8 (N avec multiplicite).")
P("A (progression minimale exigee) : m + 1 points dans [a, b] => N(b) - N(a-) >= m + 1 => b - a >= 2pi (m + 1 - E(a) - E(b))/log(b/2pi).")
P("B (compensation maximale d'un passage vertical) : aucun point strictement entre a et b => b - a <= 2pi (E(a) + E(b))/log(a/2pi).")
P("Fibre : N(T+) - N(T-) <= 2 E(T) => au plus K(T) = floor(2E(T)) points a une meme hauteur.")
P("C (memes objets, meme fenetre) : H passages de meme hauteur, m - H verticaux ; A et B donnent (m - H) * B_max >= A_min, et la fibre")
P("donne H <= (m + 1) - ceil((m + 1)/K).")
P("")


def E(t): return 0.137 * math.log(t) + 0.443 * math.log(math.log(t)) + 1.588


ok_AB = True
for n in range(1, 5000):
    a, b = G[n - 1], G[n]
    if b - a > 2 * math.pi * (E(a) + E(b)) / math.log(a / (2 * math.pi)): ok_AB = False
for m in MS:
    for n, s in SUMMARY[(5000, m)]:
        a, b = G[n - 1], G[n - 1 + m]
        if s["span"] < 2 * math.pi * (m + 1 - E(a) - E(b)) / math.log(b / (2 * math.pi)) - 1e-12: ok_AB = False
check("les fenetres certifiees respectent A et B (coherence du contrat avec les donnees)", ok_AB)
P("")
P("| T | m | A_min (ecart total minimal) | B_max (ecart max d'un passage) | K (points max par fibre) | H max par A/B | H max par la fibre | paire isolee (H = 1) exclue ? |")
P("|---|---|---|---|---|---|---|---|")
for T in (100.0, 543.0857, 5448.3852, 1e5, 1e10, 1e20):
    for m in MS:
        Amin = 2 * math.pi * (m + 1 - 2 * E(T)) / math.log(T / (2 * math.pi))
        Bmax = 2 * math.pi * 2 * E(T) / math.log(T / (2 * math.pi))
        K = math.floor(2 * E(T))
        hab = m - math.ceil(Amin / Bmax) if Amin > 0 else m
        hfib = (m + 1) - math.ceil((m + 1) / K)
        P(f"| {T:.4g} | {m} | {Amin:.3f} | {Bmax:.3f} | {K} | {hab} | {hfib} | non |")
P("")
P("(Approximation T commune aux deux extremites ; A_min <= 0 => A ne contraint pas.) Lecture : le comptage LIMITE LA FREQUENCE des")
P("passages de meme hauteur dans une fenetre (fibres d'au plus K points, H borne), mais H = 1 (une paire isolee) est toujours")
P("permis : aucune insertion isolee n'est exclue au-dela de T_cut. Les insertions REPETEES dans une meme fibre au-dela de K sont")
P("exclues ; des insertions repetees dans des fibres distinctes ne le sont pas (elles conservent le comptage avec multiplicite si")
P("elles remplacent des points en ligne : MOV).")
P("Zeta 23 (compile dans son depot, non integre) : N(t, t + 1] <= 540 000 000 log(|t| + 3) (zeta_local_zero_count_explicit) donne")
P(f"K <= 5,4e8 log(T + 3), soit {5.4e8*math.log(5451.4):.3g} a T = 5448 : meme nature (frequence), beaucoup plus faible, sans Rosser.")
P("")
P("## 6. Bilan des controles")
P("")
P(f"{sum(c for _, c in CHK)}/{len(CHK)} PASS ; duree {time.time()-t0:.0f} s.")
open(os.path.join(HERE, "e175_windows_12_24_36_output.md"), "w").write("\n".join(OUT) + "\n")
print("\n".join(OUT[-3:]))
if not all(c for _, c in CHK): sys.exit(1)
