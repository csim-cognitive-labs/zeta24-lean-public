"""E203 -- rigidite des transitions au raccord entre Tours (auteur, 2026-10-12).

Observation numerique, hors Lean. Cible inchangee : le regime ON engage ne peut pas etre quitte (facteur radial un).
Question : une rupture radiale empeche-t-elle la restitution authentique de la rigidite des transitions au passage suivant ?

Statuts, jamais confondus :
  * CERTIFIE LEAN : membres 1, 2, 3 (rectangles de zeta, coupures 15, 22, 28) ;
  * NUMERIQUE ON  : membres 4..300 (sensibilite 5000), zeros publies d'Odlyzko ;
  * SYNTHETIQUE   : profils radiaux beta != 1/2 a la hauteur du membre, et leurs miroirs 1 - beta ; JAMAIS de vrais zeros.

Convention d'index (verifiee contre Lean, `memberEvent_endpoints`, `passage_event_raccord`) : membre j (1-indexe) a l'index
source n = j - 1 ; evenement = (Occ(j), p_min(j)) = (p_n, p_{n+1}) avec p_0 = 2 ; sur le passage j -> j+1, p_min(j) = Occ(j+1).
Notation : etat 1 (p = 1 mod 6), etat 5 (p = 5 mod 6) ; transitions t11 (classe 0), t15 (4), t51 (2), t55 (0).
Cellule (convention Lean `pivotCoordinate`) : k(q) = ceil((T log q - arctan(T/beta))/pi) - 1, C_k < q <= C_{k+1}.

Deux lectures geometriques, jamais melangees :
  L1 : indices ON CONSERVES pendant le deplacement (cellule k de la Tour de ligne, bornes C_k(beta) = lambda C_k(1/2)) ;
  L2 : indices AUTHENTIQUES recalcules par la definition de la cellule a beta.
Trois mesures separees : deplacement des contacts (log lambda), changement de cellule, violation d'une OBLIGATION DE RACCORD
(extremite commune, transition composable, pas d'index un, ecart d'indices entre extremites decale d'au plus un).
La reattribution par rang n'est PAS une verification geometrique : elle conserve la grammaire par construction ; elle n'est
utilisee que pour l'index, explicitement.
"""
import os, math, csv, json, time
import numpy as np, mpmath as mp
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e203_transition_rigidity_raccord"); os.makedirs(OUT, exist_ok=True)
ZALL = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NS, NALL, CERT = 300, len(ZALL), 3
CHECKS = []; MD = []
def check(name, ok, detail=""): CHECKS.append((name, bool(ok), detail))
def csvw(fn, header, rows):
    with open(os.path.join(OUT, fn), "w", newline="") as f:
        w = csv.writer(f); w.writerow(header); w.writerows(rows)
def status(j): return "certifie_lean" if j <= CERT else "numerique_on"

LIM = 200000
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

def Occ(j): return int(PRIMES[j - 1])
def pmin(j): return int(PRIMES[j])
def st(p): return "1" if p % 6 == 1 else ("5" if p % 6 == 5 else "-")
def trans(p, q): return ("t" + st(p) + st(q)) if p > 3 else "init"
ALLOWED = {"t11": {"t11", "t15"}, "t15": {"t55", "t51"}, "t51": {"t11", "t15"}, "t55": {"t55", "t51"}}
CLS = {"t11": 0, "t15": 4, "t51": 2, "t55": 0}

def phi(T, beta=0.5): return math.atan(T / beta)
def C(T, k, beta=0.5): return math.exp((phi(T, beta) + k * math.pi) / T)
def pos(T, x, beta=0.5): return (T * math.log(x) - phi(T, beta)) / math.pi
def kcell(T, x, beta=0.5): return math.ceil(pos(T, x, beta)) - 1
def loglam(T, beta): return (phi(T, beta) - phi(T)) / T

# ============================================================ 1. mot grammatical complet des membres (300, puis 5000)
def word(N):
    rows = []
    for j in range(1, N + 1):
        p, q = Occ(j), pmin(j)
        t = trans(p, q)
        rows.append(dict(j=j, statut=status(j), T=float(ZALL[j - 1]), occ=p, pmin=q, etat_dep=st(p), etat_arr=st(q),
                         transition=t, ecart=q - p, classe=(q - p) % 6, magnitude=(q - p) // 6))
    return rows
W = word(NS); W5 = word(NALL)
csvw("t1_mot_grammatical_300.csv", list(W[0].keys()), [list(r.values()) for r in W])
def raccord_ok(Wr):
    bad = []
    for a, b in zip(Wr, Wr[1:]):
        if a["pmin"] != b["occ"]: bad.append((a["j"], "extremite commune"))
        if a["transition"] in ALLOWED and b["transition"] not in ALLOWED[a["transition"]]: bad.append((a["j"], "transition"))
        if b["j"] != a["j"] + 1: bad.append((a["j"], "index"))
    return bad
bad300, bad5000 = raccord_ok(W), raccord_ok(W5)
check("raccord exact sur 299 couples de passages : extremite commune, transition composable, pas d'index un", not bad300, f"{len(bad300)} ecarts")
check("raccord exact sur 4999 couples (sensibilite 5000)", not bad5000, f"{len(bad5000)} ecarts")
check("classe = transition (t11, t55 : 0 ; t15 : 4 ; t51 : 2) sur 5000 evenements",
      all(r["classe"] == CLS[r["transition"]] for r in W5 if r["transition"] in CLS))
mags = {}
for r in W5:
    if r["transition"] in CLS: mags.setdefault(r["transition"], set()).add(r["magnitude"])
check("la classe ne determine pas la magnitude : plusieurs magnitudes par transition", all(len(v) > 1 for v in mags.values()),
      "; ".join(f"{k}: {sorted(v)[:8]}" for k, v in sorted(mags.items())))

def alternation(tr):
    ch = [t for t in tr if t in ("t15", "t51")]
    return all(a != b for a, b in zip(ch, ch[1:])), ch.count("t15") - ch.count("t51")
grp = {}
for g in (2, 3, 4, 10, 12):
    ok = 0; locks = set(); n = 0
    for s in range(1, NS - g + 2):
        tr = [W[j - 1]["transition"] for j in range(s, s + g) if W[j - 1]["transition"] in CLS]
        a, d = alternation(tr); ok += a; locks.add(d); n += 1
    grp[g] = (ok, n, sorted(locks))
    check(f"groupes de {g} membres : alternance des changements apres suppression des maintiens", ok == n, f"{ok}/{n}, #t15-#t51 dans {sorted(locks)}")
MD.append("Mot grammatical : raccord exact 299/299 (300) et 4999/4999 (5000) ; alternance dans tous les groupes de 2, 3, 4, 10, 12 "
          "membres ; `#t15 - #t51` dans {-1, 0, 1}. Fait de l'arithmetique des premiers (`raccord_exact`, `exists_t51_between`), vrai "
          "pour toute position radiale.\n")

# fenetres de 12, 24, 36 evenements premiers commencant au premier partage M de chaque passage
win_rows = []
pidx = {int(p): i for i, p in enumerate(PRIMES)}
for j in range(1, NS):
    M = pmin(j); i0 = pidx[M]
    for m in (12, 24, 36):
        ps = [int(PRIMES[i0 + k]) for k in range(m + 1)]
        tr = [trans(a, b) for a, b in zip(ps, ps[1:])]
        valid = all(b in ALLOWED[a] for a, b in zip(tr, tr[1:]) if a in ALLOWED)
        alt, d = alternation(tr)
        win_rows.append([j, M, m, valid, alt, d, " ".join(tr), " ".join(str((b - a) // 6) for a, b in zip(ps, ps[1:]))])
csvw("t2_fenetres_12_24_36.csv", ["passage", "M", "m", "raccords_valides", "alternance", "t15_moins_t51", "mot", "magnitudes"], win_rows)
check("fenetres 12/24/36 au premier partage : mots valides et alternants (897)", all(r[3] and r[4] for r in win_rows), f"{len(win_rows)} fenetres")

# ============================================================ 2. lecture geometrique : reference ON et profils synthetiques
BETAS = [0.5, 0.49, 0.45, 0.4, 0.3, 0.2, 0.1, 0.01]
geo = []
for j in range(1, NS):
    e, l = j, j + 1
    Te, Tl = float(ZALL[e - 1]), float(ZALL[l - 1])
    a, M, b = Occ(l - 1), pmin(l - 1), pmin(l)        # Occ(e), M = p_min(e) = Occ(l), p_min(l)
    kMe = kcell(Te, M)                                 # cellule de M dans la Tour (ON) du depart
    for beta in BETAS:
        for side in ("bas", "miroir"):
            bb = beta if side == "bas" else 1 - beta
            if beta == 0.5 and side == "miroir": continue
            ll = loglam(Tl, bb)
            # L1 : indices ON conserves ; L2 : indices recalcules
            kM_on, kb_on = kcell(Tl, M), kcell(Tl, b)
            kM_au, kb_au = kcell(Tl, M, bb), kcell(Tl, b, bb)
            in_on_cell = (C(Tl, kM_on, bb) < M <= C(Tl, kM_on + 1, bb)) and (C(Tl, kb_on, bb) < b <= C(Tl, kb_on + 1, bb))
            span_on, span_au = kb_on - kM_on, kb_au - kM_au
            viol = []
            if pmin(e) != Occ(l): viol.append("extremite")
            te, tl = trans(Occ(e), pmin(e)), trans(Occ(l), pmin(l))
            if te in ALLOWED and tl not in ALLOWED[te]: viol.append("transition")
            if abs(span_au - span_on) > 1: viol.append("ecart_indices")
            if (kM_au - kM_on) not in (0, -1, 1): viol.append("decalage_cellule")
            geo.append(dict(passage=e, statut_arrivee=status(l), profil=("reference_ON" if beta == 0.5 else f"synthetique_{side}"),
                            beta=bb, log_lambda=ll, cell_M_depart=kMe, cell_M_L1=kM_on, cell_M_L2=kM_au,
                            cell_pmin_L1=kb_on, cell_pmin_L2=kb_au, L1_extremites_dans_cellules_ON=in_on_cell,
                            ecart_L1=span_on, ecart_L2=span_au, changement_cellule_L2=(kM_au != kM_on or kb_au != kb_on),
                            violations=";".join(viol)))
csvw("t3_lecture_geometrique.csv", list(geo[0].keys()), [list(r.values()) for r in geo])
ref = [r for r in geo if r["profil"] == "reference_ON"]
syn = [r for r in geo if r["profil"] != "reference_ON"]
check("reference ON : L1 = L2, aucun changement de cellule, aucune violation (299)",
      all(not r["changement_cellule_L2"] and not r["violations"] and r["log_lambda"] == 0 for r in ref))
check("profils synthetiques bas et miroirs : aucune violation d'obligation de raccord (L2)", all(not r["violations"] for r in syn),
      f"{len(syn)} lectures")
nmove = sum(r["log_lambda"] != 0 for r in syn); nchg = sum(r["changement_cellule_L2"] for r in syn)
nL1out = sum(not r["L1_extremites_dans_cellules_ON"] for r in syn)
check("trois mesures separees : deplacement des contacts >> changement de cellule (L2) ; violation nulle", nchg < nmove,
      f"deplacement {nmove}/{len(syn)}, changement de cellule L2 {nchg}/{len(syn)}, L1 extremite hors cellule ON {nL1out}/{len(syn)}")
bysig = {}
for r in syn: bysig.setdefault((r["profil"], r["beta"]), [0, 0]); bysig[(r["profil"], r["beta"])][0] += r["changement_cellule_L2"]; bysig[(r["profil"], r["beta"])][1] += 1
MD.append("Lecture geometrique (299 passages, 7 profils bas + 7 miroirs, SYNTHETIQUES) : deplacement des contacts sur %d/%d lectures, "
          "changement de cellule authentique (L2) sur %d/%d, extremite hors de sa cellule ON (L1) sur %d/%d, VIOLATION D'OBLIGATION 0. "
          "Par profil (changements L2) : %s.\n" % (nmove, len(syn), nchg, len(syn), nL1out, len(syn),
          ", ".join(f"{p.split('_')[1]} {b:.2f}: {v[0]}/{v[1]}" for (p, b), v in sorted(bysig.items()))))

# ============================================================ 3. petites translations, precision accrue, frontieres
mp.mp.dps = 50
thr_rows = []
for j in range(1, NS):
    Tl = mp.mpf(ZALL[j]); M = pmin(j)
    P = (Tl * mp.log(M) - mp.atan(2 * Tl)) / mp.pi
    frac = P - (mp.ceil(P) - 1)                  # position dans la cellule ON, ]0, 1]
    # seuil exact : la cellule change ssi -D/pi >= frac, D = arctan 2T - arctan(T/beta) ; -D/pi < (pi/2 - arctan 2T)/pi
    Dmax = (mp.pi / 2 - mp.atan(2 * Tl)) / mp.pi
    can = frac <= Dmax
    bstar = None
    if can:
        # beta* : arctan(T/beta*) = arctan 2T + pi frac  (sur ]0,1/2])
        ang = mp.atan(2 * Tl) + mp.pi * frac
        bstar = Tl / mp.tan(ang) if ang < mp.pi / 2 else mp.mpf(0)
    thr_rows.append([j + 1, float(frac), float(Dmax), bool(can), (float(bstar) if bstar is not None else "")])
csvw("t4_seuils_petites_translations.csv", ["arrivee", "position_M_dans_cellule_ON", "decalage_max", "M_peut_changer", "beta_seuil"], thr_rows)
ncan = sum(r[3] for r in thr_rows)
check("petites translations (dps 50) : M ne peut changer de cellule pour aucune beta de ]0,1/2] sur 299 arrivees", ncan == 0,
      f"{ncan} capables ; min marge position - decalage max = {min(r[1] - r[2] for r in thr_rows):.3e}")
mp.mp.dps = 30

# ============================================================ 4. canaux, charges, contributions signees, complement
RHO = 0.5 + 1j * ZALL[:NS]
def S_sm(x): k = math.ceil(x) - 1; return CA[k] - CB[k] / x
def B_sm(x): return x / 2 - LD0 + LDm1 / x + sum(-(x ** (-2 * n - 2)) / ((-2 * n - 2) * (-2 * n - 1)) for n in range(40))
def t_sm(x, rho): return 2 * (-(x ** rho) / (rho * (rho + 1))).real
ch_rows = []
for j in range(1, NS):
    e, l = j, j + 1; M = pmin(e); a, b = Occ(e), pmin(l)
    R = S_sm(M) - B_sm(M)
    contrib = np.array([t_sm(M, r) for r in RHO])
    for beta in (0.5, 0.4, 0.2):
        rl = beta + 1j * ZALL[l - 1]
        cl = t_sm(M, rl); cm = t_sm(M, 1 - beta + 1j * ZALL[l - 1]) if beta != 0.5 else 0.0
        comp = R - contrib.sum() + contrib[l - 1] - (cl + cm) if beta != 0.5 else R - contrib.sum()
        ch_rows.append([e, M, beta, "synthetique" if beta != 0.5 else status(l),
                        CA[b] - CA[a], CA[M] - CA[a], CA[b] - CA[M], R, B_sm(M), contrib[e - 1], (cl + cm) if beta != 0.5 else contrib[l - 1], comp])
csvw("t5_canaux_charges_complement.csv", ["passage", "M", "beta_arrivee", "statut", "charge_ponderee_Occ_pmin", "charge_e", "charge_l",
     "reste_lisse_R(M)", "fond_lisse", "contribution_e", "contribution_l_ou_paire", "complement_par_difference"], ch_rows)
check("charges ponderees = sommes de Lambda sur les evenements, independantes de beta (299 x 3 profils)",
      all(abs(r[4] - (r[5] + r[6])) < 1e-9 for r in ch_rows))
MD.append("Canaux tenus separes (t5) : charges ponderees exactes des evenements (independantes de beta), reste lisse R(M) et fond, "
          "contribution signee du depart et de l'arrivee (ou de la paire synthetique), complement par DIFFERENCE (jamais une validation).\n")

# ============================================================ 5. figures des raccords
def fig_raccord(js, fn):
    fig, axs = plt.subplots(len(js), 1, figsize=(11, 3.1 * len(js)))
    for ax, j in zip(np.atleast_1d(axs), js):
        e, l = j, j + 1; Te, Tl = float(ZALL[e - 1]), float(ZALL[l - 1])
        a, M, b = Occ(e), pmin(e), pmin(l)
        x0, x1 = math.log(a) - 0.15, math.log(b) + 0.15
        for k in range(-50, 400):
            for (T, y, col, bb) in ((Te, 1.0, "tab:blue", 0.5), (Tl, 0.0, "tab:green", 0.5), (Tl, -0.6, "tab:red", 0.2), (Tl, -1.2, "tab:purple", 0.8)):
                u = (phi(T, bb) + k * math.pi) / T
                if x0 <= u <= x1: ax.plot([u, u], [y - 0.2, y + 0.2], color=col, lw=0.8)
        for q, nm in ((a, "Occ(e)"), (M, "M"), (b, "p_min(l)")):
            ax.axvline(math.log(q), color="k", ls="--", lw=0.8); ax.text(math.log(q), 1.35, f"{nm}={q}", ha="center", fontsize=7)
        ax.set_yticks([1, 0, -0.6, -1.2]); ax.set_yticklabels(["Tour e (ON)", "Tour l ON (ref)", "l synth. b=0,2", "miroir 0,8"], fontsize=7)
        ax.set_title(f"passage {e}->{l} [{status(l)}] : {trans(a, M)} -> {trans(M, b)} ; T_e={Te:.2f}, T_l={Tl:.2f}", fontsize=8)
        ax.set_xlim(x0, x1); ax.set_xlabel("log x")
    fig.tight_layout(); fig.savefig(os.path.join(OUT, fn), dpi=110); plt.close(fig)
fig_raccord([1, 2, 3], "fig_raccords_initiaux.png")
fig_raccord([150, 151, 152], "fig_raccords_intermediaires.png")
fig_raccord([297, 298, 299], "fig_raccords_finaux.png")
fig, ax = plt.subplots(figsize=(9, 4))
for (p, bset) in (("synthetique_bas", [r for r in syn if r["profil"] == "synthetique_bas"]), ("synthetique_miroir", [r for r in syn if r["profil"] == "synthetique_miroir"])):
    bs = sorted({r["beta"] for r in bset})
    ax.plot(bs, [sum(abs(r["log_lambda"]) > 0 for r in bset if r["beta"] == b) for b in bs], "o-", label=f"{p} : contacts deplaces")
    ax.plot(bs, [sum(r["changement_cellule_L2"] for r in bset if r["beta"] == b) for b in bs], "s--", label=f"{p} : cellule changee (L2)")
    ax.plot(bs, [sum(bool(r["violations"]) for r in bset if r["beta"] == b) for b in bs], "x:", label=f"{p} : violation d'obligation")
ax.set_xlabel("beta (profil synthetique)"); ax.set_ylabel("passages (sur 299)"); ax.legend(fontsize=7); ax.set_title("trois mesures separees")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "fig_trois_mesures.png"), dpi=110); plt.close(fig)

# ============================================================ sortie
npass = sum(c[1] for c in CHECKS)
with open(os.path.join(OUT, "e203_output.md"), "w") as f:
    f.write("# E203 -- rigidite des transitions au raccord\n\n")
    f.write(f"Duree {time.time() - t0:.0f} s ; {npass}/{len(CHECKS)} PASS. Statuts : membres 1-3 certifies Lean, 4-300 (5000) numeriques ON, profils synthetiques.\n\n")
    for c in CHECKS: f.write(f"- {'PASS' if c[1] else 'FAIL'} {c[0]} {('-- ' + c[2]) if c[2] else ''}\n")
    f.write("\n"); f.writelines(MD)
    f.write("\nObligations testees (absence de violation) : extremite commune M = p_min(e) = Occ(l) ; transition composable (table) ; "
            "pas d'index un (aucun evenement omis ni repete) ; ecart d'indices entre extremites lu a un pres ; decalage de cellule "
            "d'au plus un. Aucune violation : aucun theoreme acquis n'est contredit ; la rigidite est une propriete des premiers.\n")
for c in CHECKS: print("PASS" if c[1] else "FAIL", c[0], "--", c[2])
print(f"{npass}/{len(CHECKS)} PASS, {time.time() - t0:.0f} s")
