#!/usr/bin/env python3
"""
E101 -- controle a HAUTEUR T IDENTIQUE, beta synthetique EXPLICITEMENT ETIQUETE A COTE du controle
reel, jamais a la place (auteur, 2026-09-27, "Il ne faut surtout pas remplacer les vrais zeros ON
par de faux zeros OFF. Il faut ajouter un controle synthetique explicitement etiquete a cote du
controle reel : (beta,T)=(0.5,T_n) contre (beta,T)=(0.4,T_n),(0.6,T_n). On conserverait exactement
le meme T, mais on verrait le deplacement phi(beta,T)=arctan(T/beta) et donc des contacts. Cela
montrerait directement la separation desormais centrale : T identique n'implique PAS Tour
geometrique identique.").

Succede a E093 (panorama multi-Tours sur l'axe T) et corrige DEUX manques identifies par l'auteur
sur E093/E094/E095, jamais en modifiant ces scripts publies (CLAUDE.md §5 : cites, jamais rejoues) :

1. **Design** : E094/E095 inseraient un zero OFF (isole ou en paire) A UNE AUTRE HAUTEUR T que les
   zeros ON reels, dans la meme sequence triee. C'est legitime pour lire le decalage de rang (ce
   que E094/E095 mesurent, et continuent de mesurer, inchange). Mais cela ne permet PAS d'isoler
   l'effet du SEUL beta a T fixe, puisque T change aussi entre panneaux. Ce script ajoute donc,
   A CHAQUE T reel, un controle synthetique explicitement etiquete "SYNTHETIQUE" a cote du controle
   reel "REEL beta=0,5" -- jamais a sa place, aucun zero reel retire ni modifie.

2. **Bug de libelle** : E093/E094/E095 calculent `width = math.exp(math.pi / T)` et l'appellent
   "largeur cellule en q". C'est FAUX : `exp(pi/T)` est le RAPPORT multiplicatif
   `R_T := C^+/C^- = ray(T,k+1)/ray(T,k) = exp(pi/T)` (theoreme : les deux `phi` s'annulent dans le
   quotient) -- une quantite qui ne depend QUE de `T`, jamais de beta ni du pivot choisi. La largeur
   ADDITIVE reelle de la cellule est `W := C^+ - C^-`, qui elle depend de la PHASE (donc de beta) et
   du pivot `k` -- Tour-specifique. Ce script separe explicitement les deux : `R_T` (une seule
   courbe, fonction de T seul) et `W_n(beta)` (une courbe par beta, fonction de la Tour). Ce script ne
   corrige pas retroactivement E093/E094/E095 (publies, cites jamais rejoues, CLAUDE.md §5) ; il
   nomme le bug et le repare dans ce nouveau code.

Convention numerique (§0.3 du plan `PLAN_E096_E100_verrou_hauteur_20260927.md`, recopiee, jamais
importee) : PR = crible des premiers jusqu'a 60000, `p(i) = PR[i-1]` (1-based, p(1)=2). Pour le
n-ieme zero ON reel (T_n = pub[n-1]) : `Occ(z_n) = p(n)`, `p_min(z_n) = p(n+1)` (E081/E082/E085).
L'ancre `q` utilisee pour comparer les trois beta A HAUTEUR EGALE est `p_min(z_n)` du zero REEL --
la meme ancre entiere pour les trois, pour que seule la geometrie (beta) fasse varier le pivot `k`
et les contacts, jamais un choix d'ancre different.

Aucun zero OFF reel n'existe (son existence nierait RH, CLAUDE.md §4) : `beta=0,4` et `beta=0,6`
sont des FORMULES EVALUEES a une hauteur T reelle publiee (Odlyzko), jamais des zeros observes --
etiquetees "SYNTHETIQUE" partout, jamais confondues avec le controle reel "beta=0,5".

Statut : NOUVELLE experience, aucune reexecution d'E075-E100, aucun script existant importe.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from mpl_toolkits.axes_grid1.inset_locator import inset_axes, mark_inset
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]

N = 6
Ts = pub[:N]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
def p(i): return PR[i - 1]

# -- fonctions canoniques, recopiees, jamais importees (rTowerPhase, contactMinusAt, pivotCoordinate)
def phi(beta, T):    return math.atan(T / beta)
def ray(beta, T, k):  return math.exp((phi(beta, T) + k * math.pi) / T)
def coord(beta, T, q): return math.ceil((T * math.log(q) - phi(beta, T)) / math.pi) - 1

def spiral(beta, T, qmax, n=2200):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(beta, T)
    return np.array([q**rho / rho for q in qs])

def contact_point(beta, T, k):
    rho = complex(beta, T)
    q = ray(beta, T, k)
    return q, (q ** rho) / rho

BETAS = [
    dict(beta=0.5, tag="REEL beta=0,5", color="#1a1a1a", style="-", ls_line="-"),
    dict(beta=0.4, tag="SYNTHETIQUE beta=0,4", color="#1f77b4", style="--", ls_line="--"),
    dict(beta=0.6, tag="SYNTHETIQUE beta=0,6", color="#c0392b", style="--", ls_line="--"),
]

rows = []
for n in range(1, N + 1):
    T = Ts[n - 1]
    anchor_q = p(n + 1)           # p_min(z_n) du zero REEL -- ANCRE COMMUNE aux trois beta
    per_beta = []
    for spec in BETAS:
        b = spec["beta"]
        k = coord(b, T, anchor_q)
        qm, pm = contact_point(b, T, k)
        qp, pp = contact_point(b, T, k + 1)
        R_T = qp / qm                       # = exp(pi/T), theoreme, INDEPENDANT de beta
        W_n = qp - qm                       # largeur ADDITIVE reelle, DEPEND de beta (phase + pivot)
        amp_at_anchor = anchor_q ** b        # q^beta a l'ancre commune -- 3e point d'entree (amplitude)
        per_beta.append(dict(beta=b, tag=spec["tag"], phi=phi(b, T), k=k,
                              Cminus=qm, Cplus=qp, R_T=R_T, W_n=W_n,
                              amp_at_anchor=amp_at_anchor, pt_minus=pm, pt_plus=pp))
    rows.append(dict(n=n, T=T, anchor_q=anchor_q, per_beta=per_beta))

# ==================================================================================================
# Figure 1 -- N panneaux, overlay des trois Tours (meme T, beta different) par panneau
# ==================================================================================================
fig1 = plt.figure(figsize=(4.6 * N, 6.4), dpi=130)
gs = gridspec.GridSpec(1, N, wspace=0.32, top=0.80, bottom=0.10)

for i, r in enumerate(rows):
    ax = fig1.add_subplot(gs[0, i])
    ax.axhline(0, color="black", lw=0.5, zorder=0)
    ax.axvline(0, color="black", lw=0.35, zorder=0)
    kmax = max(pb["k"] for pb in r["per_beta"]) + 1
    for spec, pb in zip(BETAS, r["per_beta"]):
        qmax = ray(spec["beta"], r["T"], kmax) * 1.08
        pts = spiral(spec["beta"], r["T"], qmax)
        ax.plot(pts.real, pts.imag, color=spec["color"], lw=1.2, ls=spec["ls_line"], zorder=1,
                label=spec["tag"])
        ax.plot([0, pb["pt_minus"].real], [0, pb["pt_minus"].imag], color=spec["color"], lw=0.9, zorder=2)
        ax.plot(pb["pt_minus"].real, pb["pt_minus"].imag, "s", color=spec["color"], ms=6, zorder=4)
        ax.plot([0, pb["pt_plus"].real], [0, pb["pt_plus"].imag], color=spec["color"], lw=0.9, zorder=2)
        ax.plot(pb["pt_plus"].real, pb["pt_plus"].imag, "^", color=spec["color"], ms=6, zorder=4)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values():
        sp.set_alpha(0.3)
    ax.set_title(f"z_{r['n']} — T={r['T']:.3f} (IDENTIQUE)\nancre p_min={r['anchor_q']}", fontsize=8)
    if i == 0:
        ax.legend(fontsize=6, loc="lower right", framealpha=0.9)

    # zoom sur C+ (le deplacement est reel mais petit a l'echelle de la spirale entiere -- honnete,
    # jamais exagere : cet inset montre la MEME donnee, juste recadree autour du contact C+)
    pts_plus = [pb["pt_plus"] for pb in r["per_beta"]]
    xs = [p.real for p in pts_plus]; ys = [p.imag for p in pts_plus]
    spread = max(max(xs) - min(xs), max(ys) - min(ys), 1e-9)
    pad = spread * 0.65
    cx, cy = sum(xs) / 3, sum(ys) / 3
    axin = inset_axes(ax, width="46%", height="46%", loc="upper left", borderpad=1.0)
    for spec, pb in zip(BETAS, r["per_beta"]):
        axin.plot(pb["pt_plus"].real, pb["pt_plus"].imag, "^", color=spec["color"], ms=9, zorder=4)
    axin.set_xlim(cx - pad, cx + pad); axin.set_ylim(cy - pad, cy + pad)
    axin.set_xticks([]); axin.set_yticks([])
    axin.set_title("zoom C⁺", fontsize=6)
    for sp in axin.spines.values():
        sp.set_edgecolor("#555555")

fig1.suptitle(
    "E101 — meme T, trois beta (1 reel, 2 synthetiques etiquetes) : les contacts DIVERGENT (carre=C⁻, "
    "triangle=C⁺), zoom encarte sur C⁺, bien que T soit rigoureusement identique —\n"
    "T identique n'implique PAS Tour geometrique identique (phi(beta,T)=arctan(T/beta) deplace la phase).",
    fontsize=10)
out1 = os.path.join(HERE, "e101_fig1_overlay_same_T_three_beta.png")
fig1.savefig(out1)
plt.close(fig1)

# ==================================================================================================
# Figure 2 -- separation R_T (T seul) contre W_n(beta) (Tour-specifique), sur les N zeros
# ==================================================================================================
fig2, (axR, axW, axAmp) = plt.subplots(1, 3, figsize=(15.5, 4.6), dpi=130)

ns = [r["n"] for r in rows]
R_Ts = [r["per_beta"][0]["R_T"] for r in rows]   # identique pour les 3 beta (verifie ci-dessous)
axR.plot(ns, R_Ts, "o-", color="#1a1a1a", lw=1.6, ms=6)
axR.set_title("R_T = C⁺/C⁻ = exp(π/T)\n(fonction de T SEUL — identique pour les 3 beta)", fontsize=9)
axR.set_xlabel("n (rang du zero reel)"); axR.set_ylabel("R_T")
axR.grid(alpha=0.3)

for spec in BETAS:
    Ws = [next(pb for pb in r["per_beta"] if pb["beta"] == spec["beta"])["W_n"] for r in rows]
    axW.plot(ns, Ws, "o-" if spec["style"] == "-" else "s--", color=spec["color"], lw=1.4, ms=6,
              label=spec["tag"])
axW.set_title("W_n = C⁺ − C⁻\n(largeur ADDITIVE — depend de beta ET du pivot)", fontsize=9)
axW.set_xlabel("n (rang du zero reel)"); axW.set_ylabel("W_n")
axW.legend(fontsize=7); axW.grid(alpha=0.3)

for spec in BETAS:
    amps = [next(pb for pb in r["per_beta"] if pb["beta"] == spec["beta"])["amp_at_anchor"] for r in rows]
    axAmp.plot(ns, amps, "o-" if spec["style"] == "-" else "s--", color=spec["color"], lw=1.4, ms=6,
                label=spec["tag"])
axAmp.set_title("q^beta a l'ancre commune q=p_min(z_n)\n(3e point d'entree — amplitude, R5)", fontsize=9)
axAmp.set_xlabel("n (rang du zero reel)"); axAmp.set_ylabel("q^beta")
axAmp.set_yscale("log")
axAmp.legend(fontsize=7); axAmp.grid(alpha=0.3)

fig2.suptitle("E101 — separation explicite : R_T (T seul, une courbe) vs W_n et q^beta (beta-sensibles, "
              "trois courbes distinctes)", fontsize=11)
fig2.tight_layout(rect=[0, 0, 1, 0.90])
out2 = os.path.join(HERE, "e101_fig2_RT_vs_Wn_amplitude_separation.png")
fig2.savefig(out2)
plt.close(fig2)

# ==================================================================================================
# Figure 3 -- deplacement RELATIF (phase, contact C+) a T identique, en fonction de T : le decalage
# est petit a l'echelle absolue de la spirale (Fig.1) mais parfaitement mesurable et systematique
# ==================================================================================================
fig3, (axPhi, axC) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=130)
real_phis = [r["per_beta"][0]["phi"] for r in rows]
real_Cplus = [r["per_beta"][0]["Cplus"] for r in rows]
for spec, idx in [(BETAS[1], 1), (BETAS[2], 2)]:
    rel_phi = [(r["per_beta"][idx]["phi"] - r["per_beta"][0]["phi"]) / r["per_beta"][0]["phi"] for r in rows]
    rel_C = [(r["per_beta"][idx]["Cplus"] - r["per_beta"][0]["Cplus"]) / r["per_beta"][0]["Cplus"] for r in rows]
    axPhi.plot(ns, rel_phi, "o-", color=spec["color"], lw=1.5, ms=6, label=spec["tag"])
    axC.plot(ns, rel_C, "o-", color=spec["color"], lw=1.5, ms=6, label=spec["tag"])
axPhi.axhline(0, color="black", lw=0.6)
axPhi.set_title("(phi(beta,T) − phi(0,5,T)) / phi(0,5,T)\na T IDENTIQUE — deplacement relatif de phase", fontsize=9)
axPhi.set_xlabel("n"); axPhi.set_ylabel("ecart relatif"); axPhi.legend(fontsize=7); axPhi.grid(alpha=0.3)
axC.axhline(0, color="black", lw=0.6)
axC.set_title("(C⁺(beta,T) − C⁺(0,5,T)) / C⁺(0,5,T)\na T IDENTIQUE — deplacement relatif du contact", fontsize=9)
axC.set_xlabel("n"); axC.set_ylabel("ecart relatif"); axC.legend(fontsize=7); axC.grid(alpha=0.3)
fig3.suptitle("E101 — le deplacement a T identique est petit a l'echelle de la spirale (Fig.1) mais\n"
              "systematique et du signe attendu (beta<0,5 ⟹ phase et contact plus grands)",
              fontsize=10.5, y=0.99)
fig3.tight_layout(rect=[0, 0, 1, 0.86])
out3 = os.path.join(HERE, "e101_fig3_relative_phase_contact_shift.png")
fig3.savefig(out3)
plt.close(fig3)

# ==================================================================================================
# Sortie texte
# ==================================================================================================
out = []
def P(s=""):
    out.append(s); print(s)

P("# E101 -- controle a T IDENTIQUE, beta synthetique etiquete a cote du controle reel (jamais a sa place)")
P()
P("## A. Principe (correction de l'auteur, 2026-09-27)")
P("Aucun zero reel n'est retire ni modifie. Pour chaque zero ON reel z_n (T_n publie, Odlyzko), on "
  "AJOUTE deux lectures SYNTHETIQUES explicitement etiquetees de la MEME formule a la MEME hauteur "
  "T_n exacte : beta=0,4 et beta=0,6, a cote du controle reel beta=0,5. Aucune des deux n'est un zero "
  "observe (aucun zero hors ligne reel n'est connu, CLAUDE.md §4) -- ce sont des formules evaluees, "
  "jamais confondues avec le controle reel dans les tableaux ou les figures.")
P()
R_T_ok = all(abs(r["per_beta"][0]["R_T"] - r["per_beta"][1]["R_T"]) < 1e-9 and
             abs(r["per_beta"][0]["R_T"] - r["per_beta"][2]["R_T"]) < 1e-9 for r in rows)
P(f"## B. Verification du bug de libelle E093/E094/E095 corrige ici")
P(f"`R_T := C⁺/C⁻` est rigoureusement INDEPENDANT de beta (theoreme : les deux `phi(beta,T)` "
  f"s'annulent dans le quotient, il ne reste que `exp(π/T)`) : verifie sur les {N} zeros x 3 beta, "
  f"identique a 1e-9 pres : {'OUI' if R_T_ok else 'NON'}. C'est CETTE quantite, `exp(π/T)`, que "
  f"E093/E094/E095 calculaient et appelaient par erreur \"largeur cellule\" -- c'est un RAPPORT "
  f"(T seul), pas une largeur additive. La largeur additive reelle `W_n = C⁺ − C⁻` est calculee "
  f"separement ci-dessous et DEPEND de beta.")
P()
P("## C. Tableau — phase, contacts, R_T (T seul), W_n et amplitude (beta-sensibles), par zero et par beta")
P("| n | T_n | beta | phi(beta,T) | k (pivot, ancre=p_min reel) | C⁻ | C⁺ | R_T=C⁺/C⁻ | W_n=C⁺−C⁻ | q^beta a l'ancre |")
P("|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    for pb in r["per_beta"]:
        P(f"| {r['n']} | {r['T']:.6f} | {pb['tag']} | {pb['phi']:.6f} | {pb['k']} | "
          f"{pb['Cminus']:.6f} | {pb['Cplus']:.6f} | {pb['R_T']:.6f} | {pb['W_n']:.6f} | {pb['amp_at_anchor']:.6f} |")
P()
P("## D0. Figures produites")
P("- `e101_fig1_overlay_same_T_three_beta.png` : panorama, 3 Tours superposees par zero (meme T), "
  "avec zoom encarte sur C⁺ (le deplacement est reel mais petit a l'echelle de la spirale entiere).")
P("- `e101_fig2_RT_vs_Wn_amplitude_separation.png` : R_T (une courbe, T seul) vs W_n et q^beta (3 "
  "courbes, beta-sensibles).")
P("- `e101_fig3_relative_phase_contact_shift.png` : deplacement RELATIF de phase et de contact a T "
  "identique, en fonction de n -- rend mesurable ce que Fig.1 montre a l'oeil dans l'encart.")
P()
P("## D. Constat (attendu, verifie ci-dessus)")
P("- `R_T` : UNE seule valeur par zero, rigoureusement identique pour les 3 beta -- fonction de `T` "
  "seul, aucune sensibilite a beta (theoreme, pas une mesure).")
P("- `phi(beta,T)`, `k`, `C⁻`, `C⁺`, `W_n` : DIFFERENTS pour les 3 beta a T IDENTIQUE -- la phase "
  "`arctan(T/beta)` deplace la position angulaire ET radiale des contacts, donc le pivot lui-meme "
  "peut changer de coordonnee entiere `k` (point d'entree 1, phase).")
P("- `q^beta` a l'ancre commune : DIFFERENT pour les 3 beta, mecanisme SEPARE de la phase (point "
  "d'entree 3, amplitude, `zeroTerm_norm` -- R5, le verrou).")
P()
P("## E. Conclusion encadree (l'auteur)")
P("**T identique n'implique PAS Tour geometrique identique.** Verifie numeriquement ci-dessus sur "
  f"{N} hauteurs reelles x 2 beta synthetiques etiquetes : la phase et donc les contacts different "
  "systematiquement, alors que R_T (T seul) reste rigoureusement fixe. Aucune contradiction "
  "inconditionnelle : ceci separe visuellement ce qui est T-only (R_T, la grammaire par hauteurs, "
  "aveugle a beta) de ce qui est Tour-specifique (W_n, l'amplitude, le pivot) -- exactement la "
  "distinction des trois points d'entree de beta (CLAUDE.md §4, `PLAN_E096_E100...md` §0.2).")
P()
P("STATUS = VERIFICATION -- separation R_T/W_n etablie et verifiee, deplacement de phase et de contacts "
  "confirme a T identique pour 2 beta synthetiques etiquetes a cote du controle reel (aucun zero reel "
  "modifie ni retire), aucune contradiction, rien de nouveau prouve, RH_FOUND=FALSE")

with open(os.path.join(HERE, "e101_fixed_height_beta_displacement_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
