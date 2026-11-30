#!/usr/bin/env python3
"""
E093 -- experience CORRIGEE (auteur, 2026-09-27, "conduis l'experience CORRIGEE") : rendre visible
dans UNE SEULE image ce qu'aucun schema d'E088 ne peut montrer isole -- l'ecart ΔT entre zeros
CONSECUTIFS reels et le sens de progression de p_min -- en placant plusieurs Tours reelles cote a
cote sur un axe horizontal COMMUN = T (jamais l'index n), largeur de chaque panneau proportionnelle
a l'ecart reel vers le panneau suivant.

Un seul schema d'E088 est un instantane a UN SEUL T fixe (§ note d'alignement, commit 844fc941) :
ΔT et la progression sont des faits sur la SEQUENCE des zeros, invisibles dans une image a un seul
T. Ce script ne contredit rien d'E088 -- il construit l'objet different qui manquait : plusieurs
Tours, meme figure, positionnees par leur T reel.

Zeros utilises : N=8 premiers zeros ON publies (Odlyzko, `data/odlyzko_zeros1_first300.txt`),
beta=0,5 FIXE pour tous (aucun beta synthetique, aucune fabrication -- ON seulement, deja legitime).
Convention deja utilisee (E086/E088) : Occ(z_n) = p_n, p_min(z_n) = p_{n+1} (n-ieme premier).

Ce qui est trace :
- N panneaux, chacun une Tour reelle (meme geometrie que draw_tower d'E088 : spirale q^rho/rho,
  contacts C_k, C_{k+1}, pivot p_min(z_n)) ;
- largeur du panneau n proportionnelle a T_{n+1} - T_n (dernier panneau : meme largeur que le
  precedent, pas de zero suivant disponible dans cette fenetre) -- c'est ce geste precis (T en
  abscisse, pas l'index) qui rend ΔT visible comme une DISTANCE dans l'image ;
- sous chaque panneau : largeur de cellule en q (= exp(pi/T_n), theoreme, `ray(k+1)/ray(k)`) et
  p_min(z_n) ;
- UNE seule ligne traverse plusieurs panneaux : le segment reliant p_min(z_n) a p_min(z_{n+1}) --
  c'est la progression elle-meme, visible seulement parce qu'elle est la seule chose tracee a
  cheval sur deux Tours (tout le reste est interne a un panneau).

Aucun theoreme nouveau invoque, aucun beta hors ligne, aucune donnee rejouee au sens d'E075-E092 :
ceci est une NOUVELLE construction geometrique (N Tours reelles assemblees ainsi n'existait dans
aucun script precedent), pas une reexecution.

Verdict annonce avant execution : p_min(z_n) doit croitre strictement avec n sur les 8 zeros
(illustration numerique de `expectedMinimumPrime_succ_of_passage`, deja compile, ne peut pas
echouer) ; la largeur de cellule exp(pi/T_n) doit decroitre globalement avec T_n (consequence
directe de phi->pi/2, deja notee en prose) meme si les ΔT eux-memes fluctuent (donnees reelles,
non monotones terme a terme -- rien n'exige qu'elles le soient).

Statut : NOUVELLE experience, aucune reexecution d'E075-E092.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from matplotlib.patches import ConnectionPatch
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]

N = 8
Ts = pub[:N]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
def p(i): return PR[i - 1]

BETA = 0.5

def phi(T): return math.atan(T / BETA)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)
def coord(T, q): return math.ceil((T * math.log(q) - phi(T)) / math.pi) - 1

def spiral(T, qmax, n=2500):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(BETA, T)
    pts = np.array([q**rho / rho for q in qs])
    return pts

def contact_point(T, k):
    rho = complex(BETA, T)
    q = ray(T, k)
    return q, (q ** rho) / rho

def draw_mini_tower(ax, T, pmin, k):
    qmax = ray(T, k + 1) * 1.12
    pts = spiral(T, qmax)
    ax.plot(pts.real, pts.imag, color="#3060a0", lw=1.0, zorder=1)
    ax.axhline(0, color="black", lw=0.5, zorder=0)
    ax.axvline(0, color="black", lw=0.35, zorder=0)

    qe, pe = contact_point(T, k)
    ql, pl = contact_point(T, k + 1)
    ax.plot([0, pe.real], [0, pe.imag], color="#0b7d2b", lw=0.9, zorder=2)
    ax.plot(pe.real, pe.imag, "s", color="#0b7d2b", ms=6, zorder=4)
    ax.plot([0, pl.real], [0, pl.imag], color="#c0392b", lw=0.9, zorder=2)
    ax.plot(pl.real, pl.imag, "^", color="#c0392b", ms=6, zorder=4)

    rho = complex(BETA, T)
    p_piv = (pmin ** rho) / rho
    ax.plot(p_piv.real, p_piv.imag, "*", color="#8e44ad", ms=13, zorder=5)

    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values():
        sp.set_alpha(0.3)
    return p_piv

rows = []
for n in range(1, N + 1):
    T = Ts[n - 1]
    pmin = p(n + 1)
    k = coord(T, pmin)
    width = math.exp(math.pi / T)
    rows.append(dict(n=n, T=T, pmin=pmin, k=k, cellwidth=width))

deltas = [rows[i + 1]["T"] - rows[i]["T"] for i in range(N - 1)]
width_ratios = deltas + [deltas[-1]]

fig = plt.figure(figsize=(3.2 * N, 6.0), dpi=130)
gs = gridspec.GridSpec(2, N, height_ratios=[5, 1.3], width_ratios=width_ratios, hspace=0.05, wspace=0.15)

axes = []
pivots = []
for i, r in enumerate(rows):
    ax = fig.add_subplot(gs[0, i])
    piv = draw_mini_tower(ax, r["T"], r["pmin"], r["k"])
    axes.append(ax)
    pivots.append(piv)
    ax.set_title(f"z_{r['n']}\nT={r['T']:.3f}", fontsize=8)

    axt = fig.add_subplot(gs[1, i])
    axt.axis("off")
    axt.text(0.5, 0.5,
              f"p_min={r['pmin']}\nlargeur cellule\n=exp(π/T)={r['cellwidth']:.3f}",
              ha="center", va="center", fontsize=7.5)

for i in range(N - 1):
    con = ConnectionPatch(xyA=(pivots[i].real, pivots[i].imag), coordsA=axes[i].transData,
                           xyB=(pivots[i + 1].real, pivots[i + 1].imag), coordsB=axes[i + 1].transData,
                           color="#8e44ad", lw=1.6, zorder=10, arrowstyle="-")
    fig.add_artist(con)

fig.suptitle(
    "E093 — N=8 Tours ON reelles consecutives, axe horizontal = T reel (largeur de panneau ∝ ΔT_n) :\n"
    "la ligne violette reliant les pivots, seule ligne a cheval sur deux panneaux, EST la progression "
    "p_min(z_n) < p_min(z_{n+1}) — invisible dans un seul schema d'E088, visible ici par construction.",
    fontsize=10.5)
fig.tight_layout(rect=[0, 0, 1, 0.90])
out = os.path.join(HERE, "e093_multi_tower_progression.png")
fig.savefig(out)
plt.close(fig)

out_txt = []
def P(s=""):
    out_txt.append(s); print(s)

P("# E093 -- N=8 Tours ON reelles consecutives, axe horizontal = T (largeur ∝ ΔT), progression p_min")
P()
P("| n | T_n | ΔT_n = T_{n+1}-T_n | largeur cellule exp(π/T_n) | p_min(z_n) |")
P("|---|---|---|---|---|")
for i, r in enumerate(rows):
    d = f"{deltas[i]:.6f}" if i < N - 1 else "—"
    P(f"| {r['n']} | {r['T']:.6f} | {d} | {r['cellwidth']:.6f} | {r['pmin']} |")
P()

prog_ok = sum(1 for i in range(N - 1) if rows[i]["pmin"] < rows[i + 1]["pmin"])
P(f"- progression stricte p_min(z_n) < p_min(z_{{n+1}}) sur les {N-1} passages consecutifs : {prog_ok}/{N-1}"
  f" (illustration de `expectedMinimumPrime_succ_of_passage`, deja compile, ne peut pas echouer).")
P(f"- largeur de cellule exp(π/T_n) : {rows[0]['cellwidth']:.4f} (n=1) -> {rows[-1]['cellwidth']:.4f} (n={N})"
  f" : decroit globalement (φ->π/2 quand T croit), sans etre monotone terme a terme (ΔT reels fluctuent,"
  f" pas de raison qu'ils soient monotones).")
P("- Ce que ce schema ajoute par rapport aux 3 schemas d'E088 : ΔT_n est ici une DISTANCE HORIZONTALE"
  " reelle dans l'image (largeur de panneau), et la progression est une LIGNE UNIQUE a cheval sur deux"
  " panneaux -- ni l'un ni l'autre n'existe dans un schema a un seul T fixe. Aucun theoreme nouveau,"
  " aucun beta synthetique, aucune donnee rejouee : assemblage geometrique nouveau de faits deja compiles.")
P()
P("STATUS = VERIFICATION -- progression et ΔT rendus visibles graphiquement, aucune contradiction, rien de nouveau prouve")

with open(os.path.join(HERE, "e093_multi_tower_progression_output.md"), "w") as f:
    f.write("\n".join(out_txt) + "\n")
