#!/usr/bin/env python3
"""
E095 -- insertion NON PAS d'un zero OFF isole (E094) mais d'une PAIRE FORCEE a la MEME hauteur T
(auteur, 2026-09-27, "il y a bien un regime dans la fonction zeta... qui fait que ce n'est pas
le cas, ou pas necessaire").

Fait compile invoque, prealable a toute execution (`Foundation/ZetaReflect.lean`, port zeta23,
autorite niveau 2, incontestable) :

  `zeta_reflect_zero`      : rho = beta + iT zero non trivial ==> zetaReflect(rho) = 1 - conj(rho)
                             EST AUSSI un zero non trivial.
  `zetaReflect_im`         : (zetaReflect rho).im = rho.im            -- MEME hauteur T, exactement.
  `zetaReflect_re`         : (zetaReflect rho).re = 1 - rho.re        -- beta devient 1 - beta.

Consequence, deja compilee, jamais fabriquee ici : un zero hors ligne N'EST JAMAIS UN POINT
ISOLE. Il arrive TOUJOURS accompagne, a la meme hauteur T exacte, de son image beta -> 1-beta
(le "membre miroir", `mirrorMember`, deja au coeur de toute l'architecture RHV6). E094 inserait
des OFF synthetiques ISOLES (un seul point par hauteur inseree) -- ce n'est PAS la forme que
prendrait un veritable zero hors ligne. Cette experience corrige ce point et insere des PAIRES.

Consequence directe sur la grammaire O7 (`ZeroGapGrammar.lean`) : une paire forcee (beta, T) et
(1-beta, T) a EXACTEMENT le meme T --> `rZeroPairHeightGap = 0` --> c'est tautologiquement le cas
"meme fibre" (`thm_zeroPairHeightGap_zero_iff_sameFiber`, `thm_distinctSameFiberMembers_haveNullGap`)
deja identifie comme le seul point ou `ΔT = 0` est structurellement possible, PUIS le seul point ou
`consecutivePairArithmeticChain` s'applique (hypothese hab, jamais dechargee pour ce couple --
echange precedent). Cette experience place ce couple EXACT dans une sequence de vrais zeros ON et
observe le decalage de rang qu'il produit -- deux crans a la fois, jamais un.

Ce que cette experience NE PRETEND PAS montrer : qu'aucun "regime" analytique connu (region sans
zero pres de Re(s)=1, formule de Riemann-von Mangoldt N(T), estimations de densite) n'exclut ces
paires du reste de la bande critique -- CELA reste precisement RH, ouvert, et aucun de ces resultats
classiques n'est actuellement porte dans la base compilee (Mathlib/zeta23) de ce depot. Le
"regime" reellement compile et invocable ici est UNIQUEMENT la contrainte de PAIRAGE force par la
reflexion -- rien de plus, rien de moins.

Statut : NOUVELLE experience, aucune reexecution d'E075-E094.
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

def phi(T, beta): return math.atan(T / beta)
def ray(T, beta, k): return math.exp((phi(T, beta) + k * math.pi) / T)
def coord(T, beta, q): return math.ceil((T * math.log(q) - phi(T, beta)) / math.pi) - 1

def spiral(T, beta, qmax, n=2200):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(beta, T)
    pts = np.array([q**rho / rho for q in qs])
    return pts

def contact_point(T, beta, k):
    rho = complex(beta, T)
    q = ray(T, beta, k)
    return (q ** rho) / rho

baseline = [dict(n=n, T=Ts[n - 1], pmin0=p(n + 1)) for n in range(1, N + 1)]

# -- Paire forcee : UNE seule hauteur T_off, DEUX membres (beta, T_off) et (1-beta, T_off) -------
BETA_OFF = 0.35
T_OFF = (Ts[3] + Ts[4]) / 2.0   # entre z_4 et z_5

merged = [dict(T=r["T"], beta=0.5, kind="ON", label=f"z_{r['n']}") for r in baseline]
merged.append(dict(T=T_OFF, beta=BETA_OFF, kind="OFF-PAIR", label="w"))
merged.append(dict(T=T_OFF, beta=1.0 - BETA_OFF, kind="OFF-PAIR", label="w*"))
# ordre membre-sensible O7 : hauteur d'abord, POSITION RADIALE ensuite (a hauteur egale)
merged.sort(key=lambda e: (e["T"], e["beta"]))

for r, e in enumerate(merged, start=1):
    e["rank"] = r
    e["pmin"] = p(r + 1)

# -- Verifications --------------------------------------------------------------------------
gap_between_pair = None
for i in range(len(merged) - 1):
    if merged[i]["kind"] == "OFF-PAIR" and merged[i + 1]["kind"] == "OFF-PAIR":
        gap_between_pair = merged[i + 1]["T"] - merged[i]["T"]

ranks_increment_ok = all(merged[i + 1]["rank"] == merged[i]["rank"] + 1 for i in range(len(merged) - 1))
progression_ok = sum(1 for i in range(len(merged) - 1) if merged[i]["pmin"] < merged[i + 1]["pmin"])
pmins = [e["pmin"] for e in merged]
injective_ok = len(set(pmins)) == len(pmins)

out = []
def P(s=""):
    out.append(s); print(s)

P("# E095 -- insertion d'une PAIRE MIROIR FORCEE (meme T, beta et 1-beta) dans la sequence ON reelle")
P()
P("## A. Fait compile invoque (Foundation/ZetaReflect.lean, port zeta23, niveau 2 -- incontestable)")
P("`zeta_reflect_zero` + `zetaReflect_im` (meme hauteur T) + `zetaReflect_re` (beta -> 1-beta) : "
  "un zero hors ligne n'est JAMAIS isole, il vient toujours avec son miroir A LA MEME HAUTEUR EXACTE.")
P()
P(f"## B. Paire inseree : beta={BETA_OFF} et beta*={1-BETA_OFF}, toutes deux a T={T_OFF:.6f} "
  f"(entre z_4 et z_5 reels)")
P()
P("## C. Sequence melangee triee par (T, beta) -- ordre O7 exact (`fnZeroOrderKey`)")
P("| rang | label | T | beta | p_min | ecart de hauteur vs precedent |")
P("|---|---|---|---|---|---|")
for i, e in enumerate(merged):
    gap = "—" if i == 0 else f"{e['T'] - merged[i-1]['T']:.6f}"
    P(f"| {e['rank']} | {e['label']} ({e['kind']}) | {e['T']:.6f} | {e['beta']} | {e['pmin']} | {gap} |")
P()
P(f"## D. Constat sur la paire elle-meme")
P(f"- ecart de hauteur ENTRE LES DEUX MEMBRES DE LA PAIRE : {gap_between_pair:.2e} "
  f"(nul a la precision flottante -- tautologie de construction, `zetaReflect_im`, PAS un resultat "
  f"numerique). C'est EXACTEMENT le cas \"meme fibre\" de `thm_zeroPairHeightGap_zero_iff_sameFiber` "
  f"(`ZeroGapGrammar.lean`) : ce cas n'est pas une curiosite marginale de la grammaire, c'est LA "
  f"FORME OBLIGEE de toute insertion hors ligne authentique.")
P(f"- la paire occupe deux rangs CONSECUTIFS (rang {merged[[e['kind'] for e in merged].index('OFF-PAIR')]['rank']} "
  f"et suivant) : l'ordre radial (beta d'abord le plus petit) les separe malgre l'egalite de hauteur, "
  f"conformement a `thm_zeroMemberPrecedes_iff_height_radial_lex`.")
P(f"- consequence sur le decalage (a comparer a E094, ou un OFF ISOLE decalait les zeros ON suivants "
  f"de +1) : une PAIRE force un decalage de +2 pour tous les zeros ON situes apres elle -- deux crans, "
  f"jamais un, parce que la paire occupe deux rangs entiers, jamais un seul.")
P()
P("## E. Verifications (attendues 100%, memes theoremes qu'E094, aucune restriction sur beta)")
P(f"- increment de rang exactement 1 a CHAQUE passage (y compris celui, a hauteur egale, entre les "
  f"deux membres de la paire) : {'OUI' if ranks_increment_ok else 'NON'} sur {len(merged)-1} passages.")
P(f"- progression stricte p_min : {progression_ok}/{len(merged)-1}.")
P(f"- injectivite de p_min sur toute la sequence : {'OUI' if injective_ok else 'NON'} "
  f"({len(set(pmins))}/{len(pmins)}).")
P()
P("## F. Ce que ceci change, et ce que ceci ne change pas, par rapport a E094")
P("- CHANGE : le modele. Une insertion OFF authentique n'est jamais un point isole (E094 le "
  "modelisait ainsi par simplicite, disclosed a l'epoque) -- elle est TOUJOURS cette paire a hauteur "
  "egale. Le \"regime\" reel qui restreint la forme d'une insertion hors ligne, compile et "
  "invocable des maintenant, EST cette contrainte de pairage (`zeta_reflect_zero`), pas une "
  "exclusion totale.")
P("- NE CHANGE PAS : aucune contradiction n'apparait. Le decalage de rang (+2 au lieu de +1), la "
  "progression et l'injectivite restent des consequences forcees des memes theoremes sans hypothese "
  "sur beta. La grammaire des premiers tolere aussi bien la paire que le point isole.")
P("- CE QUI RESTE OUVERT, HONNETEMENT : aucune region de la bande critique (0<beta<1, beta!=1/2) "
  "n'est exclue par un theoreme compile dans cette base pour la hauteur T_OFF choisie ou toute autre "
  "-- les regions sans zero connues en theorie analytique des nombres (pres de Re(s)=1, via "
  "de la Vallee Poussin/Vinogradov-Korobov) ne sont NI compilees ici NI suffisantes pour exclure le "
  "milieu de la bande : c'est exactement le contenu de RH, toujours ouvert. Affirmer un \"regime\" "
  "au-dela du pairage force serait fabriquer une premisse.")
P()
P("STATUS = VERIFICATION -- pairage force confirme (ecart de hauteur nul entre les deux membres, "
  "tautologie de zetaReflect_im), decalage de rang +2 (au lieu de +1 pour un isole), progression et "
  "injectivite intactes ; aucune contradiction ; aucune exclusion de la bande critique etablie "
  "au-dela du pairage")

with open(os.path.join(HERE, "e095_forced_mirror_pair_insertion_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ------------------------------------------------------------------------------------------------
def draw_mini_tower(ax, T, beta, pmin, k, kind):
    qmax = ray(T, beta, k + 1) * 1.12
    pts = spiral(T, beta, qmax)
    color = "#3060a0" if kind == "ON" else "#c0392b"
    ax.plot(pts.real, pts.imag, color=color, lw=1.0, zorder=1)
    ax.axhline(0, color="black", lw=0.5, zorder=0)
    ax.axvline(0, color="black", lw=0.35, zorder=0)
    pe = contact_point(T, beta, k)
    pl = contact_point(T, beta, k + 1)
    ax.plot([0, pe.real], [0, pe.imag], color="#0b7d2b", lw=0.9, zorder=2)
    ax.plot(pe.real, pe.imag, "s", color="#0b7d2b", ms=6, zorder=4)
    ax.plot([0, pl.real], [0, pl.imag], color="#c0392b", lw=0.9, zorder=2)
    ax.plot(pl.real, pl.imag, "^", color="#c0392b", ms=6, zorder=4)
    rho = complex(beta, T)
    p_piv = (pmin ** rho) / rho
    ax.plot(p_piv.real, p_piv.imag, "*", color="#8e44ad", ms=13, zorder=5)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values():
        sp.set_color("#c0392b" if kind == "OFF-PAIR" else "gray")
        sp.set_linewidth(2.2 if kind == "OFF-PAIR" else 0.6)
        sp.set_alpha(1.0 if kind == "OFF-PAIR" else 0.3)
    return p_piv

for e in merged:
    e["k"] = coord(e["T"], e["beta"], e["pmin"])

# largeur de panneau : ecarts reels, sauf entre la paire (T identique) -> largeur symbolique fixe
raw_deltas = [merged[i + 1]["T"] - merged[i]["T"] for i in range(len(merged) - 1)]
min_pos = min(d for d in raw_deltas if d > 1e-6)
width_ratios = [d if d > 1e-6 else min_pos * 0.35 for d in raw_deltas] + [raw_deltas[-1]]

Ntot = len(merged)
fig = plt.figure(figsize=(2.8 * Ntot, 6.2), dpi=130)
gs = gridspec.GridSpec(2, Ntot, height_ratios=[5, 1.5], width_ratios=width_ratios, hspace=0.05, wspace=0.15)

axes, pivots = [], []
for i, e in enumerate(merged):
    ax = fig.add_subplot(gs[0, i])
    piv = draw_mini_tower(ax, e["T"], e["beta"], e["pmin"], e["k"], e["kind"])
    axes.append(ax); pivots.append(piv)
    title = f"{e['label']}\nT={e['T']:.2f}, β={e['beta']}" if e["kind"] == "OFF-PAIR" else f"{e['label']}\nT={e['T']:.2f}"
    ax.set_title(title, fontsize=7.5, color=("#c0392b" if e["kind"] == "OFF-PAIR" else "black"))
    axt = fig.add_subplot(gs[1, i])
    axt.axis("off")
    axt.text(0.5, 0.5, f"rang={e['rank']}\np_min={e['pmin']}", ha="center", va="center", fontsize=7.5)

for i in range(Ntot - 1):
    con = ConnectionPatch(xyA=(pivots[i].real, pivots[i].imag), coordsA=axes[i].transData,
                           xyB=(pivots[i + 1].real, pivots[i + 1].imag), coordsB=axes[i + 1].transData,
                           color="#8e44ad", lw=1.6, zorder=10, arrowstyle="-")
    fig.add_artist(con)

fig.suptitle(
    "E095 — paire miroir FORCEE (w, w*, meme T exacte, cadre rouge) inseree dans la sequence ON : "
    "la reflexion (zeta_reflect_zero) impose ce pairage, jamais un OFF isole (E094) — decalage de "
    "rang +2 pour les zeros ON suivants, progression et injectivite intactes, aucune contradiction.",
    fontsize=9.5)
fig.tight_layout(rect=[0, 0, 1, 0.90])
outpng = os.path.join(HERE, "e095_forced_mirror_pair_insertion.png")
fig.savefig(outpng)
plt.close(fig)
