#!/usr/bin/env python3
"""
E094 -- insertion de zeros OFF synthetiques dans la sequence de zeros ON reelle, et lecture du
decalage des pointeurs p_min (auteur, 2026-09-27, "refais E93 dans une suite de zeros sur la ligne
et insere d'autres zeros offline puis verifies ce qui se passe... quels premiers ils volent aux
vrais zeros et quelles consequences de rupture de rythme").

Recherche prealable (grammaire compilee, avant execution) :
- `ZeroGapGrammar.lean` (RHV3Lean, O7) : l'ordre des membres est `PZeroMemberPrecedes`, lexicographique
  (hauteur T d'abord, position radiale ensuite) -- AUCUNE dependance a beta ni a ON/OFF dans l'ordre
  lui-meme. La consecutivite (`PZeroMembersConsecutive`) est purement positionnelle : "rien ne
  s'interpose entre les deux dans cet ordre".
- `PrimeGapGrammar.lean` (RHV3Lean, O6) : l'histoire premiere (`fnPrimeAtRank`) est une suite FIXE,
  qui ne depend d'aucun zero -- "l'ecart ne depend que du rang, jamais du zero qui vient le lire".
- `Grammar/ExpectedMinimum.lean` (RHV6Fresh) : `eventIndex_succ_of_passage` et
  `expectedMinimumPrime_succ_of_passage` sont prouves pour TOUT `TZeroPassage` (deux membres
  reellement consecutifs dans cet ordre), SANS hypothese sur beta -- "sans aucune hypothese sur β...
  pour n'importe quel passage réel, ON comme OFF".
- Le mot "alternance stricte" trouve dans les trois maitres et `Tower/CanonicalOrigin.lean` designe
  le changement de signe (+/-) de la courbe q^rho/rho a CHAQUE demi-tour de rotation, PROPRIETE DE LA
  COURBE D'UN SEUL ZERO -- rien a voir avec un ordre entre zeros ou une regle d'attribution des
  premiers. Aucun "meta pattern" ni "alternance" gouvernant quels premiers sont attribues aux zeros
  n'existe nulle part dans le code compile (grep negatif sur les deux maitres + tout RHV6Fresh/RHV3Lean) :
  l'attribution des premiers est ENTIEREMENT le rang dans l'ordre par hauteur, point.

Consequence attendue, avant execution (pour eviter toute fausse decouverte a la lecture des
chiffres) : inserer un zero OFF a une hauteur T_off entre deux zeros ON reels ne fait rien d'autre
que DECALER DE 1 le rang (donc le pointeur p_min) de tous les zeros reels situes apres T_off dans
l'ordre par hauteur -- consequence directe et FORCEE de `eventIndex_succ_of_passage`
(deja compile, aucune hypothese sur beta) : chaque passage, quel que soit le type des deux membres,
avance l'index d'EXACTEMENT un cran, jamais plus, jamais moins. Le "premier vole" a un zero ON par
l'insertion d'un OFF est donc exactement celui que ce zero ON pointait AVANT insertion ; ce zero ON
recoit alors le premier suivant. Aucune "rupture de rythme" au-dela de ce decalage arithmetique
uniforme n'est attendue, et aucune n'aurait de sens a chercher : la progression stricte et
l'injectivite du pointeur sont deja prouvees SANS CONDITION SUR beta
(`expectedMinimumPrime_succ_of_passage`, `expectedMinimumPrime_injective`) -- elles ne PEUVENT pas
etre violees par une insertion, quel que soit le nombre ou la position des zeros OFF inseres.

AUCUN zero OFF reel n'est connu (son existence nierait RH) : comme dans E085/E090/E091/E092, T_off
est choisi arbitrairement entre deux hauteurs reelles publiees, beta_off est SYNTHETIQUE, disclosed
avant execution. Ceci est une evaluation de formule (rang, p_min), jamais un zero observe.

Statut : NOUVELLE experience, aucune reexecution d'E075-E093.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from matplotlib.patches import ConnectionPatch, Rectangle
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

# -- 1. Baseline : sequence ON pure (= E093), rang 1..N, pmin = p(n+1) --------------------------
baseline = [dict(n=n, T=Ts[n - 1], beta=0.5, kind="ON", pmin0=p(n + 1)) for n in range(1, N + 1)]

# -- 2. Insertion de deux zeros OFF synthetiques, disclosed ------------------------------------
# Positions choisies : entre z_3/z_4 et entre z_6/z_7 (milieux des hauteurs reelles), beta arbitraire.
off_specs = [
    dict(T=(Ts[2] + Ts[3]) / 2.0, beta=0.7, label="OFF#1"),
    dict(T=(Ts[5] + Ts[6]) / 2.0, beta=0.3, label="OFF#2"),
]

merged = [dict(T=r["T"], beta=0.5, kind="ON", label=f"z_{r['n']}") for r in baseline] + \
         [dict(T=o["T"], beta=o["beta"], kind="OFF", label=o["label"]) for o in off_specs]
merged.sort(key=lambda e: e["T"])

for r, e in enumerate(merged, start=1):
    e["rank"] = r
    e["pmin"] = p(r + 1)

# -- 3. Verifications (attendues 100%, tautologiques -- deja prouvees sans hypothese sur beta) --
ranks_increment_ok = all(merged[i + 1]["rank"] == merged[i]["rank"] + 1 for i in range(len(merged) - 1))
progression_ok = sum(1 for i in range(len(merged) - 1) if merged[i]["pmin"] < merged[i + 1]["pmin"])
pmins = [e["pmin"] for e in merged]
injective_ok = len(set(pmins)) == len(pmins)

out = []
def P(s=""):
    out.append(s); print(s)

P("# E094 -- insertion de zeros OFF synthetiques dans la sequence ON, decalage des pointeurs p_min")
P()
P("## A. Sequence ON pure (baseline, = E093), rang/p_min AVANT insertion")
P("| n | T_n | p_min(z_n) AVANT |")
P("|---|---|---|")
for r in baseline:
    P(f"| {r['n']} | {r['T']:.6f} | {r['pmin0']} |")
P()
P(f"## B. Deux zeros OFF synthetiques inseres (beta disclosed, AUCUN zero OFF reel connu) :")
for o in off_specs:
    P(f"- {o['label']} : T={o['T']:.6f} (milieu de deux hauteurs reelles), beta={o['beta']} (synthetique)")
P()
P("## C. Sequence MELANGEE (ON+OFF), triee par hauteur T -- ordre = `PZeroMemberPrecedes` (O7), "
  "rang = position dans cet ordre, p_min(rang r) = p(r+1) (meme regle, ON ou OFF, aucune distinction)")
P()
P("| rang | type | T | beta | p_min | p_min ON-avant (si ON) | decalage vs avant |")
P("|---|---|---|---|---|---|---|")
for e in merged:
    if e["kind"] == "ON":
        n0 = int(e["label"].split("_")[1])
        before = p(n0 + 1)
        shift = e["rank"] - n0
        P(f"| {e['rank']} | ON {e['label']} | {e['T']:.6f} | 0.5 | {e['pmin']} | {before} | +{shift} |")
    else:
        P(f"| {e['rank']} | **OFF {e['label']}** | {e['T']:.6f} | {e['beta']} | **{e['pmin']}** | — | — |")
P()
P("## D. Ce que chaque OFF \"vole\" (au sens precis du decalage de rang)")
for i, e in enumerate(merged):
    if e["kind"] == "OFF":
        nxt = merged[i + 1] if i + 1 < len(merged) else None
        prev_on_rank_before = e["rank"] - 1  # rang qu'aurait eu le prochain ON avant insertion de CET OFF
        P(f"- **{e['label']}** (rang {e['rank']}, p_min={e['pmin']}) prend le rang qui, avant son "
          f"insertion, aurait ete celui du zero ON suivant dans l'ordre par hauteur ; ce zero ON est "
          f"repousse d'un cran, et son p_min passe au premier SUIVANT celui qu'il aurait recu sans "
          f"cette insertion. Aucun premier n'est perdu ni duplique : {e['label']} recoit exactement le "
          f"premier que le zero ON suivant aurait recu, et ce dernier recoit celui d'apres -- une "
          f"chaine de decalage de longueur 1, jamais plus, jamais moins.")
P()
P("## E. Verifications (attendues 100% avant execution -- consequences forcees de theoremes "
  "deja compiles SANS restriction sur beta)")
P(f"- increment du rang de EXACTEMENT 1 a chaque passage de la sequence melangee, ON ou OFF sans "
  f"distinction : {'OUI' if ranks_increment_ok else 'NON'} sur les {len(merged)-1} passages "
  f"(illustration de `eventIndex_succ_of_passage`, `Grammar/ExpectedMinimum.lean:60-63`, prouve pour "
  f"TOUT `TZeroPassage`, aucune hypothese sur beta).")
P(f"- progression stricte p_min(rang r) < p_min(rang r+1) : {progression_ok}/{len(merged)-1} "
  f"(illustration de `expectedMinimumPrime_succ_of_passage`, meme fichier, meme generalite).")
P(f"- injectivite du pointeur p_min sur toute la sequence melangee (ON+OFF) : "
  f"{'OUI' if injective_ok else 'NON'} ({len(set(pmins))}/{len(pmins)} valeurs distinctes) "
  f"(illustration de `expectedMinimumPrime_injective`, meme fichier).")
P()
P("## F. Sur le \"meta pattern\" et l'\"alternance stricte\" invoques")
P("Recherche faite AVANT cette experience (grep sur `RHV6final_STRATEGIE_*.md`, tout "
  "`RHV6Fresh/RHV6Fresh/`, tout `rhv3_lean/RHV3Lean/`) : aucun \"meta pattern\" ni regle "
  "d'\"alternance stricte\" gouvernant QUELS PREMIERS sont attribues aux zeros n'existe dans le code "
  "compile ni dans les maitres. Le seul usage compile d'\"alternance stricte\" "
  "(`Tower/CanonicalOrigin.lean`, § « L'alternance de cote a chaque croisement ») designe le "
  "changement de signe (+/-) de la courbe q^rho/rho de la Tour d'UN SEUL zero a chaque demi-tour de "
  "rotation -- une propriete geometrique interne a une seule Tour, sans aucun rapport avec l'ordre "
  "entre zeros ou l'attribution des premiers. L'unique regle compilee qui gouverne reellement "
  "l'attribution des premiers a l'insertion d'un zero (ON ou OFF) est le decalage de rang de +1, "
  "deja etabli SANS CONDITION SUR beta par `eventIndex_succ_of_passage`/"
  "`expectedMinimumPrime_succ_of_passage` -- ce que cette experience illustre numeriquement ci-dessus, "
  "rien de plus.")
P()
P("STATUS = VERIFICATION -- decalage de rang +1 par insertion confirme 100% (ON et OFF sans "
  "distinction), progression et injectivite intactes sur la sequence melangee, aucune rupture, "
  "aucun \"meta pattern\" d'alternance trouve sur l'attribution des premiers, aucune contradiction, "
  "rien de nouveau prouve")

with open(os.path.join(HERE, "e094_off_zero_insertion_prime_shift_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ------------------------------------------------------------------------------------------------
# Figure : panneaux ON+OFF cote a cote, axe horizontal = T, largeur ∝ ΔT, ligne de progression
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
        sp.set_color("#c0392b" if kind == "OFF" else "gray")
        sp.set_linewidth(2.2 if kind == "OFF" else 0.6)
        sp.set_alpha(1.0 if kind == "OFF" else 0.3)
    return p_piv

for e in merged:
    e["k"] = coord(e["T"], e["beta"], e["pmin"])

deltas = [merged[i + 1]["T"] - merged[i]["T"] for i in range(len(merged) - 1)]
width_ratios = deltas + [deltas[-1]]

Ntot = len(merged)
fig = plt.figure(figsize=(3.0 * Ntot, 6.2), dpi=130)
gs = gridspec.GridSpec(2, Ntot, height_ratios=[5, 1.5], width_ratios=width_ratios, hspace=0.05, wspace=0.15)

axes, pivots = [], []
for i, e in enumerate(merged):
    ax = fig.add_subplot(gs[0, i])
    piv = draw_mini_tower(ax, e["T"], e["beta"], e["pmin"], e["k"], e["kind"])
    axes.append(ax); pivots.append(piv)
    tag = e["label"] if e["kind"] == "OFF" else f"z_{e['label'].split('_')[1]}"
    title = f"{tag} ({e['kind']})\nT={e['T']:.2f}, β={e['beta']}" if e["kind"] == "OFF" else f"{tag}\nT={e['T']:.2f}"
    ax.set_title(title, fontsize=7.5, color=("#c0392b" if e["kind"] == "OFF" else "black"))

    axt = fig.add_subplot(gs[1, i])
    axt.axis("off")
    axt.text(0.5, 0.5, f"rang={e['rank']}\np_min={e['pmin']}", ha="center", va="center", fontsize=7.5)

for i in range(Ntot - 1):
    con = ConnectionPatch(xyA=(pivots[i].real, pivots[i].imag), coordsA=axes[i].transData,
                           xyB=(pivots[i + 1].real, pivots[i + 1].imag), coordsB=axes[i + 1].transData,
                           color="#8e44ad", lw=1.6, zorder=10, arrowstyle="-")
    fig.add_artist(con)

fig.suptitle(
    "E094 — sequence ON reelle + 2 zeros OFF synthetiques inseres (cadre rouge) : meme regle de rang "
    "pour tous, decalage +1 du pointeur p_min pour chaque zero ON situe apres une insertion — "
    "progression et injectivite intactes (voir tableau), aucune rupture au-dela du decalage.",
    fontsize=10)
fig.tight_layout(rect=[0, 0, 1, 0.90])
outpng = os.path.join(HERE, "e094_off_zero_insertion_prime_shift.png")
fig.savefig(outpng)
plt.close(fig)
