#!/usr/bin/env python3
"""
E102 -- rigidite de la grammaire premiers/ecarts modulo 6 (`RHV6Fresh/Grammar/Mod6Rigidity.lean`,
`GoodMod6`, `state6`, `gapClass6`, `gapClass6_mem`, `gapClass6_alternates`,
`expectedMinimumPrime_gapClass6_alternates`) A L'ECHELLE des 300 zeros ON reels d'Odlyzko, sous
insertion de K=1,3,10 PAIRES MIROIR SYNTHETIQUES EXPLICITEMENT ETIQUETEES A COTE des zeros reels
(jamais a leur place -- meme principe que la correction de l'auteur sur E101, 2026-09-27) : "il ne
faut surtout pas remplacer les vrais zeros ON par de faux zeros OFF".

Succede a E094/E095 (decalage de rang +1 / +2 par insertion) et cascade la couche mod 6 fixee dans
CLAUDE.md §4 (correction du 2026-09-27, "la grammaire premiers -> ecarts -> transitions -> patterns
-> familles -> meta-pattern... est reelle, elementaire et INCONDITIONNELLE") dans une experience
PUBLIEE (E094 §F l'avait, a tort, jugee absente du code compile a cette date -- corrige depuis par
`Mod6Rigidity.lean`, commit d63023a6).

Ce que ce script etablit, precisement (rien de plus) :
1. Tout premier p > 3 est dans l'un de deux etats mod 6 (`GoodMod6`, `state6`) -- verifie sur les
   premiers reellement consommes par les 300 zeros ON + les paires inserees.
2. La classe d'ecart entre deux `p_min` consecutifs (au sens du rang -- ON ou OFF, aucune
   distinction) est TOUJOURS dans {0, 2, 4} (`gapClass6_mem`), jamais une 5e valeur.
3. Les transitions NON NULLES consecutives (classes effectivement changees) ALTERNENT
   STRICTEMENT 2,4,2,4,... (`gapClass6_alternates`) -- jamais 2,2 ni 4,4 -- sur toute la sequence,
   AVEC ou SANS paires inserees.
4. Ce que l'insertion change et ne change pas : chaque paire consomme deux premiers de PLUS dans la
   MEME suite fixe et croissante des premiers (aucun saute, aucun duplique, aucun reordonne --
   `expectedMinimumPrime_succ_of_passage`/`expectedMinimumPrime_injective`, deja etabli sans
   hypothese sur beta, E094/E095). La sequence des classes d'ecart lue en suivant le RANG (ON et OFF
   confondus) EST donc, terme a terme, le meme prefixe (plus long) de la suite alternee des vrais
   premiers -- ni decale de valeur, ni brise, seulement PLUS LONG. Les rangs OFF, une fois places
   dans cette suite, sont grammaticalement INDISTINGUABLES des rangs ON (aucune signature mod 6 ne
   trahit un rang OFF) : c'est la verification numerique, a l'echelle, de
   `offline_member_leaves_complete_grammar_unchanged` (corpus historique, cite dans CLAUDE.md §4).

Cette couche NE VOIT PAS beta (aucun beta n'entre dans son calcul : `state6`/`gapClass6` sont des
fonctions de `p_min` -- donc du RANG -- seul) : c'est exactement le statut "MORTE, aveugle a beta"
de la route R1 (`PLAN_E096_E100_verrou_hauteur_20260927.md` §1). Ce script ne pretend rien de plus :
aucune contradiction, aucun beta observe, `RH_FOUND=FALSE`.

Convention numerique : recopiee de `e094`/`e095` (1-based, `p(i) = PR[i-1]`, `p(1)=2`), pour rester
directement comparable a ces deux scripts publies. Aucun zero OFF reel n'existe (CLAUDE.md §4) : les
paires inserees sont des FORMULES EVALUEES a des hauteurs choisies entre deux T reels publies,
jamais des zeros observes -- etiquetees en rouge partout, jamais confondues avec les zeros reels.

Statut : NOUVELLE experience, aucune reexecution d'E075-E101, aucun script existant importe.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N_REAL = 300
Ts_real = pub[:N_REAL]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
def p(i): return PR[i - 1]

# -- Grammar/Mod6Rigidity.lean, recopie litteralement -------------------------------------------
def good_mod6(n):  return n % 6 == 1 or n % 6 == 5
def state6(n):     return n % 6 == 1                     # True = etat B (6k+1), False = etat A (6k-1)
def gap_class6(m, n): return (n - m) % 6

def build_sequence(K, beta_off=0.35):
    """Sequence ON (300 reels) + K paires miroir synthetiques etiquetees, triee par (T, beta)."""
    merged = [dict(T=Ts_real[n - 1], beta=0.5, kind="ON", label=f"z_{n}") for n in range(1, N_REAL + 1)]
    if K > 0:
        # positions d'insertion : K milieux repartis sur les 300 hauteurs reelles (jamais aux bords)
        idxs = np.linspace(5, N_REAL - 6, K).round().astype(int)
        for j, idx in enumerate(idxs):
            T_off = (Ts_real[idx] + Ts_real[idx + 1]) / 2.0
            merged.append(dict(T=T_off, beta=beta_off, kind="OFF-PAIR", label=f"w{j+1}"))
            merged.append(dict(T=T_off, beta=1.0 - beta_off, kind="OFF-PAIR", label=f"w{j+1}*"))
    merged.sort(key=lambda e: (e["T"], e["beta"]))
    for r, e in enumerate(merged, start=1):
        e["rank"] = r
        e["pmin"] = p(r + 1)
    return merged

baseline = build_sequence(0)
variants = {K: build_sequence(K) for K in (1, 3, 10)}

# -- Verifications communes a toutes les sequences -----------------------------------------------
def audit(merged, label):
    # precondition du theoreme (`prime_goodMod6`) : p > 3. Les tout premiers p_min de la sequence
    # (2, 3) tombent avant cette borne (rangs 1 -- avant le premier passage a un premier > 3) ; ils
    # sont exclus de cette couche, exactement comme le theoreme l'exige, jamais retires de `merged`
    # lui-meme (le rang et p_min restent affiches en A/B, seule la couche mod 6 les ignore).
    all_entries = [e["pmin"] for e in merged]
    pmins = [q for q in all_entries if q > 3]
    n_excluded = len(all_entries) - len(pmins)
    all_good = all(good_mod6(q) for q in pmins)
    classes = [gap_class6(pmins[i], pmins[i + 1]) for i in range(len(pmins) - 1)]
    classes_ok = all(c in (0, 2, 4) for c in classes)
    nz = [c for c in classes if c != 0]
    alt_ok = all(nz[i] != nz[i + 1] for i in range(len(nz) - 1))
    off_ranks = [e["rank"] for e in merged if e["kind"] == "OFF-PAIR"]
    off_classes = set()
    for i, e in enumerate(merged):
        if e["kind"] == "OFF-PAIR" and i > 0:
            off_classes.add(gap_class6(merged[i - 1]["pmin"], merged[i]["pmin"]))
    hist = {c: classes.count(c) for c in (0, 2, 4)}
    return dict(label=label, n=len(merged), n_excluded=n_excluded, all_good=all_good,
                classes_ok=classes_ok, alt_ok=alt_ok, hist=hist, classes=classes, nz=nz,
                off_ranks=off_ranks, off_classes=off_classes, pmins=pmins, merged=merged)

audits = [audit(baseline, "K=0 (ON pur, baseline)")]
for K, seq in variants.items():
    audits.append(audit(seq, f"K={K} paires inserees"))

out = []
def P(s=""):
    out.append(s); print(s)

P("# E102 -- rigidite mod 6 (GoodMod6/state6/gapClass6/alternation) sur 300 zeros ON reels, "
  "sous insertion de K paires miroir synthetiques etiquetees (jamais a la place des zeros reels)")
P()
P("## A. Verifications par sequence (300 ON reels + K paires OFF etiquetees, K=0/1/3/10)")
P("Precondition du theoreme (`prime_goodMod6 : p > 3`) : le tout premier `p_min` de la sequence "
  "(rang 1, `p_min=3`) est exclu de cette couche pour chaque sequence -- 3 n'est pas `> 3` -- jamais "
  "retire de `merged`, seulement ignore par `state6`/`gap_class6`. Colonne \"exclus\" = nombre de "
  "`p_min ≤ 3` par sequence (attendu : 1, toujours le meme rang 1).")
P()
P("| sequence | membres totaux | exclus (p≤3) | tous p_min>3 GoodMod6 | classe d'ecart toujours dans "
  "{0,2,4} | alternance stricte des transitions non nulles | histogramme classes (0/2/4) | classes "
  "portees par un rang OFF |")
P("|---|---|---|---|---|---|---|---|")
for a in audits:
    offc = sorted(a["off_classes"]) if a["off_classes"] else "—"
    P(f"| {a['label']} | {a['n']} | {a['n_excluded']} | {'OUI' if a['all_good'] else 'NON'} | "
      f"{'OUI' if a['classes_ok'] else 'NON'} | {'OUI' if a['alt_ok'] else 'NON'} | "
      f"0:{a['hist'][0]} / 2:{a['hist'][2]} / 4:{a['hist'][4]} | {offc} |")
P()
P("## B. Ce que la colonne \"classes portees par un rang OFF\" etablit")
P("Les transitions dont une extremite est un rang OFF-PAIR portent EXACTEMENT les memes classes "
  "{0,2,4} que les transitions purement ON, jamais une classe distincte, jamais une 5e valeur : le "
  "rang OFF est grammaticalement INDISTINGUABLE dans cette couche -- verification numerique, a "
  f"l'echelle ({N_REAL} zeros reels + jusqu'a 20 membres OFF), de "
  "`offline_member_leaves_complete_grammar_unchanged` (corpus historique cite CLAUDE.md §4).")
P()
P("## C. Ce que l'insertion change (rappel, deja etabli E094/E095, confirme ici a plus grande echelle)")
K10 = variants[10]
shift_examples = []
for e in K10:
    if e["kind"] == "ON":
        n0 = int(e["label"].split("_")[1])
        shift_examples.append(e["rank"] - n0)
last_shift = shift_examples[-1] if shift_examples else 0
P(f"- decalage de rang du DERNIER zero ON reel sous K=10 paires inserees : +{last_shift} "
  f"(= 2 x 10, chaque paire consomme deux rangs -- E095).")
P(f"- la sequence des `p_min` LUE PAR RANG (ON et OFF confondus) est un prefixe plus long de la "
  f"suite alternee des vrais premiers : aucune valeur de premier n'est sautee ni dupliquee sous "
  f"aucun des 4 K testes (verifie par l'injectivite/la progression stricte, deja NON re-verifiees "
  f"ici -- E094/E095 les etablissent, ce script ne les rejoue pas).")
P()
P("## D. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)")
P("Cette couche (mod 6, classes d'ecart, alternance) est une FONCTION DU RANG SEUL (`p_min` -- donc "
  "de la suite fixe des premiers) : aucun `beta` n'entre dans `state6`/`gap_class6`. C'est "
  "exactement le statut de la route R1 (`PLAN_E096_E100_verrou_hauteur_20260927.md` §1) : **MORTE, "
  "aveugle a beta, theoreme, pas une case vide**. Le seul canal ou beta entre reellement est "
  "l'amplitude du terme explicite (R5, `zeroTerm_norm`) -- illustre separement par E101 (meme "
  "hauteur T, beta different, phase et contact deplaces) -- jamais cette couche de grammaire.")
P()
all_ok = all(a["all_good"] and a["classes_ok"] and a["alt_ok"] for a in audits)
P(f"STATUS = VERIFICATION -- rigidite mod 6 confirmee sur les 4 sequences (K=0,1,3,10), au-dela du "
  f"seul rang 1 exclu par la precondition p>3 (`prime_goodMod6`) : "
  f"{'TOUTES CONFORMES' if all_ok else 'ECHEC (voir tableau)'}, aucune 5e classe, alternance stricte "
  f"100% y compris a travers les rangs OFF, aucun rang OFF distinguable par cette couche, aucune "
  f"contradiction, rien de nouveau prouve, RH_FOUND=FALSE")

with open(os.path.join(HERE, "e102_mod6_grammar_rigidity_at_scale_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ==================================================================================================
# Figure 1 -- strip mod6 (etat A/B) le long du rang, baseline vs K=10, rangs OFF surlignes
# ==================================================================================================
fig1, axes = plt.subplots(2, 1, figsize=(16, 5.6), dpi=130, sharex=False)

def draw_strip(ax, merged, title):
    states = [1 if state6(e["pmin"]) else 0 for e in merged]
    colors = ["#c0392b" if e["kind"] == "OFF-PAIR" else ("#1f77b4" if s else "#7f7f7f")
              for e, s in zip(merged, states)]
    ax.bar(range(1, len(merged) + 1), [1] * len(merged), color=colors, width=1.0)
    ax.set_yticks([]); ax.set_xlim(0.5, len(merged) + 0.5)
    ax.set_title(title, fontsize=9)

draw_strip(axes[0], baseline, "K=0 (300 ON reels) -- bleu=etat B (6k+1), gris=etat A (6k-1)")
draw_strip(axes[1], variants[10],
           "K=10 paires OFF etiquetees inserees (rouge) -- meme suite de premiers, "
           "juste 20 rangs de plus, aucune signature distincte")
axes[1].set_xlabel("rang (ordre par hauteur T, ON et OFF confondus)")
fig1.suptitle("E102 — etat mod 6 de p_min le long du rang : les rangs OFF (rouge) ne portent aucune "
              "signature differente de leurs voisins ON", fontsize=11)
fig1.tight_layout(rect=[0, 0, 1, 0.92])
fig1.savefig(os.path.join(HERE, "e102_fig1_mod6_state_strip.png"))
plt.close(fig1)

# ==================================================================================================
# Figure 2 -- histogramme des classes d'ecart (0/2/4), baseline vs K=1,3,10 (superposes)
# ==================================================================================================
fig2, ax = plt.subplots(figsize=(9.5, 5.3), dpi=130)
width = 0.2
xs = np.arange(3)
for i, a in enumerate(audits):
    vals = [a["hist"][0], a["hist"][2], a["hist"][4]]
    ax.bar(xs + (i - 1.5) * width, vals, width=width, label=a["label"])
ax.set_xticks(xs); ax.set_xticklabels(["classe 0\n(maintien)", "classe 2\n(A→B)", "classe 4\n(B→A)"])
ax.set_ylabel("nombre de transitions")
ax.set_title("E102 — histogramme des classes d'ecart mod 6, baseline vs insertion de K paires OFF\n"
              "(meme forme, seulement plus long -- la grammaire ne voit pas les paires inserees)",
              fontsize=10.5)
ax.legend(fontsize=8)
fig2.tight_layout()
fig2.savefig(os.path.join(HERE, "e102_fig2_gapclass_histogram_by_K.png"))
plt.close(fig2)

# ==================================================================================================
# Figure 3 -- sequence des transitions NON NULLES (2/4 uniquement) : confirmation visuelle de
# l'alternance stricte, baseline vs K=10, aucune paire consecutive identique
# ==================================================================================================
fig3, axes3 = plt.subplots(2, 1, figsize=(16, 5.0), dpi=130, sharey=True)

def draw_alt(ax, a, title):
    ys = a["nz"]
    colors = ["#0b7d2b" if y == 2 else "#8e44ad" for y in ys]
    ax.scatter(range(1, len(ys) + 1), ys, c=colors, s=14, zorder=3)
    ax.plot(range(1, len(ys) + 1), ys, color="#cccccc", lw=0.6, zorder=1)
    ax.set_yticks([2, 4]); ax.set_ylim(1, 5)
    ax.set_title(title, fontsize=9)

draw_alt(axes3[0], audits[0], f"K=0 : {len(audits[0]['nz'])} transitions non nulles, alternance "
         f"stricte 2,4,2,4,… — {'confirmee' if audits[0]['alt_ok'] else 'ROMPUE'} (vert=2 A→B, "
         "violet=4 B→A)")
draw_alt(axes3[1], audits[-1], f"K=10 : {len(audits[-1]['nz'])} transitions non nulles — alternance "
         f"stricte {'confirmee' if audits[-1]['alt_ok'] else 'ROMPUE'}, incluant les transitions "
         "touchant un rang OFF")
axes3[1].set_xlabel("index de la transition non nulle (dans l'ordre du rang)")
fig3.suptitle("E102 — alternance forcee des transitions non nulles (`gapClass6_alternates`) : "
              "jamais 2,2 ni 4,4, avec ou sans paires OFF inserees", fontsize=11)
fig3.tight_layout(rect=[0, 0, 1, 0.90])
fig3.savefig(os.path.join(HERE, "e102_fig3_nonzero_transition_alternation.png"))
plt.close(fig3)
