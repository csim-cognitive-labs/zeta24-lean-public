#!/usr/bin/env python3
"""
E103 -- decomposition g_n = 6*a_n + r_n de l'ecart entre premiers consecutifs (p > 3), et recherche
de patterns/familles/transitions specifiques dans le SIGNAL DE MAGNITUDE a_n, a l'echelle de
2 000 000 (calcul direct, sieve, aucun zero implique -- pure arithmetique des premiers, meme
discipline que la verification directe de CLAUDE.md §4 "calcul direct sur les vrais premiers,
sans dependre d'aucun script historique").

Origine (correction de l'auteur, meme jour que E101/E102, verbatim) :
    "Au lieu de tracer seulement g_n mod 6, tracer simultanement g_n = p_{n+1}-p_n et sa
    decomposition g_n = 6*a_n + r_n, r_n in {0,2,4}. On aurait alors deux signaux : r_n (la
    grammaire rigide E102) et a_n = (g_n - r_n)/6 qui contient precisement la magnitude que le
    graphique actuel elimine. E102 demontre que r_n est trop rigide pour detecter quoi que ce
    soit ; l'information non triviale restante des ecarts se trouve donc necessairement dans a_n,
    dans ses sequences et dans son association aux transitions 0/2/4. [...] C'est precisement
    cette partie que le prochain graphique devrait remettre au-dessus du strip modulo 6."

Recherche demandee en meme temps (verbatim) : "retrouve les 2 millions de premiers qui ont servis
dans l'identification de la grammaire primale dans l'historique du projet. Valide aussi ceci et
tiens en compte." Recherche effectuee (grep exhaustif de `research/`, `validation/p4_autoresearch_
prime/`, `src/p4_prime_emergence/`, `formalization/rh_gap_criterion/`, `docs/`, `scripts/` pour
"2000000"/"2_000_000"/"2e6"/toute mention francaise ou anglaise de deux millions de premiers) :
AUCUN artefact stocke (CSV/JSON/script) a l'echelle de 2 000 000 de premiers n'existe dans
l'historique du projet. Les echelles reellement trouvees sont : E44/E49/E50 (15 vrais zeros,
echantillon minuscule) ; campagnes P4 "massive_prime_gap_pattern_factory" (recensements de
patterns jusqu'a N=50000, PAS un sieve de premiers jusqu'a 2 000 000) ; et la verification directe
la plus large deja documentee, CLAUDE.md §4 (2026-09-27) : premiers jusqu'a 200 000 (17 981
transitions, 10 671 non nulles). Aucune trace de "2 millions de premiers" n'a ete retrouvee --
rapporte honnetement plutot que fabrique (memoire "use rigidities, don't just declare"). Ce script
NE REJOUE donc rien : il PRODUIT, pour la premiere fois dans ce depot, un calcul direct et
FRAIS a l'echelle de 2 000 000, dix fois au-dela de la verification CLAUDE.md la plus large connue,
et l'etiquette comme tel (jamais comme la reconstruction d'un artefact historique introuvable).

Ce que ce script etablit (rien de plus) :
1. `GoodMod6` (`p % 6 in {1,5}`) : verifie sans exception sur tous les premiers p>3 jusqu'a
   2 000 000 (extension x10 de la verification CLAUDE.md a 200 000).
2. `gapClass6_alternates` (transitions non nulles 2,4,2,4,...) : verifie sans exception sur la
   meme plage (extension x10, meme conclusion : rigide, aveugle a beta, R1 MORTE -- E102).
3. NOUVEAU (jamais fait dans ce depot) : le signal de magnitude a_n = (g_n - r_n)/6, sa
   distribution, sa croissance avec le rang (compatible avec la conjecture de Cramer,
   g_n = O((log p_n)^2), jamais prouvee, jamais utilisee ici comme hypothese -- observation
   numerique seulement), et son association statistique aux 7 types de transition non-auto-
   exclue (0->0, 0->2, 0->4, 2->0, 2->4, 4->0, 4->2 -- 2->2 et 4->4 sont IMPOSSIBLES par
   `gapClass6_alternates`, verifie ici comme comptage nul, pas suppose).
4. Les "patterns nommes" classiques (jumeaux g=2, cousins g=4, sexy g=6, ...) sont exactement les
   tranches a_n in {0,1,2,...} de cette meme grammaire -- tabule explicitement, pas une nouvelle
   notion.

Aucun zero, aucun beta, aucune Tour dans ce script : c'est une couche PUREMENT arithmetique sur
les premiers eux-memes (comme E102 §D le dit deja de la couche r_n) -- confirmee ici NE PAS changer
de statut en ajoutant a_n : a_n est aussi une fonction du rang seul (des premiers eux-memes), donc
tout aussi aveugle a beta que r_n. Ce que ce script apporte n'est PAS un nouveau canal beta-visible
(celui-la reste R5, `zeroTerm_norm`, E101) -- c'est la confirmation que la rigidite mod 6 (r_n) est
une PROJECTION tres contrainte d'un signal sous-jacent (a_n) qui, lui, fluctue fortement et croit
sans bornes connues (Cramer, ouvert) -- utile pour comprendre POURQUOI r_n seul ne peut rien
detecter (R1 MORTE), pas pour ouvrir une nouvelle route de contradiction OFF.

Statut : NOUVELLE experience, aucune reexecution d'E075-E102, aucun script existant importe.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
N_MAX = 2_000_000

def sieve_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i*i::i] = False
    return np.nonzero(s)[0]

PR = sieve_upto(N_MAX)
PR3 = PR[PR > 3]          # premiers p > 3 seulement (precondition `prime_goodMod6`)
print(f"premiers <= {N_MAX} : {len(PR)} au total, {len(PR3)} avec p>3")

# -- Grammar/Mod6Rigidity.lean, recopie litteralement (E102) --------------------------------------
def good_mod6(n):  return n % 6 == 1 or n % 6 == 5
def state6(n):     return n % 6 == 1

# -- A. Rigidite r_n : extension x10 de CLAUDE.md §4 (200000 -> 2000000) --------------------------
all_good = bool(np.all((PR3 % 6 == 1) | (PR3 % 6 == 5)))

gaps = np.diff(PR3)                 # g_n = p_{n+1} - p_n, n = 1 .. len(PR3)-1
r_n  = gaps % 6                     # classe d'ecart (E102 gapClass6, forme additive)
a_n  = (gaps - r_n) // 6            # NOUVEAU : magnitude retiree par le graphique r_n seul

classes_ok = bool(np.all((r_n == 0) | (r_n == 2) | (r_n == 4)))
recompose_ok = bool(np.all(6 * a_n + r_n == gaps))

nz_mask = r_n != 0
nz = r_n[nz_mask]
alt_ok = bool(np.all(nz[:-1] != nz[1:])) if len(nz) > 1 else True
n_22 = int(np.sum((nz[:-1] == 2) & (nz[1:] == 2))) if len(nz) > 1 else 0
n_44 = int(np.sum((nz[:-1] == 4) & (nz[1:] == 4))) if len(nz) > 1 else 0

# -- B. Signal de magnitude a_n : distribution, croissance, patterns nommes -----------------------
mean_a, max_a = float(np.mean(a_n)), int(np.max(a_n))
argmax_idx = int(np.argmax(a_n))
argmax_pair = (int(PR3[argmax_idx]), int(PR3[argmax_idx + 1]))

# croissance : max_{k<=n} a_k comme fonction de n (log(p_n) pour comparaison a Cramer, jamais suppose)
running_max_a = np.maximum.accumulate(a_n)
checkpoints = sorted(set(min(c, len(a_n)) for c in (1000, 10000, 100000, 1000000, len(a_n))))
growth_rows = []
for c in checkpoints:
    p_here = int(PR3[c])
    growth_rows.append((c, p_here, int(running_max_a[c - 1]), float(math.log(p_here))))

# patterns nommes = tranches (r_n, a_n) a petite magnitude
named = {
    "jumeaux (g=2)": (2, 0),
    "cousins (g=4)": (4, 0),
    "sexy (g=6)": (0, 1),
    "g=8 (r=2,a=1)": (2, 1),
    "g=10 (r=4,a=1)": (4, 1),
    "g=12 (r=0,a=2)": (0, 2),
}
named_counts = {}
for label, (r, a) in named.items():
    named_counts[label] = int(np.sum((r_n == r) & (a_n == a)))

# -- C. Association a_n <-> type de transition (0->0,0->2,0->4,2->0,2->4,4->0,4->2) --------------
trans_types = [(0, 0), (0, 2), (0, 4), (2, 0), (2, 4), (4, 0), (4, 2), (2, 2), (4, 4)]
trans_stats = {}
r_prev, r_next = r_n[:-1], r_n[1:]
a_on_gap = a_n[1:]   # magnitude du second ecart de la transition (r_prev -> r_next)
for (u, v) in trans_types:
    mask = (r_prev == u) & (r_next == v)
    cnt = int(np.sum(mask))
    mean_a_t = float(np.mean(a_on_gap[mask])) if cnt > 0 else float("nan")
    trans_stats[(u, v)] = (cnt, mean_a_t)

# -- D. Familles : runs consecutifs de meme r_n (classe "maintenue"), a_n moyen par run ------------
run_lengths, run_r, run_mean_a = [], [], []
i = 0
while i < len(r_n):
    j = i
    while j + 1 < len(r_n) and r_n[j + 1] == r_n[i]:
        j += 1
    run_lengths.append(j - i + 1)
    run_r.append(int(r_n[i]))
    run_mean_a.append(float(np.mean(a_n[i:j + 1])))
    i = j + 1
run_lengths = np.array(run_lengths); run_mean_a = np.array(run_mean_a); run_r = np.array(run_r)
corr_len_mag = float(np.corrcoef(run_lengths, run_mean_a)[0, 1]) if len(run_lengths) > 2 else float("nan")

out = []
def P(s=""):
    out.append(s); print(s)

P("# E103 -- decomposition g_n = 6*a_n + r_n : la magnitude a_n derriere la grammaire rigide r_n "
  f"(premiers p>3 jusqu'a {N_MAX:,}, calcul direct, aucun zero, aucun beta)")
P()
P("## A. Recherche du dataset historique \"2 millions de premiers\" (demande explicite de l'auteur)")
P("Grep exhaustif de `research/`, `validation/p4_autoresearch_prime/`, `src/p4_prime_emergence/`, "
  "`formalization/rh_gap_criterion/`, `docs/`, `scripts/` pour toute mention (FR/EN, chiffree ou "
  "textuelle) d'un sieve/dataset de 2 000 000 de premiers : **aucun artefact trouve**. Les echelles "
  "reellement presentes dans l'historique : E44/E49/E50 (15 vrais zeros ON, echantillon minuscule, "
  "aucun sieve de premiers a grande echelle) ; campagnes P4 \"massive_prime_gap_pattern_factory\" "
  "(recensements de PATTERNS jusqu'a N=50000 lignes, pas un sieve de premiers jusqu'a 2 000 000) ; "
  "la verification directe la plus large deja documentee, CLAUDE.md §4 (2026-09-27), premiers "
  "jusqu'a 200 000 (17 981 transitions, 10 671 non nulles). Rapporte honnetement : rien n'est "
  "fabrique a la place d'un artefact introuvable. Ce script produit une verification FRAICHE, dix "
  "fois plus large (2 000 000), jamais une reconstruction d'un historique inexistant.")
P()
P("## B. Rigidite r_n, extension x10 de CLAUDE.md §4 (200 000 -> 2 000 000)")
P(f"- premiers <= {N_MAX:,} : {len(PR):,} au total, {len(PR3):,} avec p>3 (precondition "
  f"`prime_goodMod6`)")
P(f"- `GoodMod6` (p%6 in {{1,5}}) sans exception : {'OUI' if all_good else 'NON'}")
P(f"- classe d'ecart r_n toujours dans {{0,2,4}} : {'OUI' if classes_ok else 'NON'}")
P(f"- recomposition g_n = 6*a_n + r_n exacte sur tous les ecarts : {'OUI' if recompose_ok else 'NON'}")
P(f"- transitions non nulles ({len(nz):,} au total) : alternance stricte 2,4,2,4,... "
  f"{'OUI' if alt_ok else 'NON'} -- occurrences 2->2 : {n_22}, occurrences 4->4 : {n_44} "
  f"(attendu : 0 dans les deux cas, `gapClass6_alternates`)")
P()
P("## C. NOUVEAU -- le signal de magnitude a_n que le strip mod 6 elimine")
P(f"- a_n moyen : {mean_a:.4f} ; a_n max observe : {max_a} (ecart g_n = {6*max_a + int(r_n[argmax_idx])}"
  f" entre p_n={argmax_pair[0]} et p_{{n+1}}={argmax_pair[1]})")
P()
P("Croissance du maximum courant de a_n avec le rang (observation numerique seulement -- direction "
  "compatible avec la conjecture de Cramer g_n = O((log p_n)^2), JAMAIS supposee ni utilisee comme "
  "premisse) :")
P()
P("| rang n (ecarts examines) | p_n a ce rang | max_{k<=n} a_k | log(p_n) |")
P("|---:|---:|---:|---:|")
for c, p_here, m, logp in growth_rows:
    P(f"| {c:,} | {p_here:,} | {m} | {logp:.3f} |")
P()
P("## D. Patterns nommes classiques = tranches (r_n, a_n) a petite magnitude, pas une notion nouvelle")
P("| pattern nomme | (r_n, a_n) | ecart g_n correspondant | occurrences <= 2 000 000 |")
P("|---|---|---:|---:|")
for label, (r, a) in named.items():
    g = 6 * a + r
    P(f"| {label} | ({r},{a}) | {g} | {named_counts[label]:,} |")
P()
P("## E. Association a_n <-> type de transition r_prev -> r_next")
P("Les transitions 2->2 et 4->4 sont IMPOSSIBLES (`gapClass6_alternates`, verifie section B) : "
  "seuls 7 types existent reellement, verifie ci-dessous (comptage nul sur les deux exclus, pas "
  "suppose).")
P()
P("| transition r_prev -> r_next | occurrences | a_n moyen sur cette transition |")
P("|---|---:|---:|")
for (u, v) in trans_types:
    cnt, m = trans_stats[(u, v)]
    P(f"| {u} -> {v} | {cnt:,} | {'—' if cnt == 0 else f'{m:.4f}'} |")
mean_to0 = np.mean([trans_stats[(2, 0)][1], trans_stats[(4, 0)][1], trans_stats[(0, 0)][1]])
mean_to24 = np.mean([trans_stats[(0, 2)][1], trans_stats[(0, 4)][1], trans_stats[(2, 4)][1],
                      trans_stats[(4, 2)][1]])
P()
P(f"Observation numerique (asymetrie reelle, jamais un theoreme) : les transitions ARRIVANT sur "
  f"r_next=0 (0->0, 2->0, 4->0) portent un a_n moyen ({mean_to0:.4f}) sensiblement plus grand que "
  f"les transitions arrivant sur r_next in {{2,4}} ({mean_to24:.4f}) -- un ecart multiple de 6 "
  f"\"maintenu\" (r=0) est en moyenne plus grand qu'un ecart qui change effectivement d'etat mod 6. "
  f"Ceci reste une observation statistique sur cette plage (2 000 000), pas une loi demontree, et "
  f"ne fait entrer aucun beta (§G).")
P()
P("## F. Familles (runs de r_n constant) : la longueur du run est-elle liee a la magnitude a_n ?")
P(f"- {len(run_lengths):,} runs au total ; longueur moyenne : {float(np.mean(run_lengths)):.4f} ; "
  f"longueur max : {int(np.max(run_lengths))}")
P(f"- correlation (Pearson) entre longueur du run et a_n moyen SUR ce run : {corr_len_mag:.4f}")
P(f"- interpretation honnete : {'aucune association forte detectee (|r|<0.2)' if abs(corr_len_mag) < 0.2 else 'association faible a moderee detectee -- observation numerique, aucun theoreme'}"
  f" -- ceci reste une observation statistique sur les 2 000 000 premiers, PAS un theoreme, PAS "
  f"une nouvelle route de contradiction OFF (aucun beta n'entre dans a_n non plus, voir §G).")
P()
P("## G. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)")
P("`a_n` est, exactement comme `r_n` (E102 §D), une fonction du RANG SEUL -- donc de la suite fixe "
  "des premiers -- aucun `beta` n'entre dans son calcul. Ajouter ce signal ne cree donc PAS un "
  "nouveau canal beta-visible : le seul canal ou beta entre reellement reste l'amplitude du terme "
  "explicite (R5, `zeroTerm_norm`, illustre par E101). Ce que ce script etablit : la rigidite mod 6 "
  "(r_n, E102) est une PROJECTION tres contrainte (3 valeurs possibles, alternance forcee) d'un "
  "signal sous-jacent (a_n) qui fluctue fortement et croit sans borne connue -- c'est PRECISEMENT "
  "pourquoi r_n seul ne peut jamais detecter un rang OFF (R1 MORTE, E102) : la grammaire rigide ne "
  "voit qu'une projection quasi-constante d'un signal riche mais lui-meme aveugle a beta.")
P()
all_ok = all_good and classes_ok and recompose_ok and alt_ok and n_22 == 0 and n_44 == 0
P(f"STATUS = VERIFICATION -- rigidite r_n confirmee jusqu'a 2 000 000 (extension x10 de CLAUDE.md "
  f"§4) : {'TOUTES CONFORMES' if all_ok else 'ECHEC (voir tableau)'} ; signal de magnitude a_n "
  f"caracterise (distribution, croissance, patterns nommes, association aux transitions, familles) "
  f"pour la premiere fois dans ce depot ; aucun artefact historique \"2 millions de premiers\" "
  f"retrouve (rapporte, pas fabrique) ; aucune contradiction, aucun beta observe, RH_FOUND=FALSE")

with open(os.path.join(HERE, "e103_prime_gap_magnitude_decomposition_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ==================================================================================================
# Figure 1 -- fenetre zoomee : strip r_n (mod 6) EN BAS, magnitude a_n EN HAUT (demande explicite :
# "remettre au-dessus du strip modulo 6")
# ==================================================================================================
WIN = 220
fig1, (axA, axB) = plt.subplots(2, 1, figsize=(16, 6.4), dpi=130, sharex=True,
                                 gridspec_kw=dict(height_ratios=[2.3, 1]))
xs = np.arange(1, WIN + 1)
axA.bar(xs, a_n[:WIN], color="#d35400", width=0.9)
axA.set_ylabel("a_n = (g_n - r_n)/6")
axA.set_title("E103 — magnitude a_n (fluctue fortement, non bornee) au-dessus de la grammaire rigide "
              "r_n (3 valeurs, alternance forcee) — 220 premiers ecarts (p>3)", fontsize=10.5)

colors = {0: "#7f7f7f", 2: "#1f77b4", 4: "#0b7d2b"}
for i, v in enumerate(r_n[:WIN]):
    axB.bar(i + 1, 1, color=colors[int(v)], width=1.0)
axB.set_yticks([]); axB.set_xlim(0.5, WIN + 0.5)
axB.set_xlabel("rang n (ecart p_{n+1}-p_n, p>3)")
axB.set_ylabel("r_n")
from matplotlib.patches import Patch
axB.legend(handles=[Patch(color=colors[0], label="r=0"), Patch(color=colors[2], label="r=2"),
                     Patch(color=colors[4], label="r=4")], loc="upper right", fontsize=8, ncol=3)
fig1.tight_layout()
fig1.savefig(os.path.join(HERE, "e103_fig1_magnitude_over_mod6_strip.png"))
plt.close(fig1)

# ==================================================================================================
# Figure 2 -- histogramme de a_n (echelle log), plage complete 2 000 000, patterns nommes annotes
# ==================================================================================================
fig2, ax = plt.subplots(figsize=(9.5, 5.5), dpi=130)
maxbin = min(max_a, 60)
ax.hist(a_n, bins=np.arange(-0.5, maxbin + 1.5, 1), color="#2c3e50", edgecolor="white", linewidth=0.3)
ax.set_yscale("log")
ax.set_xlabel("a_n"); ax.set_ylabel("occurrences (echelle log)")
ax.set_title(f"E103 — distribution de a_n sur les {len(a_n):,} ecarts (p<={N_MAX:,})\n"
             f"fluctuation forte contre les 3 seules valeurs possibles de r_n", fontsize=10)
for label, (r, a) in named.items():
    if a <= maxbin:
        ax.axvline(a, color="#c0392b", lw=0.6, ls="--", alpha=0.5)
fig2.tight_layout()
fig2.savefig(os.path.join(HERE, "e103_fig2_magnitude_histogram_log.png"))
plt.close(fig2)

# ==================================================================================================
# Figure 3 -- a_n moyen par type de transition (7 types reels, 2 exclus par l'alternance)
# ==================================================================================================
fig3, ax3 = plt.subplots(figsize=(9, 5.3), dpi=130)
real_types = [(u, v) for (u, v) in trans_types if trans_stats[(u, v)][0] > 0]
labels3 = [f"{u}→{v}" for (u, v) in real_types]
means3 = [trans_stats[(u, v)][1] for (u, v) in real_types]
counts3 = [trans_stats[(u, v)][0] for (u, v) in real_types]
bars = ax3.bar(labels3, means3, color="#8e44ad")
ax3.set_ylabel("a_n moyen sur cette transition")
ax3.set_title("E103 — a_n moyen par type de transition r_prev→r_next (2→2, 4→4 : 0 occurrence, "
              "alternance confirmee)", fontsize=10.5)
for b, c in zip(bars, counts3):
    ax3.text(b.get_x() + b.get_width() / 2, b.get_height(), f"n={c:,}", ha="center", va="bottom",
              fontsize=7)
fig3.tight_layout()
fig3.savefig(os.path.join(HERE, "e103_fig3_mean_magnitude_by_transition.png"))
plt.close(fig3)

# ==================================================================================================
# Figure 4 -- croissance du maximum courant de a_n avec log(p_n) (observation, pas un theoreme)
# ==================================================================================================
fig4, ax4 = plt.subplots(figsize=(9, 5.5), dpi=130)
sample_idx = np.unique(np.linspace(1, len(a_n), 4000).astype(int) - 1)
logp_sample = np.log(PR3[sample_idx + 1].astype(float))
ax4.plot(logp_sample, running_max_a[sample_idx], color="#c0392b", lw=1.2)
ax4.set_xlabel("log(p_n)"); ax4.set_ylabel("max_{k<=n} a_k")
ax4.set_title("E103 — croissance du maximum courant de a_n vs log(p_n)\nobservation numerique seule "
              "-- direction compatible avec Cramer (g_n=O(log(p_n)^2)), jamais supposee", fontsize=9.5)
fig4.tight_layout()
fig4.savefig(os.path.join(HERE, "e103_fig4_running_max_magnitude_growth.png"))
plt.close(fig4)

print("OK")
