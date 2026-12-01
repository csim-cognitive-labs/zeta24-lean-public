#!/usr/bin/env python3
"""
E104 -- invariance du canal MAGNITUDE a_n (pas seulement r_n) sous insertion de paires OFF
etiquetees dans la sequence des 300 zeros ON reels d'Odlyzko (meme sequence que E101/E102).

Complement de E103 (`e103_prime_gap_magnitude_decomposition_published.py`, commit b472bc7d,
deja publie) : E103 caracterise a_n = (g_n-r_n)/6 sur les 2 000 000 premiers PURS (aucun zero,
aucune Tour). Ce script fait ce que E103 ne fait pas -- il reprend la sequence RHV6Fresh
elle-meme (300 zeros ON reels + K paires miroir synthetiques etiquetees, jamais a la place des
zeros reels, exactement E101/E102) et verifie que le canal magnitude a_n, pas seulement le canal
rigide r_n deja verifie par E102, est INVARIANT DE PREFIXE sous insertion -- question jamais posee
par E102 (qui ne calcule que r_n) ni par E103 (qui ne touche jamais aux zeros).

Origine (auteur, 2026-09-27, meme correction que E103) : "l'information non triviale restante des
ecarts se trouve necessairement dans a_n... c'est precisement cette partie que le prochain
graphique devrait remettre au-dessus du strip modulo 6." Applique ici a la sequence des p_min des
zeros (ON+OFF), pas aux premiers bruts.

Ce que ce script etablit (rien de plus) :
1. La sequence des p_min consecutifs, lue par RANG sur la sequence fusionnee (ON et OFF-PAIR
   confondus, triee par (T,beta)), ne fait que consommer un PREFIXE plus long de la suite fixe des
   premiers (deja etabli, E094/E095/E102 pour le rang et pour r_n seul). Verifie ici pour la PAIRE
   (a_n, r_n) simultanement : sous K=1,3,10 paires OFF inserees, le prefixe de longueur egale a
   celui de la sequence K=0 (baseline) est IDENTIQUE terme a terme, magnitude ET classe -- aucune
   transition existante n'est deplacee, modifiee ou supprimee par l'insertion.
2. Consequence : le canal magnitude, comme le canal rigide (E102), est aveugle a beta -- pour la
   MEME raison structurelle (`expectedMinimumPrime_succ_of_passage`/`_injective`), jamais reverifiee
   avant ce script pour a_n.

Portee, honnete : cette couche (r_n ET a_n, sur la sequence des zeros) reste une fonction du RANG
SEUL -- exactement le statut de R1 (MORTE, aveugle a beta, `PLAN_E096_E100_verrou_hauteur_
20260927.md` §1). Ce script ne peut, par construction, ni toucher C_lecture ni produire de
contradiction OFF/ON. Le seul canal ou beta entre reellement reste l'amplitude du terme explicite
(R5, `zeroTerm_norm`, E101).

Statut : NOUVELLE experience, aucune reexecution d'E075-E103, aucun script existant importe.
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

# -- Grammar/Mod6Rigidity.lean, recopie litteralement (E102) --------------------------------------
def good_mod6(n):  return n % 6 == 1 or n % 6 == 5
def state6(n):     return n % 6 == 1
def gap_class6(m, n): return (n - m) % 6
def decompose(m, n):
    r = gap_class6(m, n)
    a = ((n - m) - r) // 6
    return a, r

# -- meme sequence que E101/E102 -------------------------------------------------------------------
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N_REAL = 300
Ts_real = pub[:N_REAL]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR_small = primes_upto(60000)
def p(i): return PR_small[i - 1]

def build_sequence(K, beta_off=0.35):
    merged = [dict(T=Ts_real[n - 1], beta=0.5, kind="ON", label=f"z_{n}") for n in range(1, N_REAL + 1)]
    if K > 0:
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

def full_audit(merged):
    pmins = [q for q in (e["pmin"] for e in merged) if q > 3]
    pairs = [decompose(pmins[i], pmins[i + 1]) for i in range(len(pmins) - 1)]
    return dict(n=len(merged), n_excluded=len(merged) - len(pmins), pmins=pmins,
                a_seq=[x[0] for x in pairs], r_seq=[x[1] for x in pairs], merged=merged)

baseline = full_audit(build_sequence(0))
variants = {K: full_audit(build_sequence(K)) for K in (1, 3, 10)}

L = len(baseline["a_seq"])
prefix_ok = {}
first_diff = {}
for K, v in variants.items():
    a_match = v["a_seq"][:L] == baseline["a_seq"]
    r_match = v["r_seq"][:L] == baseline["r_seq"]
    prefix_ok[K] = (a_match, r_match)
    if not (a_match and r_match):
        for i in range(L):
            if v["a_seq"][i] != baseline["a_seq"][i] or v["r_seq"][i] != baseline["r_seq"][i]:
                first_diff[K] = i + 1
                break

out = []
def P(s=""):
    out.append(s); print(s)

P("# E104 -- invariance du canal magnitude a_n (et du canal rigide r_n) sous insertion de paires "
  "OFF etiquetees, sequence des 300 zeros ON reels + K paires synthetiques (E101/E102)")
P()
P("Complement de E103 (2 000 000 premiers PURS, sans zero) : ici la meme decomposition g=6a+r est "
  "verifiee sur la sequence des p_min des ZEROS eux-memes (ON+OFF confondus, meme construction que "
  "E101/E102), question que ni E102 (r_n seul) ni E103 (aucun zero) ne posent.")
P()
P("| variante | membres | exclus (p<=3) | prefixe r_n identique a K=0 | prefixe a_n identique a K=0 "
  "| premier ecart (rang, si rupture) |")
P("|---|---|---|---|---|---|")
P(f"| K=0 (reference) | {baseline['n']} | {baseline['n_excluded']} | -- | -- | -- |")
for K, v in variants.items():
    am, rm = prefix_ok[K]
    fd = first_diff.get(K, "aucun")
    P(f"| K={K} | {v['n']} | {v['n_excluded']} | {'OUI' if rm else 'NON'} | "
      f"{'OUI' if am else 'NON'} | {fd} |")
P()
all_ok = all(a and r for a, r in prefix_ok.values())
P("## Interpretation")
P("L'insertion de paires OFF etiquetees (jamais a la place des zeros reels) ne modifie NI la "
  "classe rigide r_n (deja etabli, E102) NI la magnitude a_n (nouveau, ce script) d'aucune "
  "transition prealablement existante -- elle ne fait qu'AJOUTER des transitions supplementaires "
  "au bout de la meme suite fixe des premiers, jamais en modifier, sauter ou dupliquer aucune. "
  "C'est la meme raison structurelle deja identifiee pour le rang seul "
  "(`expectedMinimumPrime_succ_of_passage`/`expectedMinimumPrime_injective`), etendue ici sans "
  "hypothese nouvelle au couple (a_n, r_n) complet.")
P()
P("## Portee et limite (aucune contradiction, ceci ne pretend rien de plus)")
P("Cette couche reste une fonction du RANG SEUL (suite fixe des premiers) : aucun beta n'y entre, "
  "sur la sequence des zeros comme sur les premiers bruts (E103). C'est le statut de R1 (MORTE, "
  "aveugle a beta). Le seul canal ou beta entre reellement demeure l'amplitude du terme explicite "
  "(R5, `zeroTerm_norm`, E101).")
P()
P(f"STATUS = VERIFICATION -- invariance de prefixe du couple (a_n, r_n) confirmee sous insertion "
  f"OFF sur la sequence des 300 zeros ON reels + K paires synthetiques (K=1,3,10) : "
  f"{'TOUTES CONFORMES' if all_ok else 'ECHEC — VOIR TABLEAU'} ; aucune contradiction, "
  f"RH_FOUND=FALSE")

with open(os.path.join(HERE, "e104_zero_sequence_magnitude_invariance_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ==================================================================================================
# Figure -- superposition des sequences a_n (K=0 vs K=10), montrant l'identite de prefixe puis
# l'allongement pur au-dela
# ==================================================================================================
fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(16, 6.2), dpi=130, sharex=True)
a0 = baseline["a_seq"]
a10 = variants[10]["a_seq"]
ax1.plot(range(1, len(a0) + 1), a0, color="black", lw=1.0, label="K=0 (baseline, 300 ON reels)")
ax1.plot(range(1, len(a10) + 1), a10, color="#c0392b", lw=0.8, ls="--",
         label="K=10 (300 ON + 20 membres OFF etiquetes)")
ax1.axvline(L, color="#999999", lw=0.8, ls=":")
ax1.set_ylabel("a_n")
ax1.legend(fontsize=8, loc="upper right")
ax1.set_title("E104 — sequence a_n : identique jusqu'au rang "
              f"{L} (ligne pointillee), puis simple allongement (K=10 continue au-dela)", fontsize=10)

diff_a = np.array(a10[:L]) - np.array(a0)
ax2.plot(range(1, L + 1), diff_a, color="#2874a6", lw=1.0)
ax2.axhline(0, color="black", lw=0.6)
ax2.set_ylabel("a_n(K=10) - a_n(K=0)")
ax2.set_xlabel("rang (indice de transition dans le prefixe commun)")
ax2.set_title("difference exacte, prefixe commun -- attendu : identiquement nul", fontsize=10)
fig.tight_layout()
fig.savefig(os.path.join(HERE, "e104_fig1_a_n_prefix_invariance_K0_vs_K10.png"))
plt.close(fig)

print("OK", all_ok)
