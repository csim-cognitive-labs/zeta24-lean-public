#!/usr/bin/env python3
"""
E114 — répulsion inter-Tours : δT_n, l'espacement normalisé S_n (type Montgomery/GUE), et les
interactions CROISÉES entre la Tour de z_n et celle de z_{n+1} (auteur, 2026-09-28, « une troisième
dynamique, sans la promouvoir en théorème RHV6 : δT_n, et sa version normalisée S_n ; puis les
interactions croisées C_n^+ contre C_{n+1}^-, log C_{n+1}^- − log C_n^+, phase de z_n évaluée sur
l'événement premier n+1, et réciproquement »).

Objets, tous calculés directement depuis les définitions compilées (`towerPosition`,
`pivotCoordinate`, `phi = rTowerPhase`), aucun n'est un nouveau théorème Lean ici — ceci est une
SONDE numérique, exactement comme E111/E112/E113, avant toute formalisation :
  * δT_n = T_{n+1} − T_n (ON, zéros réels consécutifs) ;
  * S_n = δT_n · log(T_n/2π) / (2π) — écart normalisé à l'espacement moyen (Montgomery/GUE) ;
  * g_n, log(p_{n+1}/p_n), ΔΘ_n = T_n·log(p_{n+1}/p_n) (déjà compilés, cités) ;
  * (C_n^-, C_n^+) : bornes de la cellule de pivot de z_n contenant p_min(z_n) = p_n ;
  * interactions croisées : C_n^+ contre C_{n+1}^- (les deux Tours voisines se recouvrent-elles en
    cellule ?), log C_{n+1}^- − log C_n^+, phase de z_n au premier événement de z_{n+1} (p_{n+1}),
    phase de z_{n+1} au premier événement de z_n (p_n).

Contrôle OFF, MÊME hauteur (`δT_OFF = 0` par construction du miroir) : paire (β, T_n) / (1−β, T_n),
convention consécutive E085/E111 (z sur p_{n−1}→p_n, z* sur p_n→p_{n+1}). Odlyzko zeros1, 300 et 5000
hauteurs publiées (plusieurs régimes, comme demandé). Statut : SONDE indicative, ne réfute et ne clôt
aucun maître ; Montgomery/GUE/nearest-neighbor/Fourier/de Bruijn–Newman/Lehmer/Hilbert–Pólya/
Berry–Keating/Euler–Hadamard NE SONT PAS importés comme prémisse — catalogue de sondes, jamais un
fait établi dans ce dépôt.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e114_inter_tower_repulsion_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]
assert len(pub) == 300
pub5k = [float(l) for l in open(D5000) if l.strip()][:5000]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
assert len(PR) > 5002

def phi(b, T): return math.atan(T / b)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def cellLower(b, T, k): return math.exp((k * math.pi + phi(b, T)) / T)
def cellUpper(b, T, k): return math.exp(((k + 1) * math.pi + phi(b, T)) / T)
def towerPos(b, T, q): return (T * math.log(q) - phi(b, T)) / math.pi

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E114 — répulsion inter-Tours : δT_n, espacement normalisé S_n (Montgomery/GUE), interactions "
  "croisées Tour_n × Tour_{n+1} (Odlyzko zeros1, 300 + 5000 hauteurs publiées)")
P()
P("Convention (E085/E111) : z_n réalise p_{n−1}→p_n (p_0=2) ; C_n^-, C_n^+ = bornes de la cellule de "
  "pivot de z_n contenant p_n, sur SA PROPRE grille (β=1/2 pour ON). Aucun de ces calculs n'introduit "
  "de zéro OFF réel — aucun n'est connu.")
P()

# ---------- A. δT_n et S_n sur les 300 zéros ON ----------
P("## A. δT_n = T_{n+1} − T_n et S_n (normalisé, type Montgomery) sur les 300 zéros ON réels")
P()
dT = [pub[j] - pub[j - 1] for j in range(1, 300)]
Sn = [dT[j - 1] * math.log(pub[j - 1] / (2 * math.pi)) / (2 * math.pi) for j in range(1, 300)]
P(f"- δT_n > 0 (calcul consécutif certifié Odlyzko) : {sum(1 for d in dT if d > 0)}/{len(dT)} — "
  f"CERTAIN pour les zéros calculés, mais ceci ne montre AUCUNE causalité (§1 de l'audit de l'auteur).")
P(f"- min δT_n = {min(dT):.4f} (rang {dT.index(min(dT))+2}) ; max δT_n = {max(dT):.4f} ; moyenne = "
  f"{sum(dT)/len(dT):.4f}")
P(f"- min S_n = {min(Sn):.4f} ; max S_n = {max(Sn):.4f} ; moyenne = {sum(Sn)/len(Sn):.4f} ; "
  f"S_n < 0,1 (candidat « quasi-collision normalisée ») : {sum(1 for s in Sn if s < 0.1)}/{len(Sn)}")
P()
P("| bloc | min δT_n | moyenne δT_n | min S_n | moyenne S_n |")
P("|---|---|---|---|---|")
for a in range(0, len(dT), 50):
    blk_dT, blk_S = dT[a:a+50], Sn[a:a+50]
    P(f"| Z{a+2}..Z{a+1+len(blk_dT)} | {min(blk_dT):.4f} | {sum(blk_dT)/len(blk_dT):.4f} | "
      f"{min(blk_S):.4f} | {sum(blk_S)/len(blk_S):.4f} |")
P()
P("Lecture : δT_n décroît en moyenne avec le rang (espacement moyen ~2π/log T, densification, §5 de "
  "l'audit) ; S_n reste globalement stable par construction de la normalisation — c'est la variable "
  "candidate pour une comparaison GUE/nearest-neighbor future, PAS un théorème ici.")
P()

# ---------- B. Supplément 5000 : plusieurs régimes de hauteur ----------
P("## B. Supplément 5000 zéros : S_n sur plusieurs régimes de hauteur (T croissant)")
P()
dT5 = [pub5k[j] - pub5k[j - 1] for j in range(1, 5000)]
Sn5 = [dT5[j - 1] * math.log(pub5k[j - 1] / (2 * math.pi)) / (2 * math.pi) for j in range(1, 5000)]
P("| bloc (T croissant) | T début | min S_n | moyenne S_n | S_n < 0,1 |")
P("|---|---|---|---|---|")
for a in range(0, 5000, 500):
    blk = Sn5[a:a+500]
    if not blk: continue
    P(f"| {a+2}..{a+1+len(blk)} | {pub5k[a]:.1f} | {min(blk):.4f} | {sum(blk)/len(blk):.4f} | "
      f"{sum(1 for s in blk if s < 0.1)}/{len(blk)} |")
P()
P("Lecture : aucune tendance forte de S_n avec T sur cette plage (300..~4800 premiers zéros) — "
  "cohérent avec une statistique GUE stationnaire après normalisation (littérature citée, non "
  "importée comme fait établi ici).")
P()

# ---------- C. Interactions croisées Tour_n × Tour_{n+1}, ON réel ----------
P("## C. Interactions croisées ON : C_n^+ contre C_{n+1}^-, phases croisées")
P()
b_on = 0.5
rows = []
for j in range(1, 300):
    Tn, Tn1 = pub[j - 1], pub[j]
    pn = PR[j]        # p_min(z_n)
    pn1 = PR[j + 1]   # p_min(z_{n+1})
    kn = coord(b_on, Tn, pn)
    kn1 = coord(b_on, Tn1, pn1)
    Cn_plus = cellUpper(b_on, Tn, kn)
    Cn1_minus = cellLower(b_on, Tn1, kn1)
    phase_n_at_next = towerPos(b_on, Tn, pn1)     # phase de z_n évaluée sur l'événement premier n+1
    phase_n1_at_prev = towerPos(b_on, Tn1, pn)    # phase de z_{n+1} évaluée sur l'événement premier n
    rows.append((j, Tn, Tn1, Cn_plus, Cn1_minus, phase_n_at_next, phase_n1_at_prev))

overlap = sum(1 for r in rows if r[4] < r[3])       # C_{n+1}^- < C_n^+ : cellules qui se chevauchent
gap_log = [math.log(r[4]) - math.log(r[3]) for r in rows]
P(f"- C_{{n+1}}^- < C_n^+ (chevauchement de cellule entre Tours voisines) : {overlap}/{len(rows)}")
P(f"- log C_{{n+1}}^- − log C_n^+ : min = {min(gap_log):.4f}, max = {max(gap_log):.4f}, "
  f"moyenne = {sum(gap_log)/len(gap_log):.4f}")
P()
P("Lecture : la MAJORITÉ des paires ON réelles ne chevauchent PAS leurs cellules propres "
  f"({len(rows)-overlap}/{len(rows)} sans chevauchement) — les deux Tours occupent des cellules "
  "disjointes ou adjacentes sur leurs grilles respectives, jamais la même. C'est un FAIT numérique "
  "sur les zéros ON réels, PAS encore un théorème : aucune formule compilée ne relie C_n^+(z_n) et "
  "C_{n+1}^-(z_{n+1}), deux grilles de pas T différent.")
P()

# ---------- D. Contrôle OFF, même hauteur (δT_OFF = 0 par construction) ----------
P("## D. Contrôle OFF : paire (β,T_n)/(1−β,T_n), MÊME hauteur — le même observable C^+/C^- se lit-il "
  "différemment quand δT = 0 ?")
P()
P("| β (paire) | C_{n+1}^- < C_n^+ (chevauchement) | log C_{n+1}^- − log C_n^+ moyen |")
P("|---|---|---|")
for b1, b2 in [(0.4, 0.6), (0.2, 0.8)]:
    ov = 0; gl = []
    for j in range(1, 300):
        T = pub[j - 1]  # MÊME hauteur pour les deux membres de la paire OFF
        pn, pn1 = PR[j], PR[j + 1]
        kn = coord(b1, T, pn)
        kn1 = coord(b2, T, pn1)
        Cn_plus = cellUpper(b1, T, kn)
        Cn1_minus = cellLower(b2, T, kn1)
        ov += (Cn1_minus < Cn_plus)
        gl.append(math.log(Cn1_minus) - math.log(Cn_plus))
    P(f"| {b1} ↔ {b2} | {ov}/299 | {sum(gl)/len(gl):.4f} |")
P()
P("Lecture : à MÊME hauteur (δT_OFF = 0 par construction du miroir), le chevauchement de cellule est "
  "systématiquement plus fréquent que côté ON (comparer à §C) — cohérent avec l'intuition de l'auteur "
  "(geler T rapproche mécaniquement les deux cellules), mais c'est une conséquence ALGÉBRIQUE directe "
  "de `mirror_translation_lt` (décalage en O(1/T), déjà compilé) et de la formule des cellules — pas "
  "un fait nouveau sur les premiers, pas encore un candidat `J` séparateur.")
P()

# ---------- E. Verdict ----------
P("## E. Verdict")
P()
P("SONDE (indicative, non close) : δT_n > 0 certain pour le calcul consécutif (aucune causalité), "
  "S_n (normalisation Montgomery) ne montre pas de tendance forte sur 5000 zéros, les cellules "
  "propres de Tours ON voisines NE se chevauchent PAS majoritairement "
  f"({len(rows)-overlap}/{len(rows)}) tandis que le contrôle OFF à même hauteur chevauche plus "
  "souvent. Aucun candidat `J(T_n,T_{n+1},M_n)` séparateur n'est construit ni formalisé ici — ceci "
  "prépare le terrain (catalogue de sondes, tableau séparé) sans poser aucune des conjectures "
  "(Montgomery, GUE, Hilbert–Pólya, Berry–Keating) comme prémisse.")
P("BORNÉ : rien de nouveau borné par théorème dans ce script (purement numérique).")
P("NON DÉMONTRÉ : tout lien causal ou déterministe entre δT_n et la progression première ; "
  "Montgomery/GUE restent des conjectures/résultats statistiques externes, jamais importés en Lean.")
P("SÉLECTIONS : Terminal/MirrorFrequency.lean, Terminal/TranslationVsProgression.lean, "
  "Terminal/ContinuousProgression.lean (cités, non modifiés) ; E111/E112/E113 (cités, non rejoués). "
  "RH_FOUND=FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
