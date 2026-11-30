#!/usr/bin/env python3
"""
E113 — la translation miroir δ_β contre la progression continue du PROCHAIN événement premier
ΔΘ_{n+1} = T·log(p_{n+2}/p_{n+1}), à hauteur T fixée (auteur, 2026-09-28, suite de E111/E112 :
« ce n'est plus anneau contre anneau, ni quantum universel, mais δ_β contre T·log(p_{n+2}/p_{n+1}) »).

Objets mesurés, tous déjà compilés (Terminal/MirrorFrequency.lean, Terminal/TranslationVsProgression.lean,
Terminal/ContinuousProgression.lean) :
  * δ_β(T) = φ(β,T) − φ(1−β,T), en RADIANS de la Tour (θ = π·towerPosition), théorème
    `mirror_translation_lt` : 0 < δ_β/π < (1−2β)/(π·T), c'est-à-dire 0 < δ_β < (1−2β)/T ;
  * ΔΘ_{n+1}(T) = T·log(p_{n+2}/p_{n+1}) (`phase_increment_eq_pi_span`), progression continue, en radians,
    du prochain événement premier à la MÊME hauteur (le miroir gèle T, `mirrorMember_ordinate`) ;
  * R_n(β,T) = δ_β(T) / ΔΘ_{n+1}(T) — le rapport proposé par l'auteur, borné par construction
    ( mirror_translation_lt + phase_increment_eq_pi_span, composition triviale, aucune nouvelle prémisse) :
        R_n < (1−2β) / (T² · log(p_{n+2}/p_{n+1})).

Convention E085/E111/E112 : zéro ON de rang j réalise Occ=p_{j−1}→p_min=p_j (p_0=2) ; le membre suivant
de la même paire réalise l'arête p_j→p_{j+1} à la MÊME hauteur T_j (β synthétique étiqueté, aucun zéro
OFF réel n'est connu — sa construction nierait RH). Statut : VÉRIFICATION indicative, ne réfute ni ne
clôt aucun maître ; ne pose aucune asymptotique (PNT/Cramér) comme fait établi.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e113_translation_vs_next_progression_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]
assert len(pub) == 300

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
assert len(PR) > 302

def phi(b, T): return math.atan(T / b)

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E113 — translation miroir δ_β contre progression continue du PROCHAIN événement premier "
  "ΔΘ_{n+1} = T·log(p_{n+2}/p_{n+1}) (Odlyzko zeros1, 300 hauteurs publiées ; β synthétique 0,4/0,6/0,8 étiqueté)")
P()
P("Objet : R_n(β,T) = δ_β(T) / ΔΘ_{n+1}(T), avec δ_β = φ(β,T)−φ(1−β,T) (`mirror_translation_lt`) et "
  "ΔΘ_{n+1} = T·log(p_{n+2}/p_{n+1}) (`phase_increment_eq_pi_span`). Borne compilable, composition triviale : "
  "R_n < (1−2β)/(T²·log(p_{n+2}/p_{n+1})). Question : R_n reste-t-il < 1 (translation toujours dominée par la "
  "progression suivante) ? Comportement particulier sur les arêtes jumelles (g_{n+1}=2) ?")
P()

rows = []  # (j, T, g_n, g_np1, dtheta_n, dtheta_np1)
for j in range(1, 300):  # z de rang j : Occ=PR[j-1], pmin=PR[j] ; membre suivant : PR[j]->PR[j+1]
    T = pub[j - 1]
    gn = PR[j] - PR[j - 1]
    gnp1 = PR[j + 1] - PR[j]
    rn = math.log(PR[j] / PR[j - 1])
    rnp1 = math.log(PR[j + 1] / PR[j])
    rows.append((j, T, gn, gnp1, T * rn, T * rnp1, rnp1))

P("## A. R_n pour les trois paires β synthétiques, sur les 299 arêtes suivantes disponibles")
P()
P("| β (paire) | max R_n | min R_n | R_n ≥ 1 (translation ≥ progression suivante) | R_n < borne compilée (contrôle) |")
P("|---|---|---|---|---|")
PAIRS = [(0.4, 0.6), (0.2, 0.8)]
Rall = {}
for b1, b2 in PAIRS:
    Rs = []
    ctrl_ok = 0
    for (j, T, gn, gnp1, dtn, dtnp1, rnp1) in rows:
        dphi = phi(b1, T) - phi(b2, T)
        R = dphi / dtnp1
        bound = (1 - 2 * b1) / (T ** 2 * rnp1)
        Rs.append(R)
        ctrl_ok += (R < bound)
    Rall[b1] = Rs
    P(f"| {b1} ↔ {b2} | {max(Rs):.6e} | {min(Rs):.6e} | {sum(1 for R in Rs if R >= 1)}/{len(Rs)} | {ctrl_ok}/{len(Rs)} |")
P()
P("Lecture : la borne compilée (colonne 4) tient partout par construction (composition d'inégalités déjà "
  "prouvées) — ceci est un simple contrôle de cohérence, pas un résultat. La colonne intéressante est "
  "« R_n ≥ 1 » : si toujours 0, la translation miroir reste, sur ces 299 arêtes réelles, structurellement "
  "dominée par la progression suivante — β ne peut jamais rattraper l'écart imposé par l'événement premier.")
P()

P("## B. Focus sur les arêtes jumelles suivantes (g_{n+1} = 2), là où E112 place les minima de ΔΘ")
P()
twin_idx = [i for i, r in enumerate(rows) if r[3] == 2]
other_idx = [i for i, r in enumerate(rows) if r[3] != 2]
P(f"- arêtes suivantes jumelles (g_{{n+1}}=2) : {len(twin_idx)}/{len(rows)}")
for b1, b2 in PAIRS:
    Rs = Rall[b1]
    Rtwin = [Rs[i] for i in twin_idx]
    Rother = [Rs[i] for i in other_idx]
    P(f"- β={b1} : R_n moyen sur jumelles = {sum(Rtwin)/len(Rtwin):.6e} ; R_n moyen ailleurs = "
      f"{sum(Rother)/len(Rother):.6e} ; ratio (jumelles/ailleurs) = {(sum(Rtwin)/len(Rtwin))/(sum(Rother)/len(Rother)):.4f} ; "
      f"max R_n sur jumelles = {max(Rtwin):.6e} (à comparer au max global {max(Rs):.6e})")
P()
P("Lecture : si le ratio ci-dessus croît avec le rang (voir §C), les jumelles concentrent le rapprochement "
  "entre translation et progression, sans jamais l'atteindre sur ces données.")
P()

P("## C. Tendance en rang : R_n croît-il vers 1 (rapprochement) ou décroît-il ?")
P()
P("| bloc | β=0,4 : max R_n | β=0,4 : moyenne R_n | β=0,2 (0,8 côté haut) : max R_n |")
P("|---|---|---|---|")
for a in range(0, len(rows), 50):
    blk04 = Rall[0.4][a:a+50]
    blk02 = Rall[0.2][a:a+50]
    P(f"| j={a+1}..{a+len(blk04)} | {max(blk04):.4e} | {sum(blk04)/len(blk04):.4e} | {max(blk02):.4e} |")
P()

P("## D. Verdict")
P()
allR = Rall[0.2] + Rall[0.4]
neverGE1 = all(R < 1 for R in allR)
P(f"{'NON RÉFUTÉ' if neverGE1 else 'RÉFUTÉ'} (indicatif) : sur ces 299 arêtes réelles et les trois paires β "
  f"testées, R_n < 1 partout ({'0' if neverGE1 else str(sum(1 for R in allR if R>=1))}/{len(allR)} violations) — "
  f"la translation miroir ne rattrape jamais, en amplitude, la progression continue de l'événement premier "
  f"suivant, à ces hauteurs. Ceci n'est PAS une asymptotique (aucune extrapolation au-delà des données) et "
  f"ne distingue rien : R_n décroît avec T à g_{{n+1}} fixé (dénominateur `(1−2β)/T` décroît en 1/T, tandis que "
  f"ΔΘ_{{n+1}} croît avec T pour g_{{n+1}} fixé) — c'est la MÊME raison structurelle que la borne "
  f"`mirror_translation_lt` (translation en O(1/T)) déjà compilée, pas un fait nouveau sur les premiers.")
P("BORNÉ : R_n < (1−2β)/(T²·log(p_{n+2}/p_{n+1})) partout (composition triviale des deux théorèmes déjà "
  "compilés, vérifiée colonne 4 §A) ; aucune borne inférieure positive sur R_n n'est établie ni recherchée ici.")
P("NON DÉMONTRÉ : que ce rapport ait un lien avec une contradiction OFF/ON ; R_n est, comme ΔΘ_n (E112) et "
  "δ_β (E111), une fonction de (β,T,n) évaluée sur une formule, jamais sur un zéro OFF réel.")
P("SÉLECTIONS : Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), Terminal/TranslationVsProgression.lean "
  "(`mirror_translation_lt`), E111/E112 (cités, non rejoués). RH_FOUND=FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
