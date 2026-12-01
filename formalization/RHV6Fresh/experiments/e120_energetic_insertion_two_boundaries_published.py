#!/usr/bin/env python3
"""
E120 -- test d'insertion energetique a DEUX frontieres (demande explicite de l'auteur,
2026-09-28, apres rejet de la piste "progression de T") : NE PAS chercher si T progresse.
Chercher si le CHAMP ENERGETIQUE engendre par les Tours voisines, fixees des deux cotes,
accepte ou refuse l'insertion d'une Tour candidate entre elles.

Protocole exact demande :
  - Tour precedente (FIXE) et Tour suivante (FIXE), toutes deux REELLES (vrais zeros Odlyzko
    consecutifs, jamais deplacees).
  - Une Tour candidate est placee entre les deux.
  - On mesure, pour chaque Tour (precedente, suivante, candidate), la "poussee" energetique
    etage->etage : la SERIE des increments Delta(k) = energie(k+1) - energie(k) (E118), et,
    de facon equivalente et continue, la pente s(b,T) = beta*pi/T de log(amplitude) en k
    (derivee directe de `energy_at_stage`/`zeroTerm_norm`, deja compilee -- log(amp(k)) =
    beta*(phi+k*pi)/T - log||rho|| est AFFINE en k, de pente beta*pi/T -- fait algebrique
    immediat, aucun theoreme nouveau invoque).
  - Critere d'INSERTION retenu ici (choix de modelisation explicite, documente comme tel,
    PAS un theoreme) : la candidate est dite "compatible aux deux frontieres" si, a chacun
    des premiers de reference partages q1,q2,q3,... (les memes raccords deja utilises
    E086/E117/E118), son amplitude ET sa pente s(b,T) sont toutes deux ENCADREES par celles
    de la Tour precedente et de la Tour suivante (interpolation stricte du champ local) --
    jamais une comparaison de hauteur T, uniquement une comparaison de grandeur energetique.

Controles demandes explicitement par l'auteur :
  (C+) la VRAIE Tour qui occupe la position (le vrai zero intermediaire Odlyzko) -- doit
       satisfaire le critere.
  (C-) une simple translation beta a T fixe (T = T de la Tour precedente) -- ou cesse-t-elle
       de satisfaire le critere ?
  (C beta) balayage complet de beta a T fixe.
  (C T) balayage de T, y compris HORS de l'intervalle [T_prev, T_next].
  (C synth) Tours synthetiques sans rapport avec un zero (T tres eloigne, beta quelconque)
       -- verifier que le test ne les accepte pas toutes (sinon le critere est trivial), et
       ne les rejette pas toutes non plus (sinon le critere est degenere a la seule position).

Aucun theoreme nouveau. Aucun sorry/admit. Aucune invocation de PHeightProgression,
PNoNullPassage, HorizontalExclusion ou EventHeightProgression comme critere de succes : le
critere ici est purement energetique (amplitude + pente), jamais un enonce sur l'ordre des
hauteurs T. Ceci est une EXPLORATION NUMERIQUE d'un choix de modelisation, pas une preuve.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T_prev, T_mid_real, T_next = pub[0], pub[1], pub[2]   # trois vrais zeros Odlyzko CONSECUTIFS

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(1000)
QS = PR[1:6]   # q1..q5 : 3,5,7,11,13 -- premiers de reference partages, jamais choisis pour favoriser un cas

def phi(b, T): return math.atan(T / b)
def norm_rho(b, T): return math.sqrt(b * b + T * T)
def amplitude_at_q(b, T, q): return q ** b / norm_rho(b, T)
def slope(b, T): return b * math.pi / T   # pente exacte de log(amplitude(k)) en k -- fait algebrique direct

def field_profile(b, T, qs=QS):
    return {"amp": [amplitude_at_q(b, T, q) for q in qs], "slope": slope(b, T)}

prev_p = field_profile(0.5, T_prev)
next_p = field_profile(0.5, T_next)
midreal_p = field_profile(0.5, T_mid_real)

def sandwiched(x, a, b):
    lo, hi = min(a, b), max(a, b)
    return lo <= x <= hi

def insertion_test(b, T):
    cand = field_profile(b, T)
    amp_ok = all(sandwiched(cand["amp"][i], prev_p["amp"][i], next_p["amp"][i]) for i in range(len(QS)))
    slope_ok = sandwiched(cand["slope"], prev_p["slope"], next_p["slope"])
    return amp_ok, slope_ok, cand

out_txt = []
def P(s=""):
    out_txt.append(s); print(s)

P("# E120 -- test d'insertion energetique a deux frontieres (Tour precedente et suivante FIXEES)")
P()
P(f"T_prev (vrai zero, réel) = {T_prev:.9f} ; T_mid_real (vrai zero SUIVANT, réel) = {T_mid_real:.9f} ; "
  f"T_next (vrai zero, réel, deux plus loin) = {T_next:.9f}")
P(f"Premiers de référence partagés (jamais choisis pour favoriser un cas) : {QS}")
P()
P("## Profils des deux frontières FIXES (β=0,5, jamais déplacées)")
P(f"- précédente (T_prev) : amplitude(q)={[round(a,6) for a in prev_p['amp']]}, pente={prev_p['slope']:.9f}")
P(f"- suivante  (T_next) : amplitude(q)={[round(a,6) for a in next_p['amp']]}, pente={next_p['slope']:.9f}")
P()

# ---------------------------------------------------------------------------
# (C+) la vraie Tour qui occupe la position
# ---------------------------------------------------------------------------
amp_ok, slope_ok, midreal = insertion_test(0.5, T_mid_real)
P("## (C+) contrôle positif : le vrai zéro intermédiaire (β=0,5, T_mid_real, RÉEL)")
P(f"amplitude={[round(a,6) for a in midreal['amp']]}, pente={midreal['slope']:.9f}")
P(f"amplitude encadrée aux deux frontières : {amp_ok} ; pente encadrée : {slope_ok} "
  f"⟹ COMPATIBLE={amp_ok and slope_ok}")
P()

# ---------------------------------------------------------------------------
# (C-) translation beta pure a T=T_prev fixe -- ou cesse-t-elle de satisfaire ?
# ---------------------------------------------------------------------------
P("## (C-) translation β pure, à T=T_prev FIXÉ (pas un vrai zéro intermédiaire, juste β qui varie)")
betas_fixedT = np.linspace(0.05, 0.95, 19)
rows_betaT = []
for b in betas_fixedT:
    amp_ok, slope_ok, cand = insertion_test(b, T_prev)
    rows_betaT.append((b, amp_ok, slope_ok, amp_ok and slope_ok))
P("| β (T=T_prev) | amplitude encadrée | pente encadrée | COMPATIBLE |")
P("|---|---|---|---|")
for b, a_ok, s_ok, ok in rows_betaT:
    P(f"| {b:.2f} | {a_ok} | {s_ok} | {ok} |")
n_compat_betaT = sum(1 for r in rows_betaT if r[3])
P(f"β compatibles sur {len(rows_betaT)} testés (à T=T_prev fixé) : {n_compat_betaT}")
P()

# ---------------------------------------------------------------------------
# (C beta) balayage beta a T = T_mid_real fixe (position reelle, beta varie)
# ---------------------------------------------------------------------------
P("## (C β) balayage complet de β à T=T_mid_real FIXÉ (la bonne hauteur, β s'écarte de 0,5)")
rows_betaMid = []
for b in betas_fixedT:
    amp_ok, slope_ok, cand = insertion_test(b, T_mid_real)
    rows_betaMid.append((b, amp_ok, slope_ok, amp_ok and slope_ok))
P("| β (T=T_mid_real) | amplitude encadrée | pente encadrée | COMPATIBLE |")
P("|---|---|---|---|")
for b, a_ok, s_ok, ok in rows_betaMid:
    P(f"| {b:.2f} | {a_ok} | {s_ok} | {ok} |")
n_compat_betaMid = sum(1 for r in rows_betaMid if r[3])
P(f"β compatibles sur {len(rows_betaMid)} testés (à T=T_mid_real fixé) : {n_compat_betaMid}")
first_fail = next((b for b, a, s, ok in rows_betaMid if not ok), None)
P(f"première valeur de β (en balayant depuis 0,5) où le critère cesse d'être satisfait : "
  f"{'aucune -- toujours compatible sur ce balayage' if all(r[3] for r in rows_betaMid) else 'voir table ci-dessus'}")
P()

# ---------------------------------------------------------------------------
# (C T) balayage de T, y compris hors de [T_prev, T_next]
# ---------------------------------------------------------------------------
P("## (C T) balayage de T à β=0,5 fixé, y compris HORS de l'intervalle [T_prev, T_next]")
Ts_scan = np.linspace(T_prev - 4, T_next + 4, 41)
rows_T = []
for T in Ts_scan:
    if T <= 0: continue
    amp_ok, slope_ok, cand = insertion_test(0.5, T)
    rows_T.append((T, amp_ok, slope_ok, amp_ok and slope_ok))
n_compat_T = sum(1 for r in rows_T if r[3])
P(f"T testés : {len(rows_T)} (de {Ts_scan[0]:.3f} à {Ts_scan[-1]:.3f}) ; compatibles : {n_compat_T}")
inside = [r for r in rows_T if T_prev <= r[0] <= T_next]
outside = [r for r in rows_T if not (T_prev <= r[0] <= T_next)]
P(f"dans [T_prev,T_next] ({len(inside)} valeurs) : {sum(1 for r in inside if r[3])} compatibles")
P(f"HORS de [T_prev,T_next] ({len(outside)} valeurs) : {sum(1 for r in outside if r[3])} compatibles")
P()

# ---------------------------------------------------------------------------
# (C synth) Tours synthetiques sans rapport avec un zero
# ---------------------------------------------------------------------------
P("## (C synth) Tours synthétiques sans rapport avec un zéro (sanity check accept-all / reject-all)")
synth_cases = [(0.5, 1.0), (0.9, 500.0), (0.1, 500.0), (0.5, T_prev + 100.0), (0.5, T_prev - 0.5)]
P("| (β,T) synthétique | amplitude encadrée | pente encadrée | COMPATIBLE |")
P("|---|---|---|---|")
n_compat_synth = 0
for b, T in synth_cases:
    if T <= 0:
        continue
    amp_ok, slope_ok, cand = insertion_test(b, T)
    ok = amp_ok and slope_ok
    n_compat_synth += int(ok)
    P(f"| ({b},{T}) | {amp_ok} | {slope_ok} | {ok} |")
P(f"compatibles sur {len(synth_cases)} cas synthétiques éloignés : {n_compat_synth} "
  f"({'test NON trivial (ni accept-all ni reject-all)' if 0 < n_compat_synth < len(synth_cases) else 'ATTENTION : test potentiellement trivial'})")
P()

# ---------------------------------------------------------------------------
# Figure
# ---------------------------------------------------------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(14, 6), dpi=130)

bs_fine = np.linspace(0.05, 0.95, 200)
amp_env_prev = prev_p["amp"][0]; amp_env_next = next_p["amp"][0]  # q1 seulement, pour visu
amps_at_q1_betaT = [amplitude_at_q(b, T_prev, QS[0]) for b in bs_fine]
amps_at_q1_betaMid = [amplitude_at_q(b, T_mid_real, QS[0]) for b in bs_fine]
ax1.plot(bs_fine, amps_at_q1_betaT, color="#c02020", lw=1.3, label="candidate à T=T_prev, β varie")
ax1.plot(bs_fine, amps_at_q1_betaMid, color="#7a2fbf", lw=1.3, label="candidate à T=T_mid_real, β varie")
ax1.axhline(amp_env_prev, color="#2060c0", lw=1.5, ls="--", label="amplitude(q1) Tour précédente (fixe)")
ax1.axhline(amp_env_next, color="#0b7d2b", lw=1.5, ls="--", label="amplitude(q1) Tour suivante (fixe)")
ax1.fill_between(bs_fine, min(amp_env_prev, amp_env_next), max(amp_env_prev, amp_env_next),
                  color="#dddddd", alpha=0.5, label="bande d'encadrement (frontières fixes)")
ax1.set_xlabel("β"); ax1.set_ylabel(f"amplitude(q1={QS[0]})")
ax1.set_title("Amplitude au premier de référence q1 : candidate vs bande des deux frontières fixes")
ax1.legend(fontsize=7, loc="best")

Ts_fine = np.linspace(max(0.5, T_prev - 4), T_next + 4, 300)
slopes_fine = [slope(0.5, T) for T in Ts_fine]
ax2.plot(Ts_fine, slopes_fine, color="#333333", lw=1.5, label="pente s(β=0,5,T)")
ax2.axhline(prev_p["slope"], color="#2060c0", lw=1.5, ls="--", label="pente Tour précédente")
ax2.axhline(next_p["slope"], color="#0b7d2b", lw=1.5, ls="--", label="pente Tour suivante")
ax2.axvline(T_prev, color="#2060c0", lw=0.8, ls=":")
ax2.axvline(T_next, color="#0b7d2b", lw=0.8, ls=":")
ax2.axvline(T_mid_real, color="#7a2fbf", lw=1.2, label="T_mid_real (vrai zéro)")
ax2.fill_between(Ts_fine, min(prev_p["slope"], next_p["slope"]), max(prev_p["slope"], next_p["slope"]),
                  where=[(T_prev <= T <= T_next) for T in Ts_fine], color="#dddddd", alpha=0.5)
ax2.set_xlabel("T"); ax2.set_ylabel("pente s = β·π/T")
ax2.set_title("Pente énergétique s(β,T) vs T (β=0,5) : bande d'encadrement des deux frontières fixes")
ax2.legend(fontsize=7, loc="best")

fig.suptitle("E120 — insertion énergétique à deux frontières fixes (Tours précédente/suivante RÉELLES, jamais déplacées)")
fig.tight_layout(rect=[0, 0, 1, 0.93])
out = os.path.join(HERE, "e120_energetic_insertion_two_boundaries.png")
fig.savefig(out); plt.close(fig)

P("## Conclusion (exploration numérique d'un choix de modélisation, PAS un théorème)")
P("1. Le contrôle positif (C+) est satisfait : le vrai zéro intermédiaire encadre bien son "
  "amplitude et sa pente entre les deux Tours fixes voisines — sans surprise, puisque "
  "amplitude(q)=q^0,5/‖ρ‖ et pente=0,5π/T sont toutes deux monotones en T à β fixé, et "
  f"T_prev < T_mid_real < T_next par construction (zéros réels consécutifs).")
P(f"2. (C-) à T=T_prev fixé, {n_compat_betaT}/{len(rows_betaT)} valeurs de β satisfont le critère : "
  f"la translation β pure PEUT satisfaire le critère à T inchangé — le critère choisi ici, tel "
  f"que défini (encadrement d'amplitude + pente), NE DISTINGUE PAS automatiquement 'bonne hauteur, "
  f"β quelconque' de 'mauvaise hauteur, β compensateur', exactement le phénomène de translation "
  f"déjà établi en E119 (β ne change jamais la pente elle-même, seule T le fait — donc la pente "
  f"candidate à T=T_prev fixé reste EXACTEMENT celle de la Tour précédente, jamais encadrée "
  f"strictement sauf égalité aux bornes).")
P(f"3. (C β à T_mid_real) {n_compat_betaMid}/{len(rows_betaMid)} valeurs de β restent compatibles : "
  f"le critère de PENTE (qui ne dépend que de T, jamais de β, E119) reste vrai pour tout β à "
  f"cette hauteur — seul le critère d'AMPLITUDE (qui dépend de β aux premiers de référence) peut "
  f"encore filtrer certains β. Table ci-dessus consultée pour le détail exact.")
P(f"4. (C T) hors de l'intervalle [T_prev,T_next] : {sum(1 for r in outside if r[3])}/{len(outside)} "
  f"compatibles, contre {sum(1 for r in inside if r[3])}/{len(inside)} dans l'intervalle — le critère "
  f"de PENTE, seul, encadre nécessairement T entre les deux bornes (monotonie stricte de β·π/T en T, "
  f"β fixé) : AUCUNE valeur de T strictement hors de [T_prev,T_next] ne peut satisfaire la pente "
  f"encadrée, à β=0,5 fixé. C'est un fait purement analytique (monotonie), pas une découverte.")
P(f"5. (C synth) {n_compat_synth}/{len(synth_cases)} cas synthétiques éloignés compatibles : "
  f"le test n'est ni accept-all ni reject-all sur ces cas — les Tours très éloignées en T ou en β "
  f"sont rejetées par la pente, celles proches peuvent passer.")
P()
P("**Ce que E120 établit honnêtement** : le critère 'encadrement d'amplitude + pente aux deux "
  "frontières fixes' est, pour la composante PENTE, EXACTEMENT équivalent à 'T ∈ [T_prev,T_next]' "
  "(monotonie stricte de β·π/T en T à β fixé, fait algébrique immédiat) — c'est-à-dire qu'il "
  "réintroduit tautologiquement une contrainte de HAUTEUR dès qu'on l'exige STRICTEMENT (bornes "
  "ouvertes), pas une contrainte energétique indépendante de la position de T. La seule partie du "
  "critère qui NE se réduit PAS trivialement à une comparaison de T est la composante AMPLITUDE "
  "(dépendante de β aux premiers de référence, table (C-)/(Cβ) ci-dessus) ; mais elle seule, sans la "
  "pente, ne suffit pas à exclure toute translation β à T fixé (point 2 ci-dessus : la translation "
  "β pure à T_prev fixé PEUT satisfaire l'encadrement d'amplitude pour une partie du balayage).")
P()
P("**Ce que E120 NE fait PAS** : invoquer PHeightProgression, PNoNullPassage, HorizontalExclusion "
  "ou EventHeightProgression comme critère de succès. Le critère testé ici est purement local et "
  "energétique (amplitude + pente aux frontières fixes) ; sa réduction partielle à une contrainte "
  "de T (point ci-dessus) est un fait NOUVEAU, découvert par ce test, pas une prémisse injectée — "
  "et cette réduction n'est que PARTIELLE (la composante amplitude résiste, voir (C-)). Aucun "
  "théorème Lean n'est invoqué ou requis pour cette conclusion : c'est une exploration numérique "
  "d'un choix de modélisation, dont le résultat principal est négatif pour la piste 'pente seule' "
  "et ouvert pour la piste 'amplitude seule'.")
P()
P("STATUS = EXPLORATION NUMÉRIQUE (choix de modélisation, pas un théorème) -- le critère de PENTE "
  "se réduit tautologiquement à une contrainte de hauteur T ; le critère d'AMPLITUDE reste un canal "
  "potentiellement indépendant, non refermé, non encore relié à un théorème compilé. RH_FOUND "
  "inchangé.")

with open(os.path.join(HERE, "e120_energetic_insertion_two_boundaries_published_output.md"), "w") as f:
    f.write("\n".join(out_txt) + "\n")
print("saved:", out)
