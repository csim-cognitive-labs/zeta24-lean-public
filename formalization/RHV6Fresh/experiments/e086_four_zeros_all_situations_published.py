#!/usr/bin/env python3
"""
E086 — les quatre zéros d'un zéro hors ligne et TOUTES les situations de la seconde Tour (ordre de l'auteur,
2026-09-25 : « il n'y a pas deux zéros mais quatre » ; « crée une expérience similaire à E085 et teste toutes
les situations »).

Quatre zéros (port zeta23, compilés) : ρ = (β, T) ; ρ̄ = (β, −T) (conjugué, `analyticOrderAt_zeta_conj`) ;
1 − ρ̄ = (1 − β, T) (miroir, `zeta_reflect_zero`) ; 1 − ρ = (1 − β, −T) (réflexion fonctionnelle,
`zeta_functionalReflect_zero`, conjugué du miroir).  Deux membres de l'énumération (T > 0) : z et z*, d'index
n(z) < n(z*) ; sous consécutivité n(z*) = n(z) + 1 et Occ(z*) = p_min(z) (`progression_occurrence`).

Hauteurs : T = les 300 premiers zéros publiés Odlyzko (zeros1) ; β = 0,4 / 0,6 / 0,8 ordonnés par l'auteur
(E085).  Les couples (β, T_j) ne sont JAMAIS présentés comme des zéros : formules exactes du maître
mathématique évaluées à ces β, à la hauteur d'un zéro publié.  Substitut consécutif : Occ(Z_j) = p_{j−1},
p_min(Z_j) = p_j, p_min(Z_{j+1}) = p_{j+1} (p_0 = 2).  Statut : VÉRIFICATION indicative ; un résultat ne
réfute jamais un maître, seulement l'implémentation testée.

Formules : φ(β, T) = atan(T/β) (T signé), C_k(β, T) = exp((φ + kπ)/T) ; pour −T les rayons décroissent en k
et C_k(β, −T) = C_{−k}(β, T) (théorème `reflectedIncidence_eq`).  Règle du pivot (T > 0) :
k = ⌈(T log q − φ)/π⌉ − 1, anneau (C_k, C_{k+1}].

Situations testées à la seconde Tour (côté 1 − β, même hauteur) :
  référence de l'anneau : Occ(z) = p_{j−1} (3ac8def5, précédent) ; p_min(z) = Occ(z*) = p_j (maîtres, pivot
  commun) ; p_min(z*) = p_{j+1} (événement propre EV + 1, « OFF comme ON ») ;
  contact terminal : rayon du haut C_{k+1} (orientation montante) ; rayon du bas C_k (anneau parcouru à
  rebours par 1 − ρ) ;
  constats : V = terminal < p_min(z) ; L = Occ(z*) = p_j ≤ terminal (C_lecture) ; R₁* = p_min(z*) ≤ terminal ;
  V ∧ L (les deux constats de la collision ensemble).
  Mouvements descendants (β, −T) et (1 − β, −T) depuis leur origine : existence d'un événement d'arrêt.
"""
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
assert len(pub) == 300
OUT = os.path.join(HERE, "e086_four_zeros_all_situations_published_output.md")

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def cell(b, T, q):
    k = coord(b, T, q); return k, ray(b, T, k), ray(b, T, k + 1)

out = []
def P(s=""): out.append(s); print(s, flush=True)

P("# E086 — les quatre zéros et toutes les situations de la seconde Tour (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8)")
P()
P("Quatre zéros par hauteur : (β, T), (β, −T), (1−β, T), (1−β, −T). Deux membres de l'énumération (T > 0) : z = côté inférieur, z* = côté supérieur, Occ(z*) = p_min(z) = p_j (substitut consécutif), p_min(z*) = p_{j+1}. Formules exactes évaluées aux β ordonnés ; jamais des zéros ; aucun zéro hors ligne calculé.")
P()

P("## A. Les deux mouvements descendants (T < 0) : aucun événement d'arrêt depuis leur origine")
P()
P("| β (paire) | zéro descendant | max C₀ sur les 300 T | C₁ < 1 | anneau depuis l'origine atteignant un premier au rayon suivant | C_k(β, −T) = C_{−k}(β, T) (k = −40..40, tolérance 1e−9) |")
P("|---|---|---|---|---|---|")
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    for name, b in ((f"({b1:.1f}, −T)", b1), (f"({b2:.1f}, −T)", b2)):
        c0 = max(ray(b, -T, 0) for T in pub)
        c1lt1 = sum(ray(b, -T, 1) < 1 for T in pub)
        stop = sum(any(ray(b, -T, k + 1) >= 2 for k in range(0, 200)) for T in pub)
        ident = sum(all(abs(ray(b, -T, k) - ray(b, T, -k)) <= 1e-9 * ray(b, T, -k) for k in range(-40, 41)) for T in pub)
        P(f"| {beta} ↔ {1-beta:.1f} | {name} | {c0:.4f} | {c1lt1}/300 | {stop}/300 | {ident}/300 |")
P()
P("Le rayon d'origine d'un mouvement descendant vaut exp(φ/T) < exp(π/(2T)) < 2 dès T₁ = 14,13 ; tous ses rayons suivants sont sous 1 : la règle du pivot n'y a aucun événement d'arrêt (théorème `reflected_no_stop_event`). Ses rayons sont ceux du mouvement montant de même couple, parcourus à rebours (théorème `reflectedIncidence_eq`).")
P()

REFS = (("Occ(z) = p_{j−1} (précédent, 3ac8def5)", -1), ("p_min(z) = Occ(z*) = p_j (pivot commun, maîtres)", 0), ("p_min(z*) = p_{j+1} (événement propre EV+1)", 1))
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    P(f"## B. β = {beta} : première Tour côté {b1:.1f}, seconde Tour côté {b2:.1f} (même hauteur)")
    P()
    R1 = 0; rows = []
    for j in range(1, 301):
        T = pub[j - 1]; occ, pmin, pmin2 = PR[j - 1], PR[j], PR[j + 1]
        k1, cm1, cp1 = cell(b1, T, pmin); R1 += pmin <= cp1
        r = {}
        for _, d in REFS:
            ref = PR[j + d]
            k, cm, cp = cell(b2, T, ref)
            r[d] = dict(k=k, cm=cm, cp=cp)
        rows.append(dict(j=j, T=T, occ=occ, pmin=pmin, pmin2=pmin2, k1=k1, cp1=cp1, r=r,
                         same_prev_min=(r[-1]['k'] == r[0]['k']), same_min_next=(r[0]['k'] == r[1]['k'])))
    P(f"Première Tour (côté {b1:.1f}, pivot p_min(z) = p_j) : R₁ = p_min(z) ≤ C⁺ : {R1}/300.")
    P()
    P("### B.1 Toutes les situations de la seconde Tour (300 hauteurs)")
    P()
    P("| référence de l'anneau | contact terminal | V : terminal < p_min(z) | L : Occ(z*) ≤ terminal | R₁* : p_min(z*) ≤ terminal | V ∧ L | V ∧ L ∧ R₁* |")
    P("|---|---|---|---|---|---|---|")
    for name, d in REFS:
        for tname, key in (("rayon du haut C_{k+1}", 'cp'), ("rayon du bas C_k", 'cm')):
            V = L = R = VL = VLR = 0
            for x in rows:
                t = x['r'][d][key]
                v, l, rr = t < x['pmin'], x['pmin'] <= t, x['pmin2'] <= t
                V += v; L += l; R += rr; VL += v and l; VLR += v and l and rr
            P(f"| {name} | {tname} | {V}/300 | {L}/300 | {R}/300 | {VL}/300 | {VLR}/300 |")
    P()
    P("### B.2 Position des trois premiers dans les anneaux de la seconde Tour")
    P()
    P("| fait (300 hauteurs) | nombre |")
    P("|---|---|")
    P(f"| p_{{j−1}} et p_j dans le même anneau | {sum(x['same_prev_min'] for x in rows)}/300 |")
    P(f"| p_j et p_{{j+1}} dans le même anneau | {sum(x['same_min_next'] for x in rows)}/300 |")
    P(f"| V (rayon du haut, référence p_{{j−1}}) faux ⇔ p_{{j−1}} et p_j dans le même anneau | {sum((not (x['r'][-1]['cp'] < x['pmin'])) == x['same_prev_min'] for x in rows)}/300 |")
    P(f"| V (rayon du bas, référence p_{{j+1}}) vrai ⇔ p_j et p_{{j+1}} dans le même anneau | {sum((x['r'][1]['cm'] < x['pmin']) == x['same_min_next'] for x in rows)}/300 |")
    P(f"| L (rayon du bas, référence p_{{j+1}}) vrai ⇔ p_j et p_{{j+1}} dans des anneaux différents | {sum((x['pmin'] <= x['r'][1]['cm']) == (not x['same_min_next']) for x in rows)}/300 |")
    P(f"| anneau de la seconde Tour (référence p_j) = anneau de la première Tour (référence p_j) | {sum(x['r'][0]['k'] == x['k1'] for x in rows)}/300 |")
    P()
    P("Exemples (référence p_j, rayons du bas et du haut de la seconde Tour ; référence p_{j+1}, rayon du bas) :")
    P()
    P("| j | T | p_{j−1} | p_j | p_{j+1} | C_k(p_j) | C_{k+1}(p_j) | C_k(p_{j+1}) | même anneau p_j, p_{j+1} |")
    P("|---|---|---|---|---|---|---|---|---|")
    for j in (1, 2, 3, 15, 19, 20, 26, 50, 100, 200, 300):
        x = rows[j - 1]
        P(f"| {j} | {x['T']:.3f} | {x['occ']} | {x['pmin']} | {x['pmin2']} | {x['r'][0]['cm']:.3f} | {x['r'][0]['cp']:.3f} | {x['r'][1]['cm']:.3f} | {'oui' if x['same_min_next'] else 'non'} |")
    P()

P("## C. Lecture")
P()
P("- Les deux zéros descendants (β, −T) et (1−β, −T) n'ont aucun événement d'arrêt depuis leur origine : leurs rayons sont ceux des zéros montants parcourus à rebours. Le seul événement d'arrêt disponible à la seconde Tour est celui de la règle montante sur une référence ; le sens de parcours ne décide que du rôle des deux rayons de l'anneau atteint.")
P("- Pour chaque référence, V (terminal sous p_min(z)) et L (Occ(z*) = p_min(z) atteint) sont exclusifs : V ∧ L = 0/300 dans les six situations, quel que soit β. C'est l'arithmétique Occ(z*) ≤ terminal < p_min(z) ≤ Occ(z*), pas un résultat sur les Tours.")
P("- Référence p_j (pivot commun) : rayon du haut → L vrai partout, V faux partout (même anneau que la première Tour) ; rayon du bas → V vrai partout, L faux partout (automatique).")
P("- Référence p_{j+1} (événement propre EV+1) : rayon du haut → L et R₁* vrais partout, V faux partout ; rayon du bas → V vrai exactement quand p_j et p_{j+1} sont dans le même anneau (le rayon du bas est alors sous les deux), L vrai exactement quand ils sont dans des anneaux différents.")
P("- Référence p_{j−1} (précédent) : rayon du haut → V vrai exactement quand p_{j−1} et p_j sont dans des anneaux différents (E084-bis 220/299, E085 212/300) ; rayon du bas → V automatique.")
P("- Aucune des situations ne produit les deux constats de la collision sur le même contact ; le choix de la référence et du rayon ne déplace que la frontière entre V et L, jamais leur conjonction.")
P()
P("Rien n'est installé ; aucun maître n'est modifié ; RH_FOUND = FALSE.")
open(OUT, "w").write("\n".join(out) + "\n")
print("WROTE", OUT)
