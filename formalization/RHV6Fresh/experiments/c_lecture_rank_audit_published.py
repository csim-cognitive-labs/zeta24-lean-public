#!/usr/bin/env python3
"""
Audit numérique de la lecture C_lecture (rang du premier compté au dernier rayon)
sur les zéros PUBLIÉS d'Odlyzko (table `zeros1`, 15 premiers zéros, β = 1/2), avec
les 15 paires historiques (C⁻, C⁺) de la table E071 recopiées du script existant
`proper_state_fidelity_published.py` (maître mathématique RHV6 §5.g).

Statut : VERIFICATION, jamais DEFINITION. Un résultat numérique sur des zéros publiés
ne réfute jamais un énoncé de maître ; il ne réfute que l'implémentation testée.
Aucun zéro synthétique (règle de l'auteur : « je réfute tout test de zéro synthétique »).

Conventions Lean exactes (RHV3Lean, base sanctionnée) transcrites ici :
  nEdgePrimeRank x      = Nat.count Nat.Prime (⌊x⌋₊ + 1)   = #{p premier : p ≤ ⌊x⌋} = π(x)
  fnPrimeAtRank r       = Nat.nth Nat.Prime r               (p_0 = 2, p_1 = 3, p_2 = 5, …)
  countedRank           = nEdgePrimeRank C⁺
  countedPrime          = fnPrimeAtRank (countedRank − 1)   (soustraction tronquée : 0 − 1 = 0)
  nZeroSourceIndex z    = #{w zéro supérieur : (T(w), β(w)) <lex (T(z), β(z))}
  occurrence z          = fnPrimeAtRank (nZeroSourceIndex z)        = p_n
  expectedMinimumPrime z= fnPrimeAtRank (nZeroSourceIndex z + 1)    = p_{n+1}

Index zéro-source n(z) = j − 1 pour le j-ième zéro publié : sur la liste publiée
complète d'Odlyzko, tous les zéros ont β = 1/2 et T strictement croissant, donc les
prédécesseurs stricts de Z_j dans l'ordre (T puis β) sont exactement Z_1 … Z_{j−1},
au nombre de j − 1. C'est la LECTURE de la définition de nZeroSourceIndex sur la
table publiée, pas une hypothèse (le fait que tous les zéros de la fenêtre soient
sur la droite est celui de la table publiée d'Odlyzko, qui est complète en ordonnée
dans sa fenêtre).

Formules de la Tour (maître mathématique §4–§5) :
  φ(β,T) = atan(T/β) ;  C_k(β,T) = exp((φ + kπ)/T) ;  analyticPairAt z k = (C_k, C_{k+1}).
Lectures : k = (T log C⁻ − φ)/π ;  m = T (log C⁺ − log C⁻)/π.

Usage : python3 c_lecture_rank_audit_published.py [chemin du fichier de zéros]
"""
import math, os, sys

# ---------------------------------------------------------------- données publiées
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "data", "odlyzko_zeros1_first300.txt")
PUB = [float(l) for l in open(path) if l.strip()]

# Table E071 : (j, k_hist, pivot_hist, C⁻_hist, C⁺_hist), β = 1/2 — recopiée telle quelle
# de proper_state_fidelity_published.py (origine : research/e071_authentic_contact_formula_audit_20260920).
E071 = [
    (1, 4, 3, 2.711958785357, 3.386956682246),
    (2, 10, 5, 4.797132274455, 5.570367919385),
    (3, 14, 7, 6.175152195952, 7.001627926974),
    (4, 22, 11, 10.203703046818, 11.313628568043),
    (5, 26, 13, 12.519750118410, 13.772789780756),
    (6, 33, 17, 16.439726768932, 17.872880198571),
    (7, 37, 19, 17.793212164201, 19.213121613095),
    (8, 42, 23, 21.787932306575, 23.426433450072),
    (9, 50, 29, 27.238888230768, 29.081100356062),
    (10, 53, 31, 29.270397379051, 31.177417414409),
    (11, 60, 37, 36.161272714734, 38.370820037842),
    (12, 66, 41, 40.487406789284, 42.804675692522),
    (13, 70, 43, 41.755998180273, 44.025942761549),
    (14, 74, 47, 46.868149741354, 49.352196508088),
    (15, 81, 53, 51.016414041189, 53.538235430116),
]
BETA = 0.5

# ---------------------------------------------------------------- crible exact
def sieve(limit):
    """Liste des premiers ≤ limit (crible d'Ératosthène exact)."""
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = bytearray(len(is_p[i * i::i]))
    return [i for i in range(limit + 1) if is_p[i]]

PRIMES = sieve(10_000)          # largement suffisant : max C⁺(k_hist+1) < 60

def fnPrimeAtRank(r):
    """Nat.nth Nat.Prime r : p_0 = 2, p_1 = 3, …"""
    return PRIMES[r]

def nEdgePrimeRank(x):
    """Nat.count Nat.Prime (⌊x⌋₊ + 1) = #{p premier : p ≤ ⌊x⌋}."""
    fl = max(0, math.floor(x))                        # ⌊x⌋₊ (partie entière tronquée à 0)
    return sum(1 for p in PRIMES if p < fl + 1)

def countedPrime_of(cplus):
    """fnPrimeAtRank (nEdgePrimeRank C⁺ − 1), soustraction tronquée."""
    r = nEdgePrimeRank(cplus)
    return fnPrimeAtRank(max(0, r - 1)), r

def primes_in_halfopen(cm, cp):
    """Premiers dans (C⁻, C⁺]."""
    return [p for p in PRIMES if cm < p <= cp]

def relation(counted, n):
    """OCCURRENCE si p_n, EXPECTED_MIN si p_{n+1}, sinon AUTRE(p_r, r)."""
    if counted == fnPrimeAtRank(n):
        return "OCCURRENCE"
    if counted == fnPrimeAtRank(n + 1):
        return "EXPECTED_MIN"
    r = PRIMES.index(counted)
    return f"AUTRE(p_{r}={counted}, r={r})"

# ---------------------------------------------------------------- formules de la Tour
def phi(T, b=BETA):
    return math.atan(T / b)

def C_k(T, k, b=BETA):
    return math.exp((phi(T, b) + k * math.pi) / T)

def analyticPairAt(T, k, b=BETA):
    return C_k(T, k, b), C_k(T, k + 1, b)

# ---------------------------------------------------------------- audit
def main():
    out = []
    P = out.append
    P("source : zéros publiés d'Odlyzko (`zeros1`, 15 premiers, β = 1/2), fichier "
      f"`{os.path.basename(path)}` ; paires (C⁻, C⁺) historiques E071 recopiées de "
      "`proper_state_fidelity_published.py`")
    P("convention : p_0 = 2 ; π(x) = #{p ≤ ⌊x⌋} ; countedPrime = p_{π(C⁺) − 1} ; "
      "n(z) = j − 1 (lecture de nZeroSourceIndex sur la liste publiée, β = 1/2, T croissant)")
    P("")
    P("## Table 1 — lecture C_lecture au dernier rayon historique C⁺_hist")
    P("")
    P("| j | T | C⁻_hist | C⁺_hist | k_hist | m | n(z) | occurrence=p_n | expectedMin=p_{n+1} | π(C⁺) | countedPrime=p_{π(C⁺)−1} | pivot_hist | relation |")
    P("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    summary = {"OCCURRENCE": 0, "EXPECTED_MIN": 0, "AUTRE": 0}
    extra = []
    controls = []
    for j, kh, pivot, cm, cp in E071:
        T = PUB[j - 1]
        n = j - 1
        occ = fnPrimeAtRank(n)
        emin = fnPrimeAtRank(n + 1)
        k_read = (T * math.log(cm) - phi(T)) / math.pi
        m_read = T * (math.log(cp) - math.log(cm)) / math.pi
        counted, pi_cp = countedPrime_of(cp)
        rel = relation(counted, n)
        summary[rel if rel in summary else "AUTRE"] += 1
        P(f"| {j} | {T:.9f} | {cm:.12f} | {cp:.12f} | {kh} | {round(m_read)} | {n} | {occ} | {emin} | {pi_cp} | {counted} | {pivot} | {rel} |")
        inside = primes_in_halfopen(cm, cp)
        extra.append((j, cp - cm, len(inside), inside, cm < pivot <= cp, k_read, m_read))
        # paires de contrôle analyticPairAt z k, k ∈ {k_hist−1, k_hist, k_hist+1}
        for k in (kh - 1, kh, kh + 1):
            ckm, ckp = analyticPairAt(T, k)
            c_k, pi_k = countedPrime_of(ckp)
            controls.append((j, k, k - kh, ckm, ckp, pi_k, c_k, relation(c_k, n),
                             len(primes_in_halfopen(ckm, ckp))))
    P("")
    P("## Table 2 — cellule historique (C⁻, C⁺] : largeur, premiers contenus, pivot, lectures k et m")
    P("")
    P("| j | largeur C⁺−C⁻ | #premiers dans (C⁻,C⁺] | premiers dans (C⁻,C⁺] | pivot_hist ∈ (C⁻,C⁺] | k lu | m lu |")
    P("|---|---:|---:|---|---|---:|---:|")
    for j, w, cnt, inside, piv_in, k_read, m_read in extra:
        P(f"| {j} | {w:.9f} | {cnt} | {inside} | {piv_in} | {k_read:.9f} | {m_read:.9f} |")
    P("")
    P("## Table 3 — paires de contrôle `analyticPairAt z k` (k = k_hist−1, k_hist, k_hist+1) : la relation dépend de k")
    P("")
    P("| j | k | k−k_hist | C⁻(k) | C⁺(k) | π(C⁺(k)) | countedPrime(k) | relation(k) | #premiers dans (C⁻(k),C⁺(k)] |")
    P("|---|---:|---:|---:|---:|---:|---:|---|---:|")
    ctrl_summary = {-1: {"OCCURRENCE": 0, "EXPECTED_MIN": 0, "AUTRE": 0},
                    0: {"OCCURRENCE": 0, "EXPECTED_MIN": 0, "AUTRE": 0},
                    1: {"OCCURRENCE": 0, "EXPECTED_MIN": 0, "AUTRE": 0}}
    for j, k, dk, ckm, ckp, pi_k, c_k, rel, cnt in controls:
        P(f"| {j} | {k} | {dk:+d} | {ckm:.9f} | {ckp:.9f} | {pi_k} | {c_k} | {rel} | {cnt} |")
        ctrl_summary[dk][rel if rel in ctrl_summary[dk] else "AUTRE"] += 1
    P("")
    P("## Résumé")
    P("")
    P(f"- countedPrime(C⁺_hist) = occurrence p_n        : {summary['OCCURRENCE']} / 15")
    P(f"- countedPrime(C⁺_hist) = expectedMin p_{{n+1}}  : {summary['EXPECTED_MIN']} / 15")
    P(f"- countedPrime(C⁺_hist) = autre                 : {summary['AUTRE']} / 15")
    P(f"- pivot_hist ∈ (C⁻_hist, C⁺_hist]              : {sum(1 for e in extra if e[4])} / 15")
    P(f"- exactement un premier dans (C⁻_hist, C⁺_hist] : {sum(1 for e in extra if e[2] == 1)} / 15")
    P(f"- m lu = 1 sur les 15 paires                    : {all(round(e[6]) == 1 for e in extra)}")
    for dk in (-1, 0, 1):
        s = ctrl_summary[dk]
        P(f"- contrôle k = k_hist{dk:+d} : OCCURRENCE {s['OCCURRENCE']}, EXPECTED_MIN {s['EXPECTED_MIN']}, AUTRE {s['AUTRE']} (sur 15)")
    P("")
    P("Relation observée (constat, sans interprétation) : sur les 15 zéros publiés, "
      "countedPrime(C⁺_hist) = p_{π(C⁺_hist) − 1} = p_{n(z) + 1} = expectedMinimumPrime z, "
      "soit π(C⁺_hist) = n(z) + 2 : le rang compté au dernier rayon historique est décalé de +1 "
      "par rapport au rang d'occurrence n(z)." if summary["EXPECTED_MIN"] == 15 else
      "Relation observée : voir table 1 (pas uniforme sur les 15 zéros).")
    P("")
    P("STATUT : VERIFICATION, jamais DEFINITION ; ne réfute jamais un énoncé de maître, "
      "seulement l'implémentation testée.")
    text = "\n".join(out)
    print(text)
    return text

if __name__ == "__main__":
    main()
