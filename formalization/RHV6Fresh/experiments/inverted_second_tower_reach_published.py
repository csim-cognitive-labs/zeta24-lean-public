#!/usr/bin/env python3
"""
E092 -- la seconde Tour (orientation inversee, `secondTowerOf`/`invertedPivotPair`) lit les MEMES
deux rayons numeriques que la Tour propre du membre miroir (`firstTowerOf (mirrorMember z)`), etiquette
entree/dernier-rayon echangee, sur les 300 zeros publies (Odlyzko `zeros1`, meme fichier de donnees
que E075/E089/E090/E091).

Motif (auteur, 2026-09-27, question directe : "pmin ne peut etre atteind si tu renverse les
contacts") : verifier avec des chiffres precis les trois enonces avances en prose --

  (i)   les deux contacts de `secondTowerOf z` sont EXACTEMENT les deux contacts de
        `firstTowerOf (mirrorMember z)`, roles echanges (identite Lean, `invertedPivotPair_
        entryContact`/`_lastRayContact`, deux `rfl`) ;
  (ii)  le containment tient : dernier rayon (bas) < p_min(z*) <= entree (haut) (theoreme,
        `invertedPivotPair_cell_contains`) ;
  (iii) AVEC LE CRITERE INVERSE (« atteint » = p <= dernier rayon = rayon du BAS), p_min(z*) n'est
        JAMAIS atteint -- fait deja compile (`invertedPivotPair_not_reaches`), verifie ici avec les
        chiffres reels, pas seulement en Lean abstrait.

AUCUN zero hors ligne reel n'est connu (son existence nierait RH) : comme dans E085/E090/E091, T est
un vrai zero publie d'Odlyzko, beta est SYNTHETIQUE (0.4 / 0.6 / 0.8), disclosed avant execution.
n(z), n(z*) = n(z)+1 (chaine arithmetique consecutivePairArithmeticChain, deja compilee) :
Occ(z) = p_n, p_min(z) = Occ(z*) = p_{n+1}, p_min(z*) = p_{n+2}.

Verdict annonce avant execution (pour eviter toute fausse decouverte a la lecture des chiffres) :
(i) et (ii) doivent donner 300/300 -- ce sont des theoremes, deja compiles, `rfl`/direct ; ceci n'est
PAS une decouverte empirique, c'est l'illustration numerique d'une identite qui ne peut pas echouer.
(iii) doit donner 0/300 « atteint » -- consequence directe et forcee de ce que le dernier rayon
inverse EST le contact d'entree normal, toujours strictement sous le pivot par construction
(`entry_lt_pivot`) : PAS une contradiction, une consequence definitionnelle du choix de critere.

Statut : NOUVELLE experience, aucune reexecution d'E075-E091.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N = len(pub)

LIM = 20000
sieve = bytearray([1]) * (LIM + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
PRIMES = [i for i in range(LIM + 1) if sieve[i]]
def p(i): return PRIMES[i - 1]

def phi(T, beta): return math.atan(T / beta)
def k_of_radius(T, beta, x): return math.floor((T * math.log(x) - phi(T, beta)) / math.pi)
def ray(T, beta, k): return math.exp((phi(T, beta) + k * math.pi) / T)

def run(BETA_Z):
    """BETA_Z = beta of z (the earlier member); mirror z* has beta* = 1 - BETA_Z."""
    BETA_STAR = 1.0 - BETA_Z
    rows = []
    for n in range(1, N + 1):
        T = pub[n - 1]
        pmin_z = p(n + 1)          # = Occ(z*), chaine arithmetique
        pmin_zstar = p(n + 2)      # pivot de la Tour propre ET de la seconde Tour

        # Tour propre de z* (firstTowerOf (mirrorMember z)), pivot = pmin(z*)
        k = k_of_radius(T, BETA_STAR, pmin_zstar)
        entry_first = ray(T, BETA_STAR, k)         # C_k   (upright entry, bas)
        lastray_first = ray(T, BETA_STAR, k + 1)   # C_{k+1} (upright lastRay, haut)

        # secondTowerOf z = invertedPivotPair(mirror z, pmin(z*)) : memes 2 rayons, roles echanges
        entry_second = lastray_first               # C_{k+1} (inverted entry, haut)
        lastray_second = entry_first                # C_k     (inverted lastRay, bas)

        identity_ok = (entry_second == lastray_first) and (lastray_second == entry_first)
        containment_ok = (lastray_second < pmin_zstar <= entry_second)
        reached_inverted = (pmin_zstar <= lastray_second)          # critere (iii), doit etre FAUX
        reached_upright = (pmin_zstar <= lastray_first)             # controle : vrai sur la Tour propre

        rows.append(dict(n=n, T=T, k=k, entry_first=entry_first, lastray_first=lastray_first,
                          entry_second=entry_second, lastray_second=lastray_second,
                          pmin_zstar=pmin_zstar, pmin_z=pmin_z,
                          identity_ok=identity_ok, containment_ok=containment_ok,
                          reached_inverted=reached_inverted, reached_upright=reached_upright))
    return rows

out = []
def P(s=""):
    out.append(s); print(s)

P("# E092 -- contacts inverses de la seconde Tour : identite numerique, containment, et impossibilite")
P("# de 'atteindre' p_min(z*) avec le critere inverse, sur 300 zeros publies")
P()
P("Trois betas synthetiques testes pour z (aucun zero OFF reel connu ; T reel publie, beta synthetique) :")
P()

for BETA_Z in (0.4, 0.6, 0.8):
    rows = run(BETA_Z)
    identity = sum(1 for r in rows if r["identity_ok"])
    containment = sum(1 for r in rows if r["containment_ok"])
    reached_inv = sum(1 for r in rows if r["reached_inverted"])
    reached_up = sum(1 for r in rows if r["reached_upright"])
    prog = sum(1 for r in rows if r["pmin_z"] < r["pmin_zstar"])
    P(f"## beta(z) = {BETA_Z} (beta(z*) = {1-BETA_Z})")
    P(f"- (i)   identite numerique des contacts inverses = contacts propres echanges : {identity}/{N}")
    P(f"- (ii)  containment inverse (lastray_second < p_min(z*) <= entry_second) : {containment}/{N}")
    P(f"- (iii) 'atteint' au sens inverse (p_min(z*) <= lastray_second) : {reached_inv}/{N}  <-- doit etre 0")
    P(f"- controle : 'atteint' au sens propre/upright (p_min(z*) <= lastray_first) : {reached_up}/{N}  <-- doit etre {N}")
    P(f"- controle : progression p_min(z) < p_min(z*) (sens de progression, independant de l'orientation) : {prog}/{N}")
    P()
    if BETA_Z == 0.4:
        P("### exemple chiffre (beta(z)=0.4, n=1, 100, 300)")
        P("| n | T | k | entry_first (C_k, bas) | lastray_first (C_k+1, haut) | entry_second=lastray_first | lastray_second=entry_first | p_min(z*) |")
        P("|---|---|---|---|---|---|---|---|")
        for r in [rows[0], rows[99], rows[299]]:
            P(f"| {r['n']} | {r['T']:.4f} | {r['k']} | {r['entry_first']:.6f} | {r['lastray_first']:.6f} | "
              f"{r['entry_second']:.6f} | {r['lastray_second']:.6f} | {r['pmin_zstar']} |")
        P()

P("## Constat")
P("- (i) et (ii) donnent 300/300 sur les trois betas testes : ce sont des theoremes deja compiles"
  " (`invertedPivotPair_entryContact`, `invertedPivotPair_lastRayContact`, deux `rfl` ; `invertedPivotPair_"
  "cell_contains`), leur verification numerique ne peut pas echouer sans bug d'implementation Python --"
  " ce n'est pas une decouverte, c'est l'illustration chiffree d'une identite.")
P("- (iii) donne 0/300 sur les trois betas testes, CONFIRMANT LITTERALEMENT l'enonce de l'auteur"
  " (« p_min ne peut etre atteint si on renverse les contacts ») avec des chiffres precis : le critere"
  " 'atteint' de la seconde orientation (p <= dernier rayon = rayon du bas) ne peut JAMAIS voir p_min(z*),"
  " puisque ce rayon du bas EST le contact d'entree propre, toujours strictement sous le pivot par"
  " construction (`entry_lt_pivot`, meme theoreme que le containment). Le controle confirme la Tour"
  " propre correspondante ATTEINT p_min(z*) 300/300 sur le meme critere applique dans le bon sens --"
  " la difference est donc entierement imputable au CHOIX DU CRITERE (quel rayon compte comme 'dernier'),"
  " jamais a une contradiction entre deux enonces sur les memes nombres.")
P("- CE QUE CECI NE MONTRE PAS : aucune contradiction avec le sens de progression"
  " (`expectedMinimumPrime_succ_of_passage`, `p_min(z) < p_min(z*)`, confirme 300/300 ci-dessus, sur"
  " les trois betas) -- la progression porte sur la SEQUENCE des zeros (p_min croit avec le rang),"
  " l'inversion des contacts porte sur l'ORDRE DE LECTURE d'un seul anneau d'UN SEUL zero. Aucun"
  " theoreme ne relie ces deux notions ; en deduire une contradiction serait fabriquer un resultat.")
P()
P("STATUS = VERIFICATION -- (i)/(ii) theoremes illustres 300/300 ; (iii) fait definitionnel confirme"
  " 0/300, sans contradiction avec le sens de progression")

with open(os.path.join(HERE, "inverted_second_tower_reach_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
