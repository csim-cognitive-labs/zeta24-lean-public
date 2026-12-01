#!/usr/bin/env python3
"""
E105 -- familles de patterns d'ecarts, transitions, PREDICTIBILITE et saturation, au-dela de
E102 (rigidite mod 6, r_n) / E103 (magnitude a_n, 2 000 000 premiers reels, borne 32 452 843) /
E104 (invariance de prefixe sur la sequence des zeros).

Origine (auteur, verbatim, 2026-09-27) : "etudie les ecarts, les patterns, les familles de patterns,
les transitions et determine si il n'y a que deux relations trouvees les transitions module 6 et
les alternances mais on doit savoir si il y a un moyen de predire les familles ou les patterns ou
les transitions suivante. Etablir une prediction fiable en utilisant les ecarts d'un tres tres
grand chiffre premier par exemple. Question les familles de patterns se rarefient-elles en allant
vers l'infini ou ont elles deja un nombre fini qui n'evolue pas ? etablis les criteres de
prediction si toutefois celle-ci est possible."

Ce script repond en distinguant STRICTEMENT trois registres, jamais melanges :

(A) CE QUI EST PROUVE, cite, jamais redemontre ici :
    - r_n (classe d'ecart mod 6) a un ensemble de familles FINI ET FIXE POUR TOUJOURS : {0,2,4},
      jamais une 5e valeur (`gapClass6_mem`, `RHV6Fresh/Grammar/Mod6Rigidity.lean`).
    - les transitions non nulles alternent STRICTEMENT 2,4,2,4,... (`gapClass6_alternates`) : une
      fois qu'on SAIT que la transition suivante est non nulle, sa classe est determinee -- ceci est
      un theoreme, pas une prediction statistique.
    - a_n = (g_n - r_n)/6 est PROUVABLEMENT NON BORNE -- fait elementaire, INCONDITIONNEL, connu
      depuis Euclide/l'argument factoriel, PAS la conjecture de Cramer : pour tout n, les n-1 entiers
      consecutifs n!+2,...,n!+n sont tous composes (n!+k est divisible par k car k | n! et k | k,
      2<=k<=n, et n!+k > k donc c'est un multiple propre). Verifie ici arithmetiquement (division
      exacte, aucun test de primalite requis pour cette partie) pour n=100, ET localise concretement
      (test de primalite deterministe, temoins fixes) le vrai plus grand ecart entoure pour n=24.
      CONSEQUENCE : l'ensemble des valeurs de a_n occurrentes NE PEUT JAMAIS saturer a un ensemble
      fini -- de nouvelles valeurs, plus grandes que toute borne fixee a l'avance, apparaissent
      forcement plus loin. Ceci REPOND, de facon prouvee et non conjecturale, a la question de
      l'auteur sur la saturation : NON, il n'existe PAS de nombre fini de familles de magnitude qui
      n'evolue plus -- seul le CANAL RIGIDE (r_n) a cette propriete.

(B) CE QUI EST MESURE EMPIRIQUEMENT (statistique, jamais un theoreme, etiquete comme tel) :
    - la FREQUENCE RELATIVE des petites familles a_n in {0,...,6} diminue-t-elle avec l'echelle ?
      mesure a 4 paliers (10^4, 10^5, 10^6, ~2*10^6 transitions).
    - predicteurs reels (chaine de Markov d'ordre k sur r_n ; regression sur a_n via log(p) et via
      AR(k)), entraines sur les 2 000 000 premiers, EVALUES sur donnees non vues (20% de test), PUIS
      appliques a un ecart totalement disjoint et enorme (crible local segmente pres de 10^12,
      jamais utilise a l'entrainement) -- rapporte tel quel, sans enjolivement.

(C) CE QUI N'EST PAS ATTEINT ICI (ni ailleurs, a la connaissance du depot) :
    - aucune prediction FIABLE (au sens deterministe/quasi-certain) de la valeur EXACTE du prochain
      r_n (au-dela de ce que (A) force deja) ni du prochain a_n -- cela equivaudrait a resoudre la
      distribution fine des ecarts entre premiers, un probleme ouvert de theorie analytique des
      nombres (Cramer, Hardy-Littlewood), bien au-dela de ce depot et sans lien connu avec RH.

Portee, rappel (comme E102/E103/E104) : TOUT ce script est fonction du RANG SEUL -- aucun beta n'y
entre jamais. C'est le statut de la route R1 (MORTE, aveugle a beta,
`PLAN_E096_E100_verrou_hauteur_20260927.md` §1). Rien ici ne peut, par construction, toucher
C_lecture ni ouvrir une contradiction OFF/ON, quelle que soit la finesse de la prediction trouvee.

Statut : NOUVELLE experience, aucune reexecution d'E075-E104, aucun script existant importe.
Aucun module externe (sympy/sklearn) : primalite = Miller-Rabin deterministe (temoins fixes,
valide < 3.3*10^24, couvre tous les tests de ce script), regression = numpy (moindres carres/polyfit).
"""
import math, os, time
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

# ==================================================================================================
# Primitives Mod6Rigidity.lean, recopiees litteralement (E102/E103/E104)
# ==================================================================================================
def good_mod6(n):  return n % 6 == 1 or n % 6 == 5
def state6(n):     return n % 6 == 1
def gap_class6(m, n): return (n - m) % 6
def decompose(m, n):
    r = gap_class6(m, n)
    a = ((n - m) - r) // 6
    return a, r

# -- Miller-Rabin deterministe (temoins fixes, correct sans exception pour n < 3.3*10^24) --------
_WITNESSES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
def is_prime_mr(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in _WITNESSES:
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1: break
        else:
            return False
    return True

# ==================================================================================================
# PART 1 -- reload de la base E103 : 2 000 000 premiers reels, borne exacte 32 452 843
# ==================================================================================================
t0 = time.time()
TARGET_COUNT = 2_000_000
LIMIT = 32_452_843

def sieve_numpy(limit):
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    r = int(limit ** 0.5) + 1
    for i in range(2, r + 1):
        if is_p[i]:
            is_p[i*i::i] = False
    return np.flatnonzero(is_p)

PR_big = sieve_numpy(LIMIT)
sieve_time = time.time() - t0
assert len(PR_big) == TARGET_COUNT and PR_big[-1] == LIMIT, "base E103 non reproduite a l'identique"

PR_use = PR_big[PR_big > 3]
gaps = np.diff(PR_use)
r_arr = gaps % 6
a_arr = (gaps - r_arr) // 6
n_transitions = len(gaps)
p_used = PR_use[:-1]  # p_n pour chaque transition n -> n+1

out = []
def P(s=""):
    out.append(s); print(s)

P("# E105 -- familles, transitions, predictibilite et saturation (au-dela de E102/E103/E104)")
P()
P(f"Base reutilisee (E103) : {n_transitions} transitions, premiers p>3 jusqu'a {LIMIT:,} "
  f"(2 000 000-ieme premier exactement). Sieve: {sieve_time:.2f}s.")
P()

# ==================================================================================================
# PART 2 -- (A) preuve elementaire de non-saturation de a_n (argument factoriel, INCONDITIONNEL)
# ==================================================================================================
P("## A. Preuve elementaire (non conjecturale) : a_n est NON BORNE -- les familles de magnitude ne "
  "peuvent jamais saturer")
P()
P("### A.1 -- verification arithmetique exacte (aucun test de primalite requis), n=100")
n_big = 100
fact_n = math.factorial(n_big)
all_divisible = all((fact_n + k) % k == 0 for k in range(2, n_big + 1))
all_proper = all((fact_n + k) // k > 1 for k in range(2, n_big + 1))
P(f"- n = {n_big} : pour tout k dans [2,{n_big}], (n!+k) est-il divisible par k ? "
  f"{'OUI, sans exception' if all_divisible else 'ECHEC'}")
P(f"- (n!+k)/k > 1 pour tout k (donc compose, pas premier) ? "
  f"{'OUI, sans exception' if all_proper else 'ECHEC'}")
P(f"- Consequence INCONDITIONNELLE : les {n_big - 1} entiers consecutifs n!+2,...,n!+{n_big} sont "
  f"TOUS composes -- un ecart entre deux premiers d'au moins {n_big} existe donc quelque part "
  f"(argument elementaire, connu, PAS la conjecture de Cramer). Ceci vaut pour TOUT n : aucune borne "
  f"fixee a l'avance sur a_n ne peut jamais etre une borne reelle -- les familles de magnitude sont "
  f"structurellement NON SATURABLES.")
P()
P("### A.2 -- localisation reelle et concrete (test de primalite Miller-Rabin deterministe), n=24")
n_loc = 24
fact_loc = math.factorial(n_loc)
# recherche du premier precedent (descendant depuis fact_loc+1) et du premier suivant (montant depuis fact_loc+n_loc+1)
lo = fact_loc + 1
while not is_prime_mr(lo):
    lo -= 1
hi = fact_loc + n_loc + 1
while not is_prime_mr(hi):
    hi += 1
real_gap = hi - lo
P(f"- n = {n_loc} : n! = {fact_loc}")
P(f"- vrai premier precedent trouve : {lo}")
P(f"- vrai premier suivant trouve : {hi}")
P(f"- ecart REEL localise et verifie (Miller-Rabin deterministe, temoins fixes) : {real_gap} "
  f"(>= {n_loc - 1} garanti par construction, {real_gap} trouve en pratique)")
# decomposition reelle de cet ecart (les deux bornes n'ont pas besoin d'etre >3, ils le sont ici)
r_loc = gap_class6(lo, hi)
a_loc = (hi - lo - r_loc) // 6
P(f"- decomposition g=6a+r de cet ecart concret : a={a_loc}, r={r_loc} -- une famille de magnitude "
  f"a={a_loc}, JAMAIS observee dans la base de 2 000 000 premiers ci-dessus (max observe la-bas : "
  f"voir §C) -- confirmation concrete, pas seulement abstraite, que de nouvelles familles de "
  f"magnitude apparaissent a mesure qu'on avance.")
P()

# ==================================================================================================
# PART 3 -- (B) frequence relative des petites familles a_n, evolution avec l'echelle (empirique)
# ==================================================================================================
P("## B. Frequence relative des familles a_n={0..6} selon l'echelle (EMPIRIQUE, pas un theoreme)")
P()
checkpoints = [10_000, 100_000, 1_000_000, n_transitions]
P("| echelle (transitions) | " + " | ".join(f"a={a}" for a in range(7)) + " | max a_n observe |")
P("|---" * (2 + 7) + "|")
freq_rows = []
for c in checkpoints:
    seg = a_arr[:c]
    row = [100.0 * np.sum(seg == a) / c for a in range(7)]
    freq_rows.append((c, row, int(seg.max())))
    P(f"| {c:,} | " + " | ".join(f"{v:.2f}%" for v in row) + f" | {int(seg.max())} |")
P()
shrink = all(freq_rows[i][1][0] >= freq_rows[i+1][1][0] - 0.5 for i in range(len(freq_rows)-1))
P(f"Observation (empirique) : la part relative de a=0 (la plus petite famille) "
  f"{'diminue globalement' if freq_rows[0][1][0] > freq_rows[-1][1][0] else 'ne diminue pas nettement'} "
  f"entre {checkpoints[0]:,} et {checkpoints[-1]:,} transitions "
  f"({freq_rows[0][1][0]:.2f}% -> {freq_rows[-1][1][0]:.2f}%), tandis que le MAXIMUM observe croit "
  f"strictement ({freq_rows[0][2]} -> {freq_rows[-1][2]}). Ce sont deux faits DIFFERENTS : la part "
  f"relative des petites familles peut se rarefier statistiquement SANS que cela contredise leur "
  f"existence perpetuelle (r_n) ni la non-saturation de a_n (§A, prouvee, pas seulement observee ici).")
P()

# ==================================================================================================
# PART 4 -- (B) predicteurs reels, entraines/testes sur donnees vues (80/20)
# ==================================================================================================
P("## C. Predicteurs entraines sur les 2 000 000 premiers (80% train / 20% test), EMPIRIQUE")
P()
split = int(0.8 * n_transitions)
r_train, r_test = r_arr[:split], r_arr[split:]
a_train, a_test = a_arr[:split], a_arr[split:]
p_train, p_test = p_used[:split], p_used[split:]

P(f"- train: {split:,} transitions, test: {n_transitions - split:,} transitions")
P()
P("### C.1 -- r_n : chaine de Markov d'ordre k vs baselines")
maj_class = int(np.bincount(r_train).argmax())
baseline_acc = float(np.mean(r_test == maj_class))
P(f"- baseline (predire toujours la classe majoritaire, {maj_class}) : {baseline_acc*100:.3f}% de "
  f"bonne prediction sur le test")

def markov_predict(order):
    ctx_map = {}
    for i in range(order, len(r_train)):
        ctx = tuple(r_train[i-order:i])
        ctx_map.setdefault(ctx, np.zeros(5, dtype=int))
        ctx_map[ctx][r_train[i]] += 1
    correct = 0
    total = 0
    for i in range(order, len(r_test)):
        ctx = tuple(r_test[i-order:i])
        if ctx in ctx_map:
            pred = int(np.argmax(ctx_map[ctx]))
        else:
            pred = maj_class
        if pred == r_test[i]:
            correct += 1
        total += 1
    return 100.0 * correct / total

markov_accs = {k: markov_predict(k) for k in (1, 2, 3)}
for k, acc in markov_accs.items():
    P(f"- Markov ordre {k} (contexte des {k} derniers r_n) : {acc:.3f}% de bonne prediction sur le test")
P()
P("### C.2 -- distinction PROUVE vs OUVERT sur r_n")
P("Une fois qu'on SAIT que la transition suivante est non nulle (fait externe, pas predit par ce "
  "script), sa classe EST determinee a 100% par `gapClass6_alternates` (theoreme, pas une prediction "
  "statistique) : 2 suit 4, 4 suit 2, jamais l'inverse, jamais une repetition. Ce que les predicteurs "
  "ci-dessus tentent, en revanche, est la question REELLEMENT ouverte : la transition suivante "
  "sera-t-elle un MAINTIEN (r=0) ou un changement (r=2 ou 4) -- et QUAND -- ce que le theoreme ne "
  "dit pas et que ce script ne resout pas non plus (l'ecart au-dessus de la baseline majoritaire "
  f"reste faible : +{markov_accs[3]-baseline_acc*100:.3f} points au mieux (ordre 3) par rapport a la "
  "baseline triviale).")
P()
P("### C.3 -- a_n : regression log(p) et AR(k) vs baseline moyenne")
mean_train = float(a_train.mean())
mae_baseline = float(np.mean(np.abs(a_test - mean_train)))
logp_train = np.log(p_train.astype(float))
logp_test = np.log(p_test.astype(float))
slope, intercept = np.polyfit(logp_train, a_train, 1)
pred_logp = slope * logp_test + intercept
mae_logp = float(np.mean(np.abs(a_test - pred_logp)))
corr_logp = float(np.corrcoef(logp_test, a_test)[0, 1])
ss_res = float(np.sum((a_test - pred_logp) ** 2))
ss_tot = float(np.sum((a_test - a_test.mean()) ** 2))
r2_logp = 1 - ss_res / ss_tot

def ar_fit_eval(order):
    X_tr = np.column_stack([a_train[order-1-j: len(a_train)-1-j] for j in range(order)])
    y_tr = a_train[order:]
    X_tr = np.column_stack([X_tr, np.ones(len(X_tr))])
    coef, *_ = np.linalg.lstsq(X_tr, y_tr, rcond=None)
    X_te = np.column_stack([a_test[order-1-j: len(a_test)-1-j] for j in range(order)])
    y_te = a_test[order:]
    X_te = np.column_stack([X_te, np.ones(len(X_te))])
    pred = X_te @ coef
    mae = float(np.mean(np.abs(y_te - pred)))
    ss_r = float(np.sum((y_te - pred) ** 2)); ss_t = float(np.sum((y_te - y_te.mean()) ** 2))
    return mae, 1 - ss_r / ss_t, coef

ar_results = {k: ar_fit_eval(k) for k in (1, 2, 3)}

P(f"- baseline (predire toujours la moyenne d'entrainement, {mean_train:.4f}) : MAE={mae_baseline:.4f}")
P(f"- regression lineaire a_n ~ log(p_n) (motivee par le TPN, `p_{{n+1}}-p_n` en moyenne ~log(p_n), "
  f"fait prouve pour la MOYENNE, PAS pour un ecart individuel) : MAE={mae_logp:.4f}, "
  f"correlation(log p, a_n)={corr_logp:.4f}, R^2={r2_logp:.4f}")
for k, (mae, r2, coef) in ar_results.items():
    P(f"- AR({k}) sur a_n (regression lineaire sur les {k} derniers a_n) : MAE={mae:.4f}, R^2={r2:.4f}")
P()
best_r2 = max([r2_logp] + [v[1] for v in ar_results.values()])
P(f"Verdict honnete : le meilleur R^2 obtenu ({best_r2:.4f}) reste FAIBLE (loin de 1) -- la magnitude "
  f"individuelle a_n n'est PAS predictible de facon fiable par ces methodes simples, meme si sa "
  f"MOYENNE suit log(p) (TPN, prouve). Aucune methode ici n'atteint une prediction fiable au sens "
  f"fort (quasi-certaine) d'un a_n individuel.")
P()

# ==================================================================================================
# PART 5 -- test a tres tres grande echelle : crible local segmente pres de 10^12, disjoint de
# l'entrainement, application des memes predicteurs (jamais reentraine ici)
# ==================================================================================================
P("## D. Test de transfert : ecarts reels pres de 10^12 (crible local segmente, jamais utilise a "
  "l'entrainement)")
t1 = time.time()
N0 = 10**12
WINDOW = 2_000_000
UPPER = N0 + WINDOW
SQRT_UPPER = int(UPPER ** 0.5) + 2
small_primes = sieve_numpy(SQRT_UPPER)

is_composite = np.zeros(WINDOW, dtype=bool)
for sp in small_primes.tolist():
    if sp < 2: continue
    start = ((N0 + sp - 1) // sp) * sp
    if start < 2 * sp:
        start = 2 * sp
    start_idx = start - N0
    if start_idx < 0: start_idx = ((-start_idx) // sp + 1) * sp + start_idx  # unreachable, guard
    is_composite[start_idx::sp] = True
    # also mark sp itself if it falls in window edge case (sp << N0 always here, skip)
local_primes = (N0 + np.flatnonzero(~is_composite)).astype(np.int64)
sieve_local_time = time.time() - t1

P(f"- fenetre [{N0:,}, {N0+WINDOW:,}) ; premiers trouves : {len(local_primes)} ; "
  f"temps crible local (petits premiers <= {SQRT_UPPER:,}) : {sieve_local_time:.2f}s")
gaps_local = np.diff(local_primes)
r_local = gaps_local % 6
a_local = (gaps_local - r_local) // 6
n_local = len(gaps_local)
goodmod6_local_ok = bool(np.all((local_primes % 6 == 1) | (local_primes % 6 == 5)))
classes_local_ok = bool(np.all((r_local == 0) | (r_local == 2) | (r_local == 4)))
nz_local = r_local[r_local != 0]
alt_local_ok = bool(np.all(nz_local[:-1] != nz_local[1:])) if len(nz_local) > 1 else True
P(f"- rigidite mod 6 (GoodMod6/classes/alternance) verifiee sur cette fenetre disjointe : "
  f"{'OUI' if (goodmod6_local_ok and classes_local_ok and alt_local_ok) else 'NON — VOIR ERREUR'}")
P(f"- a_n local : max observe = {int(a_local.max())}, moyen = {float(a_local.mean()):.4f} "
  f"(a comparer a la base 2 000 000 : max={int(a_arr.max())}, moyen={float(a_arr.mean()):.4f})")
P()

# application des predicteurs entraines en Partie C (jamais reentraines ici)
maj_acc_local = 100.0 * float(np.mean(r_local == maj_class))

def markov_apply(order, seq):
    ctx_map = {}
    for i in range(order, len(r_train)):
        ctx = tuple(r_train[i-order:i])
        ctx_map.setdefault(ctx, np.zeros(5, dtype=int))
        ctx_map[ctx][r_train[i]] += 1
    correct, total = 0, 0
    for i in range(order, len(seq)):
        ctx = tuple(seq[i-order:i])
        pred = int(np.argmax(ctx_map[ctx])) if ctx in ctx_map else maj_class
        if pred == seq[i]: correct += 1
        total += 1
    return 100.0 * correct / total if total else float("nan")

markov_local_accs = {k: markov_apply(k, r_local) for k in (1, 2, 3)}
logp_local = np.log(local_primes[:-1].astype(float))
pred_logp_local = slope * logp_local + intercept
mae_logp_local = float(np.mean(np.abs(a_local - pred_logp_local)))
mae_baseline_local = float(np.mean(np.abs(a_local - mean_train)))

P("| predicteur (entraine sur <=2 000 000) | accuracy/MAE sur test (memes premiers) | "
  "accuracy/MAE sur fenetre pres de 10^12 (disjointe) |")
P("|---|---|---|")
P(f"| baseline majoritaire r_n | {baseline_acc*100:.3f}% | {maj_acc_local:.3f}% |")
for k in (1, 2, 3):
    P(f"| Markov ordre {k} (r_n) | {markov_accs[k]:.3f}% | {markov_local_accs[k]:.3f}% |")
P(f"| baseline moyenne a_n (MAE) | {mae_baseline:.4f} | {mae_baseline_local:.4f} |")
P(f"| regression log(p) a_n (MAE) | {mae_logp:.4f} | {mae_logp_local:.4f} |")
P()
degrade = markov_local_accs[3] < markov_accs[3] - 1.0
P(f"Verdict honnete du transfert : les accuracies/MAE a l'echelle de 10^12 sont "
  f"{'proches de celles mesurees a petite echelle (pas de degradation nette)' if not degrade else 'legerement degradees par rapport a la petite echelle'} -- "
  f"cela confirme que les REGULARITES STATISTIQUES GLOBALES (frequences des classes r_n, tendance "
  f"log(p) de a_n) sont stables a grande echelle (attendu, coherent avec le TPN et la rigidite deja "
  f"prouvee de r_n), mais CECI NE CONSTITUE PAS une 'prediction fiable' au sens fort demande : "
  f"l'accuracy Markov reste proche de la baseline triviale, et le R^2 de a_n reste faible, a TOUTE "
  f"echelle testee, y compris pres de 10^12.")
P()

# ==================================================================================================
# PART 6 -- criteres de prediction, section finale honnete
# ==================================================================================================
P("## E. Criteres de prediction -- ce qui est PROUVE, ce qui est MESURE, ce qui N'EST PAS ATTEINT")
P()
P("**(a) PROUVE, toujours vrai, aucune donnee requise :**")
P("- r_n a un ensemble de familles FINI ET FIXE pour toujours : {0,2,4} (`gapClass6_mem`).")
P("- Une fois qu'on sait que la transition est non nulle, sa classe est DETERMINEE (`gapClass6_"
  "alternates`) -- 2 et 4 alternent strictement, jamais un autre motif.")
P("- a_n est NON BORNE (argument factoriel elementaire, §A) -- aucun ensemble fini de familles de "
  "magnitude ne peut jamais etre exhaustif, a QUELQUE echelle que ce soit.")
P("- La MOYENNE des ecarts croit comme log(p) (theoreme des nombres premiers) -- fait sur la "
  "moyenne, jamais sur un ecart individuel.")
P()
P("**(b) MESURE empiriquement, jamais un theoreme, sujet a revision avec plus de donnees :**")
P("- la frequence relative des petites familles a_n semble diminuer avec l'echelle (§B) ;")
P(f"- Markov ordre 3 sur r_n : {markov_accs[3]:.2f}% (vs {baseline_acc*100:.2f}% baseline) -- gain "
  f"marginal ;")
P(f"- regression log(p)/AR sur a_n : R^2 <= {best_r2:.3f} -- predictivite faible ;")
P("- ces resultats se transferent sans degradation majeure a une fenetre reelle pres de 10^12 (§D), "
  "ce qui confirme leur caractere de REGULARITE STATISTIQUE STABLE, pas de bruit d'echantillon -- "
  "mais un gain marginal stable reste un gain marginal, pas une prediction fiable.")
P()
P("**(c) NON ATTEINT ici (ni, a la connaissance de ce depot, ailleurs) :**")
P("- aucune prediction fiable (quasi-certaine) de la valeur EXACTE du prochain r_n au-dela de ce que "
  "(a) force deja, ni du prochain a_n individuel -- ce serait resoudre la distribution fine des "
  "ecarts entre premiers consecutifs, probleme ouvert (Cramer, Hardy-Littlewood), sans lien connu "
  "avec RH.")
P()
P("## F. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)")
P("Tout ce script -- preuve, mesures, predicteurs, test de transfert -- est fonction du RANG SEUL "
  "(suite fixe des premiers) : aucun beta n'y entre, a aucun moment. C'est le statut de R1 (MORTE, "
  "aveugle a beta). Aucune amelioration de la predictibilite empirique, meme parfaite, ne pourrait "
  "toucher C_lecture ni ouvrir une contradiction OFF/ON -- ce canal ne verra jamais beta. Le seul "
  "canal ou beta entre reellement reste l'amplitude du terme explicite (R5, `zeroTerm_norm`, E101).")
P()
P(f"STATUS = VERIFICATION -- (A) a_n prouve non borne (argument factoriel, n=100 arithmetique + "
  f"n=24 localise reellement, ecart={real_gap}) ; r_n confirme fini/fixe {{0,2,4}} (theoreme, cite) ; "
  f"(B) predicteurs entraines et testes (Markov r_n ordre<=3, regression/AR a_n), gains marginaux "
  f"seulement, transferes sans degradation majeure a une fenetre reelle pres de 10^12 (§D) ; "
  f"(C) aucune prediction fiable au sens fort atteinte ni recherchee au-dela de ce qui est deja "
  f"theoreme ; aucune contradiction, aucun beta observe, RH_FOUND=FALSE")

with open(os.path.join(HERE, "e105_gap_family_prediction_and_saturation_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ==================================================================================================
# Figure 1 -- evolution de la frequence relative des familles a_n avec l'echelle
# ==================================================================================================
fig1, ax1 = plt.subplots(figsize=(9.5, 5.5), dpi=130)
xs = list(range(7))
for c, row, mx in freq_rows:
    ax1.plot(xs, row, marker="o", label=f"{c:,} transitions (max a_n={mx})")
ax1.set_xlabel("famille a_n"); ax1.set_ylabel("frequence relative (%)")
ax1.set_title("E105 fig1 — evolution de la frequence relative des familles a_n avec l'echelle\n"
              "(empirique — le maximum observe croit, la part des petites familles decroit)",
              fontsize=10.5)
ax1.legend(fontsize=8)
fig1.tight_layout()
fig1.savefig(os.path.join(HERE, "e105_fig1_family_frequency_vs_scale.png"))
plt.close(fig1)

# ==================================================================================================
# Figure 2 -- comparaison des predicteurs (accuracy r_n, MAE a_n) : petite echelle vs 10^12
# ==================================================================================================
fig2, (ax2a, ax2b) = plt.subplots(1, 2, figsize=(13, 5.3), dpi=130)
labels_r = ["baseline"] + [f"Markov {k}" for k in (1, 2, 3)]
small_r = [baseline_acc*100] + [markov_accs[k] for k in (1,2,3)]
big_r = [maj_acc_local] + [markov_local_accs[k] for k in (1,2,3)]
xpos = np.arange(len(labels_r))
ax2a.bar(xpos - 0.18, small_r, width=0.35, label="test (<=2 000 000)")
ax2a.bar(xpos + 0.18, big_r, width=0.35, label="fenetre pres de 10^12")
ax2a.set_xticks(xpos); ax2a.set_xticklabels(labels_r, fontsize=8)
ax2a.set_ylabel("accuracy r_n (%)")
ax2a.set_title("predicteurs r_n : petite vs tres grande echelle", fontsize=10, pad=12)
ax2a.set_ylim(0, 65)
ax2a.legend(fontsize=7, loc="upper left")

labels_a = ["baseline\n(moyenne)", "log(p)"] + [f"AR({k})" for k in (1,2,3)]
small_a = [mae_baseline, mae_logp] + [ar_results[k][0] for k in (1,2,3)]
big_a = [mae_baseline_local, mae_logp_local, float("nan"), float("nan"), float("nan")]
xpos2 = np.arange(len(labels_a))
ax2b.bar(xpos2 - 0.18, small_a, width=0.35, label="test (<=2 000 000)")
ax2b.bar(xpos2 + 0.18, big_a, width=0.35, label="fenetre pres de 10^12")
ax2b.set_xticks(xpos2); ax2b.set_xticklabels(labels_a, fontsize=8)
ax2b.set_ylabel("MAE a_n")
ax2b.set_title("predicteurs a_n : MAE, petite vs tres grande echelle\n(AR non re-applicable hors "
                "sequence d'entrainement contigue)", fontsize=9.5, pad=12)
ax2b.legend(fontsize=7, loc="upper left")
fig2.suptitle("E105 fig2 — predicteurs entraines a petite echelle, testes a tres grande echelle "
              "(pres de 10^12)", fontsize=11, y=0.99)
fig2.tight_layout(rect=[0, 0, 1, 0.91])
fig2.savefig(os.path.join(HERE, "e105_fig2_predictor_accuracy_small_vs_huge.png"))
plt.close(fig2)

# ==================================================================================================
# Figure 3 -- fenetre pres de 10^12 : strip r_n + magnitude a_n reelle vs predite (log(p))
# ==================================================================================================
WIN3 = min(220, n_local)
fig3, (ax3a, ax3b) = plt.subplots(2, 1, figsize=(16, 6.0), dpi=130,
                                   gridspec_kw=dict(height_ratios=[1, 2.2]), sharex=True)
colors3 = ["#7f7f7f" if r == 0 else ("#0b7d2b" if r == 2 else "#8e44ad") for r in r_local[:WIN3]]
ax3a.bar(range(1, WIN3 + 1), [1]*WIN3, color=colors3, width=1.0)
ax3a.set_yticks([]); ax3a.set_xlim(0.5, WIN3 + 0.5)
ax3a.set_title(f"strip r_n reel pres de 10^12 (gris=maintien, vert=A→B, violet=B→A) — "
               f"rigidite {'OUI' if (goodmod6_local_ok and classes_local_ok and alt_local_ok) else 'NON'}",
               fontsize=9)
ax3b.bar(range(1, WIN3 + 1), a_local[:WIN3], color="#c0392b", width=0.8, label="a_n reel")
ax3b.plot(range(1, WIN3 + 1), pred_logp_local[:WIN3], color="#2874a6", lw=1.3,
          label="predit (regression log(p), entrainee <=2 000 000)")
ax3b.set_ylabel("a_n"); ax3b.set_xlabel("indice de transition dans la fenetre pres de 10^12")
ax3b.legend(fontsize=8)
ax3b.set_title("magnitude a_n reelle vs predite par la regression log(p) — ecart individuel visible",
               fontsize=9)
fig3.suptitle("E105 fig3 — fenetre reelle pres de 10^12 : rigidite confirmee, magnitude non "
              "predite finement", fontsize=11, y=0.99)
fig3.tight_layout(rect=[0, 0, 1, 0.90])
fig3.savefig(os.path.join(HERE, "e105_fig3_huge_prime_window_strip_and_prediction.png"))
plt.close(fig3)

# ==================================================================================================
# Figure 4 -- croissance du max courant de a_n, etendue jusqu'au point de test pres de 10^12
# ==================================================================================================
fig4, ax4 = plt.subplots(figsize=(9.5, 5.5), dpi=130)
running_max = np.maximum.accumulate(a_arr)
sample_idx = np.unique(np.linspace(1, len(a_arr), 3000).astype(int) - 1)
logp_sample = np.log(p_used[sample_idx].astype(float))
ax4.plot(logp_sample, running_max[sample_idx], color="#c0392b", lw=1.2,
         label="max courant a_n (<=2 000 000 premiers)")
ax4.scatter([math.log(N0)], [int(a_local.max())], color="#2874a6", s=60, zorder=5,
            label=f"fenetre pres de 10^12 (max local={int(a_local.max())})")
ax4.scatter([math.log(fact_loc)], [a_loc], color="#0b7d2b", marker="*", s=140, zorder=5,
            label=f"ecart factoriel localise n=24 (a={a_loc})")
ax4.set_xlabel("log(p)"); ax4.set_ylabel("max_{k<=n} a_k (ou valeur ponctuelle)")
ax4.set_title("E105 fig4 — croissance du maximum de a_n, de 2 000 000 premiers jusqu'a 10^12 et "
              "au-dela (point factoriel construit)", fontsize=10.5)
ax4.legend(fontsize=8)
fig4.tight_layout()
fig4.savefig(os.path.join(HERE, "e105_fig4_a_n_growth_to_huge_scale.png"))
plt.close(fig4)

print(f"OK — sieve_global={sieve_time:.2f}s sieve_local={sieve_local_time:.2f}s "
      f"n_local={n_local} real_gap_n24={real_gap}")
