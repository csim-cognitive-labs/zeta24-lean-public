"""Attaque 2/6 : enchaînement des raccords -> prison globale / plafond somme ?
Contre-modèles abstraits satisfaisant chaque contrainte locale auditée,
plus horizons d'évasion du membre haut d'une paire miroir.
Local, aucun push, aucune claim RH."""
import json, math, os

out = {}

# --- A. Renouvellement : hiérarchie au raccord (arrivée <= départ) mais
#        pas intérieur >= 1 entre raccords (chain_interior_steps_ge_one).
#        a_{k+1} <= r_k * a_k, r_k = 1 + 1/k -> 1, pourtant a_n = n.
a = 1.0; tab = {}
for k in range(1, 100000):
    a *= (1 + 1.0 / k)
    if k + 1 in (10, 100, 1000, 100000):
        tab[k + 1] = a
out["renewal_r_1plus1overk_a_n"] = tab  # a_n = n exactement

# Seuil net : produit borné ssi sum log r_k converge.
p = 1.0
for k in range(1, 100001):
    p *= (1 + 1.0 / k**2)
out["renewal_r_1plus1overk2_product_1e5"] = p
out["renewal_r_1plus1overk2_limit_sinh_pi_over_pi"] = math.sinh(math.pi) / math.pi

# --- B. Prison individuelle parfaite (chaque a_k <= a_1, égalité permise
#        par raccordHierarchy : <=, pas <) : somme et RMS non capées.
out["constant_chain"] = {n: {"sum_over_first": n, "rms_over_first": math.sqrt(n)}
                         for n in (10, 50, 200)}

# Décroissance stricte sans taux : a_k = k^{-1/4}, somme des carrés diverge.
for n in (200, 10000, 1000000):
    s1 = sum(k**-0.25 for k in range(1, n + 1))
    s2 = sum(k**-0.5 for k in range(1, n + 1))
    out[f"strict_decay_k-1/4_n{n}"] = {"sum": s1, "sum_sq": s2, "rms": math.sqrt(s2)}
# a_k = 1/k : somme diverge, somme des carrés converge (distingue les caps).
out["decay_1overk_n1000000"] = {
    "sum": sum(1.0 / k for k in range(1, 1000001)),
    "sum_sq_limit_pi2_over_6": math.pi**2 / 6}

# --- C. Données réelles ON (reprises de zeta24-tower-wrap-caps/results.json)
src = json.load(open(os.path.expanduser(
    "~/workspace/zeta24-tower-wrap-caps/results.json")))
out["actual_on"] = {k: src[k] for k in (
    "max_other_amplitude_over_first", "sum_amplitudes_others200_over_first",
    "others_over_first_rms", "first_rms", "others_rms",
    "guaranteed_horizon_tower2_x")}

# --- D. Horizon d'évasion membre haut : ratio vs 1re Tour ON
#        = x^delta / s, s = sqrt((1/4+g_k^2)/(1/4+g_1^2)); évasion x* = s^{1/delta}
g1, g2 = 14.134725141734693, 21.022039638771554  # hauteurs standard 1er/2e zéro
s2 = math.sqrt((0.25 + g2**2) / (0.25 + g1**2))
out["support_ratio_tower2"] = s2
out["horizon_tower2_by_delta"] = {
    str(d): s2 ** (1.0 / d) for d in (0.49, 0.25, 0.1, 0.05, 0.01, 0.001)}
out["horizon_log10_tower2_by_delta"] = {
    str(d): math.log10(s2) / d for d in (0.01, 0.001, 0.0001)}
# pire cas delta -> 1/2 : horizon garanti s^2 (à comparer 2,209 audité)
out["horizon_worst_case_s2_squared"] = s2**2
# pas d'horizon uniforme : delta = 1/j, horizon = s^j -> infini
out["horizon_no_uniform_delta_1overj_log10"] = {
    str(j): j * math.log10(s2) for j in (10, 100, 1000)}

# --- E. Même hauteur (paire miroir !) : hiérarchie inapplicable,
#        facteur d'injection x^{beta2-beta1} non borné en x.
out["same_height_injection_x_pow_0.2"] = {
    str(x): x**0.2 for x in (10**3, 10**6, 10**12, 10**30)}

# --- F. Multiplicité : contacts/enroulement inchangés, somme x m.
out["multiplicity_sum_over_single"] = {str(m): m for m in (2, 5, 10, 100)}

json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"),
          indent=1)
print(json.dumps(out, indent=1))
