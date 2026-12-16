"""Attaque 07 : membre prisonnier ENTRE deux Tours voisines (precedente et
suivante). Pas seulement membre bas prisonnier / horizon (attaque 02),
pas seulement place contacts TowerRoom (attaque 03).

Question : un sandwich entre voisines -- ordinal, corde, moyenne
geometrique, ou paye par l'ecart entre voisines -- donne-t-il un cap
sur la somme / RMS des autres Tours ? Et pour un membre OFF entre deux
voisines ON en hauteur, combien de temps (en x) le sandwich tient-il ?

Local, aucun push, aucune claim RH, pas de route spectrale.
Donnees reelles : uniquement les agregats audites de
~/workspace/zeta24-tower-wrap-caps/results.json (poids variance
w_k = 2/(1/4+gamma_k^2), amplitude RMS a_k = sqrt(w_k)).
Le reste : contre-modeles abstraits + modele asymptotique etiquete
(espacement moyen RvM 2*pi/log(T/2pi)), jamais presente comme mesure.
"""
import json, math, os

out = {}
src = json.load(open(os.path.expanduser(
    "~/workspace/zeta24-tower-wrap-caps/results.json")))
maxr = src["max_other_amplitude_over_first"]      # w2/w1 = 0.4524 (max autre)
sumw = src["sum_amplitudes_others200_over_first"]  # sum_{2..200} w_k/w1
out["audited"] = {
    "w2_over_w1_max_other": maxr,
    "sum_w_others200_over_w1": sumw,
    "sumsq_a_others_over_a1sq": (src["others_rms"] / src["first_rms"]) ** 2,
    "first_rms": src["first_rms"], "others_rms": src["others_rms"],
}

# --- A. Sandwich ordinal / corde (convexe) / log-convexe : aucun cap.
# a_k = k^-p satisfait, pour tout interieur k : a_{k+1} < a_k < a_{k-1}
# (sandwich strict), a_k <= (a_{k-1}+a_{k+1})/2 (sous la corde, convexe),
# a_k^2 <= a_{k-1} a_{k+1} (log-convexe). Verification numerique k=2..5000,
# puis sommes : p=1/4 somme des carres diverge, p=1 somme diverge.
def check_power(p, kmax=5000):
    a = [0.0] + [k ** -p for k in range(1, kmax + 2)]
    sand = all(a[k + 1] < a[k] < a[k - 1] for k in range(2, kmax))
    chord = all(a[k] <= (a[k - 1] + a[k + 1]) / 2 + 1e-15
                for k in range(2, kmax))
    geo = all(a[k] ** 2 <= a[k - 1] * a[k + 1] * (1 + 1e-12)
              for k in range(2, kmax))
    return sand, chord, geo

out["power_law_neighbor_prisons"] = {}
for p in (0.25, 0.5, 1.0):
    sand, chord, geo = check_power(p)
    entry = {"sandwich_strict": sand, "below_chord": chord,
             "log_convex": geo}
    for n in (200, 10000, 1000000):
        entry[f"sum_n{n}"] = sum(k ** -p for k in range(1, n + 1))
        entry[f"sumsq_n{n}"] = sum(k ** (-2 * p) for k in range(1, n + 1))
    out["power_law_neighbor_prisons"][str(p)] = entry

# Constante : sandwich avec egalites, somme = n, RMS = sqrt(n).
out["constant_sandwich"] = {str(n): {"sum": n, "rms": math.sqrt(n)}
                            for n in (200, 10000)}

# --- B. Corde renversee (concave, a_k >= moyenne des voisines) : trop forte.
# Les chutes d_k = a_k - a_{k+1} sont croissantes ; si d_1 > 0 et a >= 0,
# la chaine meurt en au plus a_1/d_1 pas. Reel w : d_1/w_1 = 1 - 0.4524.
d1 = 1.0 - maxr
out["reverse_chord"] = {
    "d1_over_w1": d1,
    "max_chain_length_if_concave": 1.0 + 1.0 / d1,  # w_n <= w1-(n-1)d1
    "actual_chain_length": 200,
}

# --- C. Log-concave (a_k^2 >= a_{k-1} a_{k+1}) : cap exponentiel, mais faux.
# Ratios r_k = a_{k+1}/a_k decroissants ; r_1 = q < 1 => somme <= a1 q/(1-q)
# pour les autres. Reel w : q = w2/w1 = 0.4524 => borne 0.826 << 3.208.
# Reel a (RMS) : q_a = sqrt(0.4524), somme des carres des autres
# <= q_a^2/(1-q_a^2) = 0.826 << 3.621 mesure. Falsifie par les agregats.
out["log_concave_falsified"] = {
    "bound_sum_w_others": maxr / (1 - maxr),
    "actual_sum_w_others200": sumw,
    "bound_sumsq_a_others": maxr / (1 - maxr),
    "actual_sumsq_a_others": out["audited"]["sumsq_a_others_over_a1sq"],
    "ratio_actual_over_bound_w": sumw / (maxr / (1 - maxr)),
}

# --- D. Prison payee par l'ecart entre voisines (la seule qui telescope) :
# w_k <= C (w_{k-1} - w_{k+1}) pour k=2..199
#   => sum_{2..199} w_k <= C [(w1+w2) - (w199+w200)] <= C (w1+w2).
# Agregats : sum_{2..199} >= 3.208 - 0.4524, w1+w2 <= 1.4524 w1
#   => C >= 1.897 deja a 200 Tours. Et C doit croitre : modele ON
# w ~ 2/T^2, espacement moyen RvM, ratio w_k/(w_{k-1}-w_{k+1})
#   ~ T log(T/2pi)/(8 pi) -> infini.
sum_interior_lb = sumw - maxr
out["gap_paid"] = {
    "sum_interior_2_199_lower_bound_over_w1": sum_interior_lb,
    "telescoping_rhs_max_over_w1": 1 + maxr,
    "C_needed_at_200_at_least": sum_interior_lb / (1 + maxr),
    "model_ratio_w_over_neighbor_gap": {
        str(T): T * math.log(T / (2 * math.pi)) / (8 * math.pi)
        for T in (50, 100, 320, 1000, 10000)},
}
# Formes a un seul cote : w_k <= C(w_k - w_{k+1}) ou w_k <= C(w_{k-1}-w_k)
# forcent un ratio <= C/(C+1) uniforme : exponentiel, meme falsification
# que C ci-dessus (aucun ratio uniforme < 1 ne survit a sum = 3.208
# avec premier ratio 0.4524 : il faudrait q/(1-q) >= 3.208, q >= 0.762,
# alors que le premier pas reel vaut 0.4524 et un cap uniforme devrait
# aussi s'appliquer... attention : q uniforme est un plafond de ratio,
# le premier pas 0.4524 <= q est compatible ; ce qui est falsifie c'est
# q = premier ratio. On consigne donc le q uniforme minimal compatible.)
out["uniform_ratio_needed"] = {
    "q_min_for_sum_w_3.208": sumw / (1 + sumw),
    "first_step_actual": maxr,
    "note": "un plafond uniforme q>=0.762 n'est pas falsifie par "
            "l'agregat seul ; il l'est asymptotiquement car le ratio "
            "voisin ON tend vers 1 (voir E).",
}

# --- E. Ratio voisin rho_k = 1 - c/k : seuil exact du cap.
# Produit telescopique ~ k^-c. Sandwich strict + ratio < 1 a chaque pas
# pour tout c > 0, mais somme capee ssi c > 1, somme des carres capee
# ssi c > 1/2. Le reel ON : a_k ~ (log k)/(2 pi k) (c -> 1 pour a,
# c -> 2 pour w) : le cap vient du comptage des hauteurs, pas du sandwich.
out["ratio_threshold"] = {}
for c in (0.25, 0.5, 1.0):
    a, prod = 1.0, []
    s1 = s2 = 0.0
    for k in range(2, 1000001):
        a *= (1 - c / k)
        s1 += a; s2 += a * a
        if k in (200, 10000, 1000000):
            prod.append((k, a, s1, s2))
    out["ratio_threshold"][str(c)] = {
        f"n{k}": {"a_n": av, "sum_others": sv, "sumsq_others": qv}
        for k, av, sv, qv in prod}

# --- F. Membre OFF entre voisines ON en hauteur : fenetre finie en x.
# Hauteur T, voisines gamma- < T < gamma+, beta = 1/2 +/- delta.
# Amplitude RMS ratio vs voisine de hauteur g :
#   x^{+/-delta} * sqrt((1/4+g^2)/(1/4+T^2))   (formule attaque 02).
# Membre haut : toujours > voisine suivante (x>1), <= precedente
#   seulement si x <= s_-^{1/delta}, s_- = sqrt((1/4+T^2)/(1/4+g-^2)).
# Membre bas : toujours < precedente, >= suivante seulement si
#   x <= s_+^{1/delta}, s_+ = sqrt((1/4+g+^2)/(1/4+T^2)).
# Les deux naissent dans le sandwich a x=1 (ordre des hauteurs pur)
# et en sortent par des murs opposes. Largeur log x* = log(s)/delta.
# s -> 1 quand T grandit (voisines relatives proches) : la fenetre
# s'effondre a delta fixe, reste immense a delta -> 0. Aucun uniforme.
g1, g2 = 14.134725141734693, 21.022039638771554  # 1er/2e zero (attaque 02)
s_k2 = math.sqrt((0.25 + g2**2) / (0.25 + g1**2))
out["off_between_neighbors"] = {
    "k2_actual_s_prev": s_k2,
    "k2_log10_xstar_by_delta": {
        str(d): math.log10(s_k2) / d for d in (0.25, 0.1, 0.01, 0.001)},
    "model_mean_spacing": {},
    "escape_ratio_vs_prev_at_x1e7_delta0.01": {},
}
for T in (50, 100, 320, 1000):
    spacing = 2 * math.pi / math.log(T / (2 * math.pi))  # RvM moyen, modele
    prev, nxt = T - spacing, T + spacing
    s_prev = math.sqrt((0.25 + T**2) / (0.25 + prev**2))
    s_next = math.sqrt((0.25 + nxt**2) / (0.25 + T**2))
    out["off_between_neighbors"]["model_mean_spacing"][str(T)] = {
        "spacing": spacing, "s_prev": s_prev, "s_next": s_next,
        "log10_xstar_upper_by_delta": {
            str(d): math.log10(s_prev) / d for d in (0.1, 0.01, 0.001)},
        "log10_xstar_lower_by_delta": {
            str(d): math.log10(s_next) / d for d in (0.1, 0.01, 0.001)},
    }
    # a x = 10^7 (fenetre mesuree attaque axe reel), delta = 0.01 :
    # ratio membre haut / precedente = exp(delta log x - log s_prev)
    out["off_between_neighbors"]["escape_ratio_vs_prev_at_x1e7_delta0.01"][
        str(T)] = math.exp(0.01 * math.log(1e7) - math.log(s_prev))
out["off_between_neighbors"]["escape_ratio_vs_prev_at_x1e7_delta0.01"][
    "k2_T21_actual_prev"] = math.exp(0.01 * math.log(1e7) - math.log(s_k2))

# Seuil de hauteur : sandwich membre haut tenu a x fixe ssi
# delta log x <= log s_prev ~ 2 pi/(T log(T/2pi)) (modele).
# x=1e7, delta=0.01 : T log(T/2pi) <= 2pi/(0.01*log 1e7) ~ 39.
rhs = 2 * math.pi / (0.01 * math.log(1e7))
lo, hi = 7.0, 1000.0
for _ in range(80):
    mid = (lo + hi) / 2
    if mid * math.log(mid / (2 * math.pi)) < rhs:
        lo = mid
    else:
        hi = mid
out["off_between_neighbors"]["height_threshold_x1e7_delta0.01_model"] = {
    "rhs_T_log_T_over_2pi": rhs, "T_threshold_approx": lo}

json.dump(out, open(os.path.join(os.path.dirname(__file__),
                                 "results.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
