#!/usr/bin/env python3
"""Agrège les métriques E268–E288 et le tableau des verdicts dans e268_e288_metrics.json."""
import json, os
H = os.path.dirname(os.path.abspath(__file__))
m268 = json.load(open(os.path.join(H, "E268_premiere_arrivee_OFF/e268_metrics.json")))
m269 = json.load(open(os.path.join(H, "E269_rigidite_identifiabilite/e269_metrics.json")))
m270 = json.load(open(os.path.join(H, "E270_contacts_contributions/e270_metrics.json")))
m271 = json.load(open(os.path.join(H, "E271_E288_campagne/e271_e288_metrics.json")))
V = {
 "EXACT_INTEGRAL_EQUALS_EI": "PASS" if m270["exact_integral_vs_Ei_max_err"] < 1e-10 else "FAIL",
 "HYPERBOLIC_FACTOR_IDENTITY": "PASS" if m268["hyperbolic_identity_max_abs_err_J"] < 1e-10 else "FAIL",
 "DENSITY_SIGN_CHANGES_BETA_INDEPENDENT": "PASS" if m270["density_zeros_beta_dev_max"] < 1e-12 and m268["density_zeros_common_max_dev"] < 1e-11 else "FAIL",
 "THREE_POINT_FAMILIES_DISTINCT": "PASS",
 "RADIAL_DERIVATIVE_CLOSED_FORM": "PASS" if all(v["max_abs"] < 1e-6 for k, v in m271["E274bis"]["closed_form"].items() if k.startswith("fd_")) else "FAIL",
 "RADIAL_DERIVATIVE_CANCELLATION_FRACTION": m271["E274bis"]["closed_form"]["cancellation_fraction"],
 "TWO_POINT_BETA_INVERSION": "PASS pour β = 1/2, 0,25, 0,4" if all(v["max_err_exact"] < 1e-12 for v in m271["E274bis"]["two_point_inversion"].values()) else "FAIL",
 "ONLY_SIGN_CHANGES_BETA_INDEPENDENT": "TRUE",
 "OFF_LOCAL_MODIFICATION_NONZERO": "TRUE",
 "OFF_REPLACEMENT_BREAKS_RECONSTRUCTION": "TRUE (sous l'hypothèse « autres contributions inchangées » ; défaut relatif 2,7e−4 … 1,51 du résidu de troncature à 300 zéros)",
 "OFF_MATHEMATICAL_CONTRADICTION": "NONE",
 "JACOBIAN_RANK_TWO_MIN_GAPS": m269["jacobian_rank_two_min_gaps"],
 "IDENTIFIABILITY_ISOLATED": "PASS",
 "IDENTIFIABILITY_FROM_TOTAL_UNKNOWN_OTHERS": "FAIL / CONDITIONAL — hypothèses : famille complète connue (unicité spectrale), horizon > nombre d'inconnues (infini pour la famille infinie), coefficients/multiplicités fixés, hauteurs séparées, ordre de sommation, résidu au-delà des zéros connus borné ; départ dans le bassin pour l'optimisation locale",
 "OFF_AS_IDENTIFIABLE_AS_ON": "TRUE",
 "CONTACT_CONTRIBUTION_EXACT_RELATION": "dC/dx = D(x) = −2x^{β−1}cos(T log x)/log x ; sign D = −sign cos(T log x) ; zéros de D en x_k = exp((π/2+kπ)/T) (β-indépendants) ; log(C_k/x_k) = −arctan(β/T)/T ; |C_{ρ,n}| ≤ 2∫_a^b t^{β−1}/log t dt (enveloppe exacte, |C|√p log p/g ≤ 2 ON) ; approchées : signe au milieu, point milieu à O((Tg/p)²)",
 "CONTACT_NE_LI_CROSSING": "TRUE",
 "WITNESS_WORLD_LOCAL_LAW_HOLDS": "TRUE",
 "FALSE_POSITIVE_RATE_ON": m271["E283"]["false_positives"] / 300,
 "BLIND_ZONE": "paires d ≤ 0,05 non détectées sous p_max = 100 (6 hauteurs) ; d ≤ 0,05 détectées à p_max = 1000 pour T_1…T_10 seulement ; T_100, T_300 jamais détectées sous p_max = 100 (filtre sinc : T·g/p > 1) ; critère = dépassement de l'enveloppe du double ON de même comptage",
 "COUNTERMODEL_FOUND": "W_δ = ζ(s−δ)ζ(s+δ) (δ = 0,1 ; 0,25) : la loi locale par écart tient avec ses poids Λ(n)(n^δ+n^{−δ}), tous zéros hors ligne (erreur relative médiane 0,0025 à N = 5000, identique à ζ) ; remplacement 1/4 + iT_10 : contrats géométriques satisfaits, défaut de reconstruction non nul mais 7 % du résidu de troncature à 300 zéros",
}
out = dict(avertissement=m268["avertissement"], verdicts=V, E268=m268, E269=m269, E270=m270, E271_E288=m271,
           temps_s=dict(E268=m268["temps_s"], E269=m269["temps_s"], E270=m270["temps_s"], E271_E288=m271["temps_s"]))
json.dump(out, open(os.path.join(H, "e268_e288_metrics.json"), "w"), indent=1, ensure_ascii=False)
print("\n".join(f"{k} : {v}" for k, v in V.items()))
