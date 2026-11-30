"""E301 : classification des théorèmes porteurs de R1–R136 + C126 d'après leur TYPE COMPILÉ (dep_graph.tsv, produit par
DepGraph.lean), puis agrégation par rigidité, graphe R -> R, doublons logiques, cycles d'équivalence.
Catégories (théorème) :
  EQ_RH      : le type contient RiemannHypothesis et un ↔  (caractérisation équivalente à RH)
  RH_CONC    : RiemannHypothesis est la conclusion, sous hypothèses (fermeture conditionnelle)
  RH_HYP     : RiemannHypothesis en hypothèse (conséquence de RH)
  CHAR       : ↔ dont un côté fixe la position radiale (= 1/2, radialFactor = 1, onLine, miroir fixé)
  IDENT      : identifiabilité (mêmes lectures ⟹ même point / même β ; restitution, inversion, unicité)
  CONSTRAINT : conclusion qui borne la position radiale d'un vrai zéro (≤, <, bande) sans la supposer ni supposer RH
  COND       : conclusion radiale sous une hypothèse radiale (ON supposé, β ≤ 1/2 supposé, borne de croissance supposée)
  IDENTITY   : le reste : identité / propriété vraie pour toute position radiale
"""
import json, re, collections, pathlib
here = pathlib.Path(__file__).parent
rows = [l.rstrip("\n").split("\t") for l in open(here / "dep_graph.tsv")]
info = {}
RAD = r"(rZeroRadialPosition|radialFactor|\.re\b|re\s|onLine|OnLine|mirrorMember|TowerSymmetric|InsideField|LocalOnScale|AmplitudeStableSync)"
IDENT_NAMES = re.compile(r"rigid|injective|recover|inversion|identif|unique|no_intruder|contains_member|eq_of|_iff_same|restor|transport_ratio_eq")
def split_conclusion(ty):
    # dernière flèche de premier niveau (approximation : profondeur des parenthèses 0)
    depth = 0; last = -1; i = 0
    while i < len(ty):
        ch = ty[i]
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif depth == 0 and ty.startswith("→", i): last = i
        i += 1
    return (ty[:last], ty[last+1:]) if last >= 0 else ("", ty)
for short, full, kind, usesRH, deps, ty in rows:
    hyp, conc = split_conclusion(ty)
    if kind != "thm":
        cat = "DEF"
    elif usesRH == "true" and "↔" in ty:
        cat = "EQ_RH"
    elif "RiemannHypothesis" in conc and usesRH == "true":
        cat = "RH_CONC"
    elif usesRH == "true":
        cat = "RH_HYP"
    elif "↔" in conc and re.search(RAD, conc) and re.search(r"1 / 2|= 1\b|onLine|OnLine|mirrorMember|TowerSymmetric|LocalOnScale|AmplitudeStableSync|InsideField", conc):
        cat = "CHAR"
    elif IDENT_NAMES.search(short):
        cat = "IDENT"
    elif re.search(r"rZeroRadialPosition|\.re", conc) and re.search(r"[≤<]|1 / 2", conc):
        cat = "COND" if re.search(r"rZeroRadialPosition[^→]*(= 1 / 2|≤|<)|\^|‖", hyp) else "CONSTRAINT"
    else:
        cat = "IDENTITY"
    info[short] = dict(full=full, kind=kind, cat=cat, deps=[d.split(".")[-1] for d in deps.split(",") if d], type=ty)
# --- revue manuelle des cas que la règle de syntaxe classe mal (chaque override est justifié) ---
OVERRIDE = {
 # contraintes RH-free propres à ζ (restreignent les positions des vrais zéros)
 "financing_ledger": ("CONSTRAINT", "β ≤ 1 pour tout vrai zéro (Λ ≥ 0, Chebyshev)"),
 "explicitIndex_re_le_one": ("CONSTRAINT", "Re ρ ≤ 1"),
 "remainderExponent_mem_bracket": ("CONSTRAINT", "θ* ∈ [1/2, 1]"),
 "mirror_pair_exponent_le_remainderExponent": ("CONSTRAINT", "max(β, 1−β) ≤ θ* (lecture du pôle) ; θ* inconnu"),
 "passage_entry_radial_le_half": ("CONSTRAINT", "arrivée d'un passage qui monte : β ≤ 1/2 (ordre + miroir)"),
 "high_member_mirror_low_precedes": ("CONSTRAINT", "côté haut exclu au passage qui monte"),
 "second_member_not_high": ("CONSTRAINT", "deuxième membre non haut"),
 "arrival_radial_le_fiber": ("CONSTRAINT", "arrivée = membre de β minimale de sa fibre"),
 "nontrivial_of_zero_im_pos": ("CONSTRAINT", "zéro de hauteur > 0 dans la bande"),
 "zetaZeroMultiplicity_conj": ("CONSTRAINT", "symétrie de multiplicité"),
 "zetaZeroMultiplicity_zetaReflect": ("CONSTRAINT", "symétrie de multiplicité"),
 "zetaZeroMultiplicity_mirrorPoint": ("CONSTRAINT", "symétrie de multiplicité"),
 "mirrorPoint_nontrivial": ("CONSTRAINT", "miroir = vrai zéro"),
 "lowCount_eq_highCount": ("CONSTRAINT", "bas ↔ hauts en bijection"),
 "upperCount_eq_on_add_two_low": ("CONSTRAINT", "N = N₀ + 2W"),
 "first_three_canonical_onLine": ("COND", "trois premiers ON sous valeurs de comptage (certifiées ailleurs)"),
 "completedZeta_real_onLine": ("CONSTRAINT", "Λ réelle sur la ligne"),
 "onLine_member_of_sign_change": ("CONSTRAINT", "existence d'un zéro ON par changement de signe"),
 # reclassements
 "energyRatio_flat_iff": ("CHAR", "transport plat ⟺ même β"),
 "junction_vertical_vertical": ("COND", "hypothèse « q monte » ⟺ arrivée ON (no_translation_iff_next_winds)"),
 "mirrorLoop_offLine": ("IDENTITY", "propriété de tout point hors ligne"),
 "off_debt_visible_in_exponent": ("CHAR", "contraposée d'un sens de RH ⟺ θ* = 1/2"),
 "off_forces_regime_entry": ("IDENTITY", "structure d'ordre, vraie dans tout monde"),
 "off_identity_not_erased": ("IDENT", "unicité spectrale"),
 "ownCellIncrement_abs_ge": ("IDENTITY", "borne individuelle, toute β"),
 "passage_history_step": ("IDENTITY", "comptage des membres"),
 "passage_prime_tower_bond": ("IDENTITY", "liaison de rang, toute β"),
 "prisoner_exponent_le": ("COND", "hypothèse TowerPrisoner"),
 "referenceCross_sign_changes": ("IDENTITY", "signe oscillant, toute β"),
 "regimeWitness_fixed_exponent_escapes": ("COUNTERMODEL", "monde témoin"),
 "regimeWitness_regime_changes": ("COUNTERMODEL", "monde témoin"),
 "regime_entry_diagonal": ("CONSTRAINT", "jonction V→H : β < 1/2 ≤ β_e (classement des passages)"),
 "rescaledTower_eq": ("IDENTITY", "forme normale"),
 "tower_le_iff_parameters": ("IDENTITY", "comparaison de paramètres"),
 "transition_kinematics_by_configuration": ("IDENTITY", "registre par configuration"),
 "c126_holds_any_radial": ("IDENTITY", "C126 vraie pour toute β"),
 "engagedBreakWorld_line_then_twins": ("COUNTERMODEL", "monde témoin"),
 "shiftedCompleted_one_sub": ("COUNTERMODEL", "Λ(s−δ)Λ(s+δ) : équation fonctionnelle, zéros hors ligne"),
 "reducedContactSystem_not_identifying": ("COUNTERMODEL", "β = 1/4 satisfait le système réduit"),
 "renewal_not_forced_by_parameters": ("COUNTERMODEL", "contrats de paramètres satisfaits à hauteur gardée"),
 "gap_signature_constraint_vacuous": ("IDENTITY", "tout écart accepte toute β"),
 "replacement_not_reconstruct": ("IDENT", "unicité : un remplacement ne reconstruit pas"),
 "insertTwo_not_reconstruct": ("IDENT", "unicité : une insertion ne reconstruit pas"),
 "localOnScale_closes": ("COND", "hypothèse LocalOnScale ⟺ β = 1/2 (contient la conclusion)"),
 "amplitudeStableSync_closes": ("COND", "hypothèse AmplitudeStableSync ⟺ β_l = β_e (contient la conclusion)"),
 "tail_window_increment_bound": ("CONSTRAINT", "queue ≤ budget·(a+b), exposant 1, toute β ≤ 1"),
 "followingSum_norm_le_budget_linear": ("CONSTRAINT", "queue ≤ budget·x, exposant 1"),
 "lowCount_eq_zero_of_count_step": ("COND", "hypothèse de pas de comptage < 2"),
 "riemannHypothesis_of_counting": ("RH_CONC", "saturation ∧ prolongement ⟹ RH"),
 "prime_blocks_iff_zero_free": ("CHAR", "blocs premiers d exposant 1+θ ⟺ bande sans zéro (θ > 1/2)"),
 "remainder_growth_of_zero_free": ("COND", "bande sans zéro supposée ⟹ croissance du reste"),
}
for k, (c, why) in OVERRIDE.items():
    if k in info:
        info[k]["cat"] = c; info[k]["why"] = why
json.dump(info, open(here / "theorem_classes.json", "w"), ensure_ascii=False, indent=1)
print(collections.Counter(v["cat"] for v in info.values()))
