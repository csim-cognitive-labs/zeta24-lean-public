"""E301 : agrégation par rigidité (R1–R136 + C126 + contexte du but :399), graphe R -> R depuis les dépendances Lean
réelles, doublons, cycles, hypothèses qui contiennent la conclusion. Sorties : rigidity_classes.csv, rigidity_graph.dot,
graph_summary.json."""
import json, csv, collections, pathlib
here = pathlib.Path(__file__).parent
R = json.load(open(here / "rigidities.json"))
T = json.load(open(here / "theorem_classes.json"))
C126_EXTRA = ["localSynchronization", "localResidual_eq_tail", "local_contribution_rigidity", "rigidity_identifies_any_radial",
              "density_radial_injective", "radial_inversion_two_points", "localOnScale_iff", "localOnScale_closes",
              "local_on_law_iff_riemannHypothesis", "c126_holds_any_radial", "countingGapTerm_mirror_pair",
              "countingGapTerm_radial_hasDerivAt", "contact_vs_densitySignChange", "prime_gap_synchronization"]
for r in R:
    if r["id"] == "C126":
        r["lean"] = sorted(set(r["lean"]) | set(C126_EXTRA))
CTX = [l.strip() for l in open(here / "lean_names_ctx.txt") if l.strip()]
R.append(dict(id="CTX399", sem="Faits du contexte du but :399 non rattachés à une rigidité numérotée", math="", lean=CTX,
              statut="", dep_rh=""))
LABEL = {"CONSTRAINT": "contrainte indépendante", "EQ_RH": "caractérisation ⟺ RH", "CHAR": "caractérisation (⟺ β = 1/2)",
         "IDENT": "identifiabilité", "IDENTITY": "identité universelle", "COND": "conditionnel (hypothèse radiale)",
         "RH_CONC": "fermeture conditionnelle", "RH_HYP": "conséquence de RH", "COUNTERMODEL": "contre-modèle",
         "DEF": "définition"}
PRIO = ["CONSTRAINT", "EQ_RH", "CHAR", "RH_CONC", "RH_HYP", "COND", "IDENT", "COUNTERMODEL", "IDENTITY", "DEF"]
owner = collections.defaultdict(set)
for r in R:
    for n in r["lean"]:
        if n in T: owner[n].add(r["id"])
rows = []; edges = collections.Counter()
for r in R:
    cats = collections.Counter(T[n]["cat"] for n in r["lean"] if n in T)
    nd = {c: k for c, k in cats.items() if c != "DEF"} or dict(cats)
    main = min(nd, key=lambda c: (-nd[c], PRIO.index(c))) if nd else None  # pluralité, départage par PRIO
    if main is None:
        main_label = "observation / externe (aucun théorème)"
    else:
        main_label = LABEL[main]
    for n in r["lean"]:
        if n not in T: continue
        for d in T[n]["deps"]:
            for o in owner.get(d, ()):
                if o != r["id"]: edges[(r["id"], o)] += 1
    rows.append(dict(id=r["id"], classe=main_label, composition="; ".join(f"{LABEL[c]}×{k}" for c, k in cats.most_common()),
                     n_thm=sum(cats.values()), statut_inventaire=r["statut"][:60],
                     exclut_premiere_arrivee_off="non", sem=r["sem"][:140]))
with open(here / "rigidity_classes.csv", "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
# doublons logiques : même type compilé sous deux noms ; rigidités partageant tous leurs théorèmes
bytype = collections.defaultdict(list)
for n, v in T.items():
    if v["kind"] == "thm": bytype[v["type"]].append(n)
dup_types = [v for v in bytype.values() if len(v) > 1]
shared = collections.defaultdict(list)
for r in R:
    key = tuple(sorted(n for n in r["lean"] if n in T))
    if key: shared[key].append(r["id"])
dup_rig = [v for v in shared.values() if len(v) > 1]
multi_owner = {n: sorted(o) for n, o in owner.items() if len(o) > 1}
# hypothèses qui contiennent la conclusion : COND/RH_CONC dont l'hypothèse est caractérisée par un théorème CHAR / EQ_RH
circular = {n: T[n].get("why", "") for n in T if T[n]["cat"] in ("COND", "RH_CONC")}
# composantes fortement connexes du graphe R
adj = collections.defaultdict(set)
for (a, b) in edges: adj[a].add(b)
index = {}; low = {}; st = []; on = set(); sccs = []; c = [0]
import sys; sys.setrecursionlimit(10000)
def sc(v):
    index[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
    for w in adj[v]:
        if w not in index: sc(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], index[w])
    if low[v] == index[v]:
        comp = []
        while True:
            w = st.pop(); on.discard(w); comp.append(w)
            if w == v: break
        if len(comp) > 1: sccs.append(sorted(comp))
for r in R:
    if r["id"] not in index: sc(r["id"])
summary = dict(
    rigidites=len(R), theoremes=len(T),
    classes=collections.Counter(x["classe"] for x in rows),
    classes_theoremes=collections.Counter(LABEL[v["cat"]] for v in T.values()),
    aretes=len(edges), cycles_R=sccs, doublons_types=dup_types, rigidites_doublons=dup_rig,
    theoremes_partages=len(multi_owner), hypotheses_contenant_la_conclusion=circular,
    equivalents_RH=[n for n in T if T[n]["cat"] == "EQ_RH"],
    contraintes_independantes={n: T[n].get("why", "") for n in T if T[n]["cat"] == "CONSTRAINT"})
json.dump(summary, open(here / "graph_summary.json", "w"), ensure_ascii=False, indent=1)
COL = {"contrainte indépendante": "#2a9d8f", "caractérisation ⟺ RH": "#e63946", "caractérisation (⟺ β = 1/2)": "#f4a261",
       "identifiabilité": "#457b9d", "identité universelle": "#cfcfcf", "conditionnel (hypothèse radiale)": "#e9c46a",
       "fermeture conditionnelle": "#e76f51", "contre-modèle": "#8d99ae", "observation / externe (aucun théorème)": "#ffffff",
       "conséquence de RH": "#b5838d", "définition": "#eeeeee"}
with open(here / "rigidity_graph.dot", "w") as f:
    f.write("digraph R {\n rankdir=LR; node [shape=box, style=filled, fontsize=9];\n")
    for x in rows:
        f.write(f' "{x["id"]}" [fillcolor="{COL[x["classe"]]}", tooltip="{x["classe"]}"];\n')
    for (a, b), k in edges.items():
        f.write(f' "{a}" -> "{b}" [penwidth={min(3, 0.5 + 0.3 * k):.1f}];\n')
    f.write("}\n")
print(json.dumps({k: summary[k] for k in ["rigidites", "theoremes", "classes", "aretes", "cycles_R", "rigidites_doublons", "theoremes_partages"]}, ensure_ascii=False, indent=1, default=str))
print("doublons de type:", summary["doublons_types"])
