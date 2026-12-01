"""E301 : figure du graphe des rigidités (couleur = classe, arêtes = dépendances Lean réelles)."""
import csv, pathlib, networkx as nx, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
here = pathlib.Path(__file__).parent
rows = list(csv.DictReader(open(here / "rigidity_classes.csv")))
COL = {"contrainte indépendante": "#2a9d8f", "caractérisation ⟺ RH": "#e63946", "caractérisation (⟺ β = 1/2)": "#f4a261",
       "identifiabilité": "#457b9d", "identité universelle": "#c8c8c8", "conditionnel (hypothèse radiale)": "#e9c46a",
       "fermeture conditionnelle": "#9d4edd", "contre-modèle": "#6c757d", "observation / externe (aucun théorème)": "#ffffff",
       "conséquence de RH": "#b5838d", "définition": "#eeeeee"}
G = nx.DiGraph()
for r in rows: G.add_node(r["id"], c=r["classe"])
for line in open(here / "rigidity_graph.dot"):
    if "->" in line:
        a, b = [x.strip().strip('"') for x in line.split("[")[0].split("->")]
        G.add_edge(a, b)
pos = nx.spring_layout(G, seed=3, k=0.55)
fig, ax = plt.subplots(figsize=(15, 11))
nx.draw_networkx_edges(G, pos, ax=ax, alpha=0.35, arrowsize=7, width=0.7, edge_color="#555")
nx.draw_networkx_nodes(G, pos, ax=ax, node_size=230, node_color=[COL[G.nodes[n]["c"]] for n in G],
                       edgecolors="#333", linewidths=0.6)
nx.draw_networkx_labels(G, pos, ax=ax, font_size=6)
counts = {}
for r in rows: counts[r["classe"]] = counts.get(r["classe"], 0) + 1
for k, v in sorted(counts.items(), key=lambda x: -x[1]):
    ax.scatter([], [], c=COL[k], edgecolors="#333", s=60, label=f"{k} ({v})")
ax.legend(loc="lower left", fontsize=8, frameon=False)
ax.set_title("E301 — rigidités R1–R136, C126 et contexte du but :399 : dépendances Lean réelles "
             "(arête A → B : un théorème de A utilise un théorème de B)", fontsize=10)
ax.axis("off"); fig.tight_layout(); fig.savefig(here / "figures" / "E301_graphe_rigidites.png", dpi=130)
print("ok", G.number_of_nodes(), G.number_of_edges())
