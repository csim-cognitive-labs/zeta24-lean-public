#!/usr/bin/env python3
"""build_comparison.py — results_comparison.csv : ancien résultat (E345/E346 archivés), nouveau résultat, différence, justification."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
rows = ["experiment,key,old,new,diff,justification"]
for f in ("e345_recomputed/comparison_rows.json", "e346_recomputed/comparison_rows.json"):
    for r in json.loads((HERE / f).read_text()):
        rows.append(",".join(str(r[k]).replace(",", ";") for k in ("experiment", "key", "old", "new", "diff", "justification")))
# conclusions (statut)
concl = [
    ("E346", "conclusion: aucune loi de collaboration bilatérale", "CONTRE-EXEMPLE", "SUSPENDUE (portée : régression linéaire sur les apports exacts)", "≠", "protocole corrigé : relations à chercher dans le système stable puis transport ; non démontré"),
    ("E346", "conclusion: contributions voisines sans relation", "CONTRE-EXEMPLE", "MESURE limitée à la régression", "≠", "dérive de phase linéaire = relation exacte du système stable ; transport des signes mesuré 121–123/128"),
    ("E346", "conclusion: contacts ne discriminent pas les régimes", "THÉORÈME COMPILÉ (général)", "THÉORÈME COMPILÉ, portée limitée aux marges testées", "≠", "0/220 marges reste vrai ; généralité retirée"),
    ("E346", "conclusion: stabilité ON non transmissible", "CONTRE-EXEMPLE", "NON ÉTABLI", "≠", "les paires miroirs sont comparées objet par objet ; aucune loi testée dans le système stable"),
    ("E345", "conclusion: aucune loi de raccordement bilatéral indépendante", "négatif", "exploratoire non concluante", "≠", "les figures 1–2 d'E345 mélangeaient contribution exacte et Tour ; identités et 640 apports conservés"),
    ("E345", "signe de d_ij par la phase", "623/640 (phase 'de la Tour')", "623/640 phase de la DENSITÉ exacte ; 327/640 avec la phase du mode Q", "=", "objet précisé : la phase lue est celle de dS/du (nulle), pas celle de Q (−arg ρ)"),
    ("E346", "C.min_delta_beta_to_close", "50.71 (marge vers la Tour suivante seule)", "voir ligne numérique", "", "min des deux côtés sur le même domaine [2, p_129]"),
]
for c in concl:
    rows.append(",".join(x.replace(",", ";") for x in c))
(HERE / "results_comparison.csv").write_text("\n".join(rows) + "\n")
print(len(rows) - 1, "lignes")
