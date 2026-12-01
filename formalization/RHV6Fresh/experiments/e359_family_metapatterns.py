#!/usr/bin/env python3
"""E359: graphes de composition, sans créer une nouvelle famille canonique."""
import json
from pathlib import Path
from collections import Counter
R=Path(__file__).resolve().parent; d=json.loads((R/'e358_results.json').read_text())
graphs=[]; all_edges=Counter(); all_meta=Counter()
for row in d['windows']:
    e=row['meta_patterns']['compositions_2']; m=row['meta_patterns']['repeated_words']
    all_edges.update(e); all_meta.update(m)
    graphs.append({'window':row['window'],'composition_edges':e,
                   'repeated_meta_patterns':m,
                   'edge_support':sorted(e),'meta_support':sorted(m)})
univ_edges=set(graphs[0]['edge_support'])
for g in graphs[1:]: univ_edges &= set(g['edge_support'])
univ_meta=set(graphs[0]['meta_support'])
for g in graphs[1:]: univ_meta &= set(g['meta_support'])
out={'experiment':'E359','graphs':graphs,'universal_sample_edges':sorted(univ_edges),
     'universal_sample_meta_patterns':sorted(univ_meta),
     'global_edges':all_edges,'global_meta_patterns':all_meta,
     'status':'graphes expérimentaux; universalité signifie présence dans les 100 fenêtres seulement'}
(R/'e359_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
(R/'e359_family_metapatterns.md').write_text('# E359 — familles et méta-patterns\n\n'
 'Les graphes sont des graphes de mots de classes, pas une nouvelle définition canonique de famille. '
 f"Arêtes présentes dans toutes les fenêtres: {len(univ_edges)}; méta-patterns répétés présents dans toutes les fenêtres: {len(univ_meta)}.\n")
print(json.dumps({'windows':len(graphs),'universal_edges':len(univ_edges),'universal_meta':len(univ_meta)}))
