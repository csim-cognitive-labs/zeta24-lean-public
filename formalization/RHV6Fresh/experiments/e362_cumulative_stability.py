#!/usr/bin/env python3
"""E362: supports et graphes recalculés aux horizons cumulés."""
import json
from pathlib import Path
from collections import Counter
R=Path(__file__).resolve().parent; d=json.loads((R/'e358_results.json').read_text()); W=d['windows']
rows=[]
for k in range(1,len(W)+1):
    block=W[:k]; fam=Counter(); edges=Counter(); pats={str(l):set() for l in range(2,13)}
    for w in block:
        fam.update(w['families']); edges.update(w['meta_patterns']['compositions_2'])
        for l in pats: pats[l].update(w['patterns'][l])
    rows.append({'horizon_gaps':5000*k,'windows':k,'family_counts':dict(fam),
                 'family_frequencies':{x:v/(5000*k) for x,v in fam.items()},
                 'pattern_supports':{l:len(v) for l,v in pats.items()},
                 'composition_support':len(edges),'composition_edges':dict(edges),
                 'sample_train_support_at_50':None})
train=set(W[0]['meta_patterns']['compositions_2'])
for x in rows: x['sample_train_support_at_50']=len(set().union(*(set(w['meta_patterns']['compositions_2']) for w in W[:min(x['windows'],50)])))
out={'experiment':'E362','horizons':rows,'selected_horizons':[5000,10000,15000,20000,50000,100000,250000,500000],
     'status':'stabilité cumulative descriptive; les supports sont observés, non universalisés'}
(R/'e362_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps({'horizons':len(rows)}))
