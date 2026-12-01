#!/usr/bin/env python3
"""E361: les 99 raccords, contextes et tests de composition."""
import json, random
from pathlib import Path
R=Path(__file__).resolve().parent; d=json.loads((R/'e358_results.json').read_text()); W=d['windows']
out=[]
for i in range(len(W)-1):
    a,b=W[i],W[i+1]; left=b['boundary_context']['left12']; right=a['boundary_context']['right12']; z=left+right
    crossing={str(l):[','.join(map(str,z[k:k+l])) for k in range(12-l+1,12)] for l in range(2,13)}
    rng=random.Random(361+i); controls=[]
    for rep in range(64):
        x=left[:]; y=right[:]; rng.shuffle(x); rng.shuffle(y)
        controls.append({'boundary_pair':[x[-1],y[0]],'crossing_2':x[-1:]+y[:1]})
    out.append({'boundary':i+1,'crossing_patterns':crossing,
                'observed_pair':[left[-1],right[0]],'controls':controls,
                'control_type':'réordonnement des contextes; fréquences locales conservées, ordre détruit'})
result={'experiment':'E361','boundary_count':len(out),'boundaries':out,
        'status':'aucune contrainte de raccord au-delà de la compatibilité modulo six démontrée'}
(R/'e361_results.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
(R/'e361_boundary_composition.md').write_text('# E361 — frontières\n\n'
 'Les 99 frontières sont reconstruites avec les 12 symboles de contexte de chaque côté. '
 'Les témoins réordonnent ces contextes et ne constituent pas des témoins arithmétiques.\n')
print(json.dumps({'boundaries':len(out)}))
