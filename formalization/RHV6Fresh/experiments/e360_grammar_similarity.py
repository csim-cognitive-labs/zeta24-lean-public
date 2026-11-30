#!/usr/bin/env python3
"""E360: similarités support/distribution entre toutes les fenêtres."""
import json, math
from pathlib import Path
from collections import Counter
R=Path(__file__).resolve().parent; d=json.loads((R/'e358_results.json').read_text()); W=d['windows']
def js(a,b):
    keys=set(a)|set(b); sa=sum(a.values()) or 1; sb=sum(b.values()) or 1
    p={k:a.get(k,0)/sa for k in keys}; q={k:b.get(k,0)/sb for k in keys}; m={k:(p[k]+q[k])/2 for k in keys}
    def kl(x): return sum(x[k]*math.log(x[k]/m[k],2) for k in keys if x[k])
    return (kl(p)+kl(q))/2
def tv(a,b):
    keys=set(a)|set(b); sa=sum(a.values()) or 1; sb=sum(b.values()) or 1
    return .5*sum(abs(a.get(k,0)/sa-b.get(k,0)/sb) for k in keys)
def support(row, kind):
    if kind=='patterns': return {w for l in row['patterns'].values() for w in l}
    if kind=='meta': return set(row['meta_patterns']['repeated_words'])
    if kind=='trans': return set(row['transitions'])
    return set(row['families'])
def counts(row,kind):
    if kind=='patterns': return Counter({l:sum(v[0] for v in row['patterns'][l].values()) for l in row['patterns']})
    if kind=='meta': return Counter(row['meta_patterns']['repeated_words'])
    if kind=='trans': return Counter(row['transitions'])
    return Counter(row['families'])
def jac(a,b): return len(a&b)/len(a|b) if a|b else 1
prepared={}
for kind in ('patterns','families','meta','trans'):
    prepared[kind]=[(support(w,kind),counts(w,kind)) for w in W]
mat={}
for kind in ('patterns','families','meta','trans'):
    mat[kind]=[]
    for i,a in enumerate(W):
        row=[]
        for j,b in enumerate(W):
            sa,ca=prepared[kind][i]; sb,cb=prepared[kind][j]
            row.append({'jaccard':jac(sa,sb),'js':js(ca,cb),'total_variation':tv(ca,cb)})
        mat[kind].append(row)
out={'experiment':'E360','window_count':len(W),'matrices':mat,
     'rule_support_matrix':[[jac(support(a,'trans'),support(b,'trans')) for b in W] for a in W],
     'status':'mesures finies; les fréquences sont séparées des supports et aucune stabilité universelle n est inférée'}
(R/'e360_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(json.dumps({'windows':len(W),'matrices':len(mat)}))
