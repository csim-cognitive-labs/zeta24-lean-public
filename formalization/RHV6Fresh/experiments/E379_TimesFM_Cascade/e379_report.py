#!/usr/bin/env python3
"""E379 — agrégation : gain TimesFM avec covariables vs sans, par décalage, par fenêtre, avec témoins ; comparaison au jumeau OLS et aux références (zéro, dernier point).
Gain relatif g_s = (MAE_nocov − MAE_cov)/MAE_nocov, apparié par origine ; IC bootstrap 95 % sur la moyenne des différences appariées."""
import json, numpy as np, pathlib, collections
HERE=pathlib.Path(__file__).resolve().parent; R=json.loads((HERE/'e379_timesfm_results.json').read_text())['rows']
rng=np.random.default_rng(7)
def key(r): return (r['win'],r['target'],r['witness'],r['shift'])
G=collections.defaultdict(list)
for r in R: G[key(r)].append(r)
def paired(win,tgt,wit,s):
    a=sorted(G[(win,tgt,'real',None)],key=lambda r:r['origin']); b=sorted(G.get((win,tgt,wit,s),[]),key=lambda r:r['origin'])
    if not b: return None
    d=np.array([x['mae_tf']-y['mae_tf'] for x,y in zip(a,b)]); base=np.mean([x['mae_tf'] for x in a])
    bs=[rng.choice(d,len(d)).mean() for _ in range(2000)]; ols=np.mean([y['mae_ols'] for y in b]); zero=np.mean([y['mae_zero'] for y in b])
    return {'gain_rel':float(d.mean()/base),'ci95':[float(np.percentile(bs,2.5)/base),float(np.percentile(bs,97.5)/base)],'mae_tf':float(np.mean([y['mae_tf'] for y in b])),'mae_nocov':float(base),'mae_ols_twin':float(ols),'mae_zero':float(zero),'n':len(d)}
OUT={}; wins=sorted({k[0] for k in G}); 
for w in wins:
    for tgt in ('F','G1'):
        for wit in ('real','perm64','cramer'):
            for s in (-5,-2,-1,0,1,2,5):
                p=paired(w,tgt,wit,s)
                if p: OUT[f'{w}|{tgt}|{wit}|{s}']=p
        b=G.get((w,tgt,'real',None))
        if b: OUT[f'{w}|{tgt}|nocov']={'mae_tf':float(np.mean([x['mae_tf'] for x in b])),'mae_zero':float(np.mean([x['mae_zero'] for x in b])),'mae_last':float(np.mean([x['mae_last'] for x in b]))}
(HERE/'e379_aggregate.json').write_text(json.dumps(OUT,indent=1))
print('clé : gain_rel [IC95]  (MAE_tf vs nocov | OLS | zéro)')
for k,v in OUT.items():
    if 'gain_rel' in v: print(f"{k:24s} {v['gain_rel']:+.4f} [{v['ci95'][0]:+.4f},{v['ci95'][1]:+.4f}]  {v['mae_tf']:.4f} vs {v['mae_nocov']:.4f} | ols {v['mae_ols_twin']:.4f} | zero {v['mae_zero']:.4f}")
    else: print(f"{k:24s} tf {v['mae_tf']:.4f} zero {v['mae_zero']:.4f} last {v['mae_last']:.4f}")
