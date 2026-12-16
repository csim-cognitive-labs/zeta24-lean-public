import json, math, numpy as np
exec(open('prime_grammar_age_prediction.py').read().split('def analyze')[0])

def logloss(y,p): return float(-np.mean(y*np.log(p)+(1-y)*np.log(1-p)))
def brier(y,p): return float(np.mean((y-p)**2))

def analyze(low,width=2_000_000):
    primes=segmented_primes(low,low+width); states=(primes%6).astype(int); ages=run_ages(states)
    gaps=np.diff(primes).astype(float); logaddr=math.log(low+width/2)
    # index i current prime, need previous gap gaps[i-1], predict switch to i+1
    cur=states[1:-1]; prev=states[:-2]; nxt=states[2:]; age=ages[1:-1]; prev_gap=gaps[:-1]/logaddr
    switch=(cur!=nxt).astype(float)
    prev_type=(prev==5).astype(int)*2+(cur==5).astype(int) #0 1->1,1 1->5,2 5->1,3 5->5 ; note age=1 iff prev switch
    # prev gap buckets fixed normalized thresholds
    gap_bucket=np.digitize(prev_gap,[0.25,0.5,0.75,1.0,1.5]) #0..5
    age_bucket=np.minimum(age,5)
    split=len(switch)//2
    def eval_model(cat):
        p=categorical_prob_predict(cat[:split],switch[:split],cat[split:],switch[:split].mean())
        return {'logloss':logloss(switch[split:],p),'brier':brier(switch[split:],p),'auc':auc(switch[split:],p)}
    models={}
    models['state']=eval_model((cur==5).astype(int))
    models['state_prevtype']=eval_model(prev_type) # prevtype includes cur
    models['prevtype_prevgap']=eval_model(prev_type*6+gap_bucket)
    models['prevtype_prevgap_age']=eval_model((prev_type*6+gap_bucket)*5+(age_bucket-1))
    models['state_age']=eval_model((cur==5).astype(int)*5+(age_bucket-1))
    # Clean subset: stayed previous step, age>=2. Compare age2 vs >=3, stratified prevtype stay (0,3) x gap_bucket
    m=age>=2
    # crude
    crude={'n_age2':int((age==2).sum()),'hazard_age2':float(switch[age==2].mean()),'n_age_ge3':int((age>=3).sum()),'hazard_age_ge3':float(switch[age>=3].mean())}
    crude['diff']=crude['hazard_age_ge3']-crude['hazard_age2']
    # stratified standardized diff (weights = stratum total among age>=2)
    strata={}
    wdiff=0; wtot=0; var=0
    for pt in [0,3]:
        for gb in range(6):
            s=m&(prev_type==pt)&(gap_bucket==gb)
            a=s&(age==2); b=s&(age>=3)
            if a.sum()>20 and b.sum()>20:
                d=float(switch[b].mean()-switch[a].mean()); w=int(s.sum())
                strata[f'{pt}_{gb}']={'n':w,'n2':int(a.sum()),'n_ge3':int(b.sum()),'h2':float(switch[a].mean()),'h_ge3':float(switch[b].mean()),'diff':d}
                wdiff+=w*d; wtot+=w
                var+= (w**2)*(switch[a].mean()*(1-switch[a].mean())/a.sum()+switch[b].mean()*(1-switch[b].mean())/b.sum())
    strat_diff=wdiff/wtot; strat_se=math.sqrt(var)/wtot
    # permutation age label (2 vs >=3) within strata, 500
    rng2=np.random.default_rng(20261215+int(math.log10(low)))
    labels=(age>=3).astype(int)
    # precompute stratum indices in subset age>=2
    idx=np.where(m)[0]
    strat_id=prev_type*6+gap_bucket
    groups=[idx[strat_id[idx]==s] for s in np.unique(strat_id[idx])]
    null=[]
    for _ in range(500):
        lab=labels.copy()
        for g in groups: lab[g]=rng2.permutation(lab[g])
        # standardized diff quickly
        wd=0; wt=0
        for pt in [0,3]:
            for gb in range(6):
                s=m&(prev_type==pt)&(gap_bucket==gb); a=s&(lab==0); b=s&(lab==1)
                if a.sum()>20 and b.sum()>20:
                    wd+=s.sum()*(switch[b].mean()-switch[a].mean()); wt+=s.sum()
        null.append(wd/wt)
    null=np.array(null); p=float((1+np.sum(np.abs(null)>=abs(strat_diff)))/501)
    # chronological nested on subset age>=2 only
    # use original order split within subset
    sub_idx=np.where(m)[0]; sp=len(sub_idx)//2; tr,te=sub_idx[:sp],sub_idx[sp:]
    def eval_sub(cat):
        pp=categorical_prob_predict(cat[tr],switch[tr],cat[te],switch[tr].mean())
        return {'logloss':logloss(switch[te],pp),'brier':brier(switch[te],pp),'auc':auc(switch[te],pp)}
    sub_models={
      'prevtype_prevgap':eval_sub(prev_type*6+gap_bucket),
      'prevtype_prevgap_agebucket':eval_sub((prev_type*6+gap_bucket)*5+(age_bucket-1)),
      'prevtype_prevgap_age2vsge3':eval_sub((prev_type*6+gap_bucket)*2+(age>=3).astype(int)),
    }
    return {'low':low,'prime_count':int(len(primes)),'models_all':models,'crude_age_ge2':crude,
            'stratified_diff_age_ge3_minus_age2_given_prevtype_prevgap':strat_diff,'stratified_se_approx':strat_se,
            'permutation_p_two_sided':p,'permutation_null_sd':float(null.std(ddof=1)),'strata':strata,'models_age_ge2_subset':sub_models,
            'note_age1_iff_prev_switch':True}
res=[]
for low in [10**6,10**8,10**10,10**12,10**14]:
    r=analyze(low); res.append(r)
    print(low, 'crude diff',round(r['crude_age_ge2']['diff'],4),'strat diff',round(r['stratified_diff_age_ge3_minus_age2_given_prevtype_prevgap'],4),'se',round(r['stratified_se_approx'],4),'p',r['permutation_p_two_sided'])
    print(' all logloss prevtype+gap',r['models_all']['prevtype_prevgap']['logloss'],'+age',r['models_all']['prevtype_prevgap_age']['logloss'])
    print(' subset logloss base',r['models_age_ge2_subset']['prevtype_prevgap']['logloss'],'+age2vs3',r['models_age_ge2_subset']['prevtype_prevgap_age2vsge3']['logloss'],'+agebucket',r['models_age_ge2_subset']['prevtype_prevgap_agebucket']['logloss'])
json.dump(res,open('prime_age_conditional_results.json','w'),indent=2)

# Simple pooled offset model (one extra parameter) to avoid category overfit
print("\nPOOLED OFFSET")
for low in [10**6,10**8,10**10,10**12,10**14]:
    primes=segmented_primes(low,low+2_000_000); states=(primes%6).astype(int); ages=run_ages(states)
    gaps=np.diff(primes).astype(float); logaddr=math.log(low+1_000_000)
    cur=states[1:-1]; prev=states[:-2]; nxt=states[2:]; age=ages[1:-1]; prev_gap=gaps[:-1]/logaddr
    switch=(cur!=nxt).astype(float); prev_type=(prev==5).astype(int)*2+(cur==5).astype(int)
    gap_bucket=np.digitize(prev_gap,[0.25,0.5,0.75,1.0,1.5]); cat=prev_type*6+gap_bucket
    m=age>=2; idx=np.where(m)[0]; tr,te=idx[:len(idx)//2],idx[len(idx)//2:]
    base_tr={c:switch[tr[cat[tr]==c]].mean() for c in np.unique(cat[tr])}
    # stratified delta on train
    wd=wt=0
    for c in np.unique(cat[tr]):
        a=tr[(cat[tr]==c)&(age[tr]==2)]; b=tr[(cat[tr]==c)&(age[tr]>=3)]
        if len(a)>20 and len(b)>20:
            w=len(a)+len(b); wd+=w*(switch[b].mean()-switch[a].mean()); wt+=w
    delta=wd/wt
    p_base=np.array([base_tr.get(c,switch[tr].mean()) for c in cat[te]])
    # center offset so mean unchanged approx: subtract delta*train share age>=3
    share=(age[tr]>=3).mean(); p_age=np.clip(p_base+delta*((age[te]>=3)-share),1e-9,1-1e-9); p_base=np.clip(p_base,1e-9,1-1e-9)
    print(low,'delta_train',round(float(delta),4),'logloss base',round(logloss(switch[te],p_base),6),'+age offset',round(logloss(switch[te],p_age),6),'gain',round(logloss(switch[te],p_base)-logloss(switch[te],p_age),6))
