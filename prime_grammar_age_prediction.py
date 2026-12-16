import json, math
import numpy as np
from collections import Counter

rng=np.random.default_rng(20261215)

def base_primes(limit):
    sieve=bytearray(b'\x01')*(limit+1); sieve[0:2]=b'\x00\x00'
    for i in range(2,int(limit**0.5)+1):
        if sieve[i]: sieve[i*i:limit+1:i]=b'\x00'*((limit-i*i)//i+1)
    return [i for i,v in enumerate(sieve) if v]

def segmented_primes(low,high):
    if low%2==0: low+=1
    size=(high-low+1)//2
    is_prime=bytearray(b'\x01')*size
    for p in base_primes(int(high**0.5)+1):
        if p==2: continue
        start=max(p*p,((low+p-1)//p)*p)
        if start%2==0: start+=p
        idx=(start-low)//2
        if idx<size: is_prime[idx:size:p]=b'\x00'*((size-1-idx)//p+1)
    return np.array([low+2*i for i,v in enumerate(is_prime) if v],dtype=np.int64)

def run_ages(states):
    ages=np.empty(len(states),dtype=np.int64); age=1; ages[0]=1
    for i in range(1,len(states)):
        age=age+1 if states[i]==states[i-1] else 1
        ages[i]=age
    return ages

def auc(y,score):
    # Mann-Whitney with ties via ranks
    order=np.argsort(score); ranks=np.empty(len(score),dtype=float); ranks[order]=np.arange(1,len(score)+1)
    # average ties
    s=score[order]; i=0
    while i<len(s):
        j=i+1
        while j<len(s) and s[j]==s[i]: j+=1
        if j>i+1: ranks[order[i:j]]=ranks[order[i:j]].mean()
        i=j
    pos=y==1; neg=~pos
    return float((ranks[pos].sum()-pos.sum()*(pos.sum()+1)/2)/(pos.sum()*neg.sum()))

def categorical_mean_predict(train_cat,train_y,test_cat,global_mean):
    pred=np.full(len(test_cat),global_mean,dtype=float)
    for c in np.unique(train_cat):
        pred[test_cat==c]=train_y[train_cat==c].mean()
    return pred

def categorical_prob_predict(train_cat,train_y,test_cat,global_p):
    pred=np.full(len(test_cat),global_p,dtype=float)
    for c in np.unique(train_cat):
        m=train_cat==c
        pred[test_cat==c]=(train_y[m].sum()+1)/(m.sum()+2)  # Laplace
    return np.clip(pred,1e-9,1-1e-9)

def analyze(low,width=2_000_000):
    primes=segmented_primes(low,low+width)
    states=(primes%6).astype(np.int64)
    ages=run_ages(states)
    # transition i: from prime i to i+1; age is age at prime i
    cur=states[:-1]; nxt=states[1:]; age=ages[:-1]
    age_bucket=np.minimum(age,5)
    gaps=np.diff(primes).astype(float)
    logaddr=math.log(low+width/2)
    y_gap=np.log(gaps/logaddr)
    switch=(cur!=nxt).astype(float)
    type_code=(cur==5).astype(int)*2+(nxt==5).astype(int)  # 0:1->1 1:1->5 2:5->1 3:5->5
    type_names=['1->1','1->5','5->1','5->5']
    split=len(y_gap)//2
    # Gap prediction chronological split
    pred_type=categorical_mean_predict(type_code[:split],y_gap[:split],type_code[split:],y_gap[:split].mean())
    cat_age=type_code*5+(age_bucket-1)
    pred_type_age=categorical_mean_predict(cat_age[:split],y_gap[:split],cat_age[split:],y_gap[:split].mean())
    def mse(y,p): return float(np.mean((y-p)**2))
    def r2(y,p): return float(1-np.sum((y-p)**2)/np.sum((y-y.mean())**2))
    # Switch prediction
    state_code=(cur==5).astype(int)
    p_state=categorical_prob_predict(state_code[:split],switch[:split],state_code[split:],switch[:split].mean())
    cat_state_age=state_code*5+(age_bucket-1)
    p_state_age=categorical_prob_predict(cat_state_age[:split],switch[:split],cat_state_age[split:],switch[:split].mean())
    def logloss(y,p): return float(-np.mean(y*np.log(p)+(1-y)*np.log(1-p)))
    def brier(y,p): return float(np.mean((y-p)**2))
    # Partial correlation age capped with log gap, residualized by transition type
    age_cap=np.minimum(age,8).astype(float)
    y_res=y_gap.copy(); a_res=age_cap.copy()
    for c in range(4):
        m=type_code==c; y_res[m]-=y_gap[m].mean(); a_res[m]-=age_cap[m].mean()
    partial_corr=float(np.corrcoef(a_res,y_res)[0,1])
    # Permutation control: shuffle age within transition type
    null=[]
    idx_by_type=[np.where(type_code==c)[0] for c in range(4)]
    for _ in range(500):
        a_perm=np.empty_like(age_cap)
        for idx in idx_by_type:
            a_perm[idx]=rng.permutation(age_cap[idx])
        ar=a_perm.copy()
        for c,idx in enumerate(idx_by_type): ar[idx]-=a_perm[idx].mean()
        null.append(np.corrcoef(ar,y_res)[0,1])
    null=np.array(null)
    perm_p=float((1+np.sum(np.abs(null)>=abs(partial_corr)))/(len(null)+1))
    # Mean normalized gap by age bucket within each transition type
    gap_by_type_age={}
    for c,name in enumerate(type_names):
        gap_by_type_age[name]={}
        for b in range(1,6):
            m=(type_code==c)&(age_bucket==b)
            gap_by_type_age[name][str(b)]={
                'count':int(m.sum()),
                'mean_gap_over_log_address':float(np.mean(gaps[m]/logaddr)) if m.sum() else None,
                'mean_log_normalized_gap':float(np.mean(y_gap[m])) if m.sum() else None,
            }
    # Hazard age1 vs age>=3, shuffled-state control preserving state counts and gaps order irrelevant
    hazard_age1=float(switch[age==1].mean())
    hazard_age_ge3=float(switch[age>=3].mean())
    binary=(states==5).astype(np.int8)
    null_hazard_diff=[]
    for _ in range(200):
        shuffled=rng.permutation(binary)
        # run ages vectorized
        change=np.empty(len(shuffled),dtype=bool); change[0]=True; change[1:]=shuffled[1:]!=shuffled[:-1]
        last_change=np.maximum.accumulate(np.where(change,np.arange(len(shuffled)),0))
        shuffled_ages=np.arange(len(shuffled))-last_change+1
        shuffled_switch=(shuffled[:-1]!=shuffled[1:]).astype(float)
        sa=shuffled_ages[:-1]
        null_hazard_diff.append(shuffled_switch[sa>=3].mean()-shuffled_switch[sa==1].mean())
    null_hazard_diff=np.array(null_hazard_diff)
    hazard_diff=hazard_age_ge3-hazard_age1
    hazard_perm_p=float((1+np.sum(np.abs(null_hazard_diff)>=abs(hazard_diff)))/(len(null_hazard_diff)+1))
    return {
        'low':low,'width':width,'prime_count':int(len(primes)),'log_address':logaddr,
        'switch_probability':float(switch.mean()),
        'hazard_age1':hazard_age1,'hazard_age_ge3':hazard_age_ge3,
        'hazard_difference_age_ge3_minus_age1':float(hazard_diff),
        'shuffled_state_control_hazard_difference_mean':float(null_hazard_diff.mean()),
        'shuffled_state_control_hazard_difference_sd':float(null_hazard_diff.std(ddof=1)),
        'shuffled_state_control_p_two_sided':hazard_perm_p,
        'gap_prediction_chronological_split':{
            'target':'log(gap/log(address))',
            'type_only_mse':mse(y_gap[split:],pred_type),'type_only_r2':r2(y_gap[split:],pred_type),
            'type_plus_age_bucket_mse':mse(y_gap[split:],pred_type_age),'type_plus_age_bucket_r2':r2(y_gap[split:],pred_type_age),
            'r2_gain_age':r2(y_gap[split:],pred_type_age)-r2(y_gap[split:],pred_type),
            'mse_reduction_fraction':float((mse(y_gap[split:],pred_type)-mse(y_gap[split:],pred_type_age))/mse(y_gap[split:],pred_type)),
        },
        'switch_prediction_chronological_split':{
            'state_only_logloss':logloss(switch[split:],p_state),'state_plus_age_logloss':logloss(switch[split:],p_state_age),
            'logloss_gain_age':logloss(switch[split:],p_state)-logloss(switch[split:],p_state_age),
            'state_only_brier':brier(switch[split:],p_state),'state_plus_age_brier':brier(switch[split:],p_state_age),
            'state_only_auc':auc(switch[split:],p_state),'state_plus_age_auc':auc(switch[split:],p_state_age),
        },
        'partial_correlation_age_capped8_log_gap_given_transition_type':partial_corr,
        'permutation_age_within_type_null_sd':float(null.std(ddof=1)),
        'permutation_age_within_type_p_two_sided':perm_p,
        'gap_by_transition_type_and_age_bucket':gap_by_type_age,
    }

results=[]
for low in [10**6,10**8,10**10,10**12,10**14]:
    print('interval',low,flush=True)
    r=analyze(low); results.append(r)
    print(json.dumps({k:r[k] for k in ['low','hazard_difference_age_ge3_minus_age1','shuffled_state_control_p_two_sided','partial_correlation_age_capped8_log_gap_given_transition_type','permutation_age_within_type_p_two_sided','gap_prediction_chronological_split','switch_prediction_chronological_split']},indent=2))
# Relaxation fit switch excess vs 1/log address
x=np.array([1/r['log_address'] for r in results]); y=np.array([r['switch_probability']-0.5 for r in results])
A=np.vstack([x,np.ones_like(x)]).T; coef,res,_,_=np.linalg.lstsq(A,y,rcond=None)
pred=A@coef; r2=float(1-np.sum((y-pred)**2)/np.sum((y-y.mean())**2))
fit={'switch_excess_vs_inverse_log_address':{'slope':float(coef[0]),'intercept':float(coef[1]),'r2':r2,'x':x.tolist(),'y':y.tolist(),'predicted':pred.tolist()}}
out={'intervals':results,'relaxation_fit':fit}
with open('prime_grammar_age_prediction_results.json','w') as f: json.dump(out,f,indent=2)
print('FIT',fit)
