import json,math
import numpy as np
g=np.array(json.load(open('gammas200.json')))
w=2/(0.25+g**2); a=np.sqrt(2*w)
phi=np.angle(1/(0.5+1j*g)/(-0.5+1j*g))  # phase 1/(rho(rho-1)) approx sign irrelevant energy
tail_var=0.00413123
out={}
out['budget']={'var200':float(w.sum()),'rms200':float(np.sqrt(w.sum())),'tail_var':tail_var,'total_var':float(w.sum()+tail_var),'total_rms':float(np.sqrt(w.sum()+tail_var))}
for N in [1,5,10,50,100,200]:
 out[f'first{N}']={'rms':float(np.sqrt(w[:N].sum())),'var_share_total':float(w[:N].sum()/(w.sum()+tail_var))}
out['tail_rms']=float(np.sqrt(tail_var))
# far windows S(u), u=log x, windows length L at U far: RMS, max, cancellation |S|/sum|terms|
rng=np.random.default_rng(7)
for U,L in [(16,0.693),(16,7.6),(100,20),(1000,100),(10000,500)]:
 u=np.linspace(U,U+L,20001)
 S=np.cos(np.outer(u,g)+phi)@a
 out[f'window_U{U}_L{L}']={'rms':float(np.sqrt((S**2).mean())),'max':float(np.abs(S).max()),'mean_abs':float(np.abs(S).mean())}
# energy identity cross terms decay: exact window energy via sinc kernel
for L in [0.693,7.6,20,100,500,2000]:
 d=g[:,None]-g[None,:]
 K=np.sinc(d*L/(2*np.pi))  # sin(dL/2)/(dL/2)
 E=float(a@K@a)/2  # approx ignoring sum-freq terms, phases avg
 out[f'energy_kernel_L{L}']={'rms_kernel':float(np.sqrt(max(E,0))),'cross_share':float((E-w.sum())/w.sum())}
# OFF pair injection at T=50 (replace nearest? add pair excess): energy factor cosh(2 delta u) on its w
# excess variance over ON at center u: w_T*(cosh(2 d u)-1), w_T=2/(.25+T^2)
for T in [21.02,50,100,320]:
 wT=2/(0.25+T*T)
 for delta in [0.1,0.01,0.001]:
  # u where excess var = tail var, and = total var (doubling), and RMS exceeds cap 0.215 by 10%
  def u_for(target): return math.acosh(1+target/wT)/(2*delta)
  out[f'off_T{T}_d{delta}']={'w':wT,'u_excess_eq_tail':u_for(tail_var),'u_excess_eq_total':u_for(w.sum()+tail_var)}
# prisoner: lower decays e^{-du}, upper grows; pair energy cosh
for delta in [0.1,0.01]:
 for u in [16,100,1000]:
  out[f'pair_d{delta}_u{u}']={'lower_factor':math.exp(-delta*u),'upper_factor':math.exp(delta*u),'energy_factor_cosh2':math.cosh(2*delta*u)}
# countermodels respecting prisoner/caps individually:
# duplicate first tower m=2: energy var + w1
out['dup_first']={'rms':float(np.sqrt(w.sum()+tail_var+w[0])),'excess_over_identified':float(np.sqrt(w.sum()+tail_var+w[0])-np.sqrt(w.sum()+tail_var))}
# sign-correlated selection m in [0,2] aligned at a far point u0: max pointwise sum
u0=1000.0; terms=a*np.cos(g*u0+phi)
out['sign_aligned_m02_at_u1000']={'baseline_S':float(terms.sum()),'max_m_in_0_2':float(2*np.abs(terms).sum()-0),'sum_abs':float(np.abs(terms).sum())}
# but far-window energy of sign-aligned selection (m_i chosen by sign at u0, fixed): var=sum m_i^2 w_i
m=np.where(terms>0,2.0,0.0)
out['sign_aligned_energy']={'rms':float(np.sqrt((m**2*w).sum()+tail_var))}
print(json.dumps(out,indent=1))
json.dump(out,open('results.json','w'),indent=1)
