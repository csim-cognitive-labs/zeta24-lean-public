import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

age=json.load(open('prime_grammar_age_prediction_results.json'))['intervals']
dwell=json.load(open('prime_grammar_dwell_results.json'))
labels=['1 million','100 millions','10 milliards','1 000 milliards','100 000 milliards']
x=np.arange(len(labels))
switch=[r['switch_probability']*100 for r in age]
run=[(r['dwell_by_state']['1']['mean_run_primes']+r['dwell_by_state']['5']['mean_run_primes'])/2 for r in dwell]
haz_near=[dwell[0]['switch_hazard_by_run_age'][str(k)]['switch_probability']*100 for k in range(1,6)]
haz_far=[dwell[-1]['switch_hazard_by_run_age'][str(k)]['switch_probability']*100 for k in range(1,6)]
trans=['1→1\nrester','1→5\nsortir','5→1\nsortir','5→5\nrester']
near=[dwell[0]['gap_by_transition'][k]['mean_gap_over_log_address'] for k in ['1->1','1->5','5->1','5->5']]
far=[dwell[-1]['gap_by_transition'][k]['mean_gap_over_log_address'] for k in ['1->1','1->5','5->1','5->5']]
auc=[r['switch_prediction_chronological_split']['state_plus_age_auc'] for r in age]

plt.rcParams['font.family']='DejaVu Sans'
fig=plt.figure(figsize=(16,10),dpi=160)
fig.patch.set_facecolor('#f7f3ea')
gs=fig.add_gridspec(2,3,height_ratios=[1,1],hspace=.42,wspace=.28,left=.055,right=.975,top=.80,bottom=.09)
fig.suptitle("L'horloge de grammaire des nombres premiers",fontsize=27,fontweight='bold',color='#17324f',y=.975)
fig.text(.5,.918,"Deux états, 1 et 5 modulo 6  •  quatre transitions  •  une mémoire d'âge",ha='center',fontsize=15,color='#5a4632')

# Panel A switch relaxation
ax=fig.add_subplot(gs[0,0]); ax.set_facecolor('white')
ax.plot(x,switch,marker='o',lw=3,color='#b5522d')
ax.axhline(50,color='#17324f',ls='--',lw=1.5)
ax.text(4.02,50.25,'sans mémoire : 50 %',fontsize=9,color='#17324f',ha='right')
for i,v in enumerate(switch): ax.annotate(f'{v:.1f} %',(i,v),textcoords='offset points',xytext=(0,8),ha='center',fontsize=10,fontweight='bold')
ax.set_xticks(x); ax.set_xticklabels(labels,rotation=24,ha='right',fontsize=9)
ax.set_ylim(49,58.5); ax.set_ylabel('changer d’état (%)'); ax.set_title('1. Loin, la grammaire se relâche\nmais lentement',fontsize=14,fontweight='bold',color='#17324f')
ax.grid(axis='y',alpha=.18)

# Panel B dwell
ax=fig.add_subplot(gs[0,1]); ax.set_facecolor('white')
ax.plot(x,run,marker='o',lw=3,color='#28705f')
ax.axhline(2,color='#17324f',ls='--',lw=1.5)
ax.text(4.02,2.015,'sans mémoire : 2 premiers',fontsize=9,color='#17324f',ha='right')
for i,v in enumerate(run): ax.annotate(f'{v:.2f}',(i,v),textcoords='offset points',xytext=(0,8),ha='center',fontsize=10,fontweight='bold')
ax.set_xticks(x); ax.set_xticklabels(labels,rotation=24,ha='right',fontsize=9)
ax.set_ylim(1.68,2.08); ax.set_ylabel('premiers dans un état'); ax.set_title('2. On reste plus longtemps\ndans chaque état',fontsize=14,fontweight='bold',color='#17324f')
ax.grid(axis='y',alpha=.18)

# Panel C hazard
ax=fig.add_subplot(gs[0,2]); ax.set_facecolor('white')
ages=np.arange(1,6)
ax.plot(ages,haz_near,marker='o',lw=3,color='#b5522d',label='près : 1 million')
ax.plot(ages,haz_far,marker='o',lw=3,color='#28705f',label='loin : 100 000 milliards')
ax.set_xticks(ages); ax.set_xlabel('âge dans l’état : premiers déjà passés')
ax.set_ylabel('probabilité de sortir (%)'); ax.set_ylim(51,64)
ax.set_title('3. Plus on est resté,\nplus on risque de sortir',fontsize=14,fontweight='bold',color='#17324f')
ax.legend(fontsize=8.5,frameon=True,loc='lower right'); ax.grid(axis='y',alpha=.18)
for i,v in enumerate(haz_near): ax.annotate(f'{v:.1f}',(ages[i],v),xytext=(0,7),textcoords='offset points',ha='center',fontsize=9)
for i,v in enumerate(haz_far): ax.annotate(f'{v:.1f}',(ages[i],v),xytext=(0,-14),textcoords='offset points',ha='center',fontsize=9)

# Panel D durations
ax=fig.add_subplot(gs[1,0]); ax.set_facecolor('white')
xx=np.arange(4); w=.36
ax.bar(xx-w/2,near,w,color='#b5522d',label='près')
ax.bar(xx+w/2,far,w,color='#28705f',label='loin')
ax.axhline(1,color='#17324f',ls='--',lw=1.2)
ax.set_xticks(xx); ax.set_xticklabels(trans,fontsize=10)
ax.set_ylim(.75,1.18); ax.set_ylabel('durée moyenne / horloge des premiers')
ax.set_title('4. Les transitions ont\nune durée orientée',fontsize=14,fontweight='bold',color='#17324f')
ax.legend(fontsize=9,frameon=False); ax.grid(axis='y',alpha=.18)
for i,v in enumerate(near): ax.text(i-w/2,v+.015,f'{v:.2f}',ha='center',fontsize=9)
for i,v in enumerate(far): ax.text(i+w/2,v+.015,f'{v:.2f}',ha='center',fontsize=9)

# Panel E AUC
ax=fig.add_subplot(gs[1,1]); ax.set_facecolor('white')
ax.plot(x,auc,marker='o',lw=3,color='#6b4c9a')
ax.axhline(.5,color='#17324f',ls='--',lw=1.5)
ax.text(4.02,.501,'hasard : 0,500',fontsize=9,color='#17324f',ha='right')
for i,v in enumerate(auc): ax.annotate(f'{v:.3f}'.replace('.',','),(i,v),xytext=(0,8),textcoords='offset points',ha='center',fontsize=10,fontweight='bold')
ax.set_xticks(x); ax.set_xticklabels(labels,rotation=24,ha='right',fontsize=9)
ax.set_ylim(.495,.53); ax.set_ylabel('prédiction de la sortie, AUC')
ax.set_title('5. L’âge prédit la sortie\nsurtout près, encore loin',fontsize=14,fontweight='bold',color='#17324f')
ax.grid(axis='y',alpha=.18)

# Panel F verdict
ax=fig.add_subplot(gs[1,2]); ax.axis('off')
ax.add_patch(plt.Rectangle((0,0),1,1,transform=ax.transAxes,facecolor='#17324f',edgecolor='none'))
text=("VERDICT\n\n"
"L’âge est une horloge de sortie.\n"
"Il aide à prédire quand elle\n"
"quitte un état.\n\n"
"En revanche, transition connue,\n"
"l’âge ne prédit presque pas\n"
"la durée du prochain écart.\n\n"
"Elle sait depuis combien\n"
"de temps elle est là.\n"
"Elle ne dit pas encore combien\n"
"durera le pas suivant.")
ax.text(.07,.94,text,transform=ax.transAxes,va='top',ha='left',fontsize=11.8,linespacing=1.35,color='white',fontweight='bold')

fig.text(.055,.025,'Fenêtres de 2 millions, de 1 million à 100 000 milliards. Durées normalisées par l’horloge naturelle des premiers. Résultat empirique, pas une preuve de RH.',fontsize=10,color='#5a4632')
plt.savefig('infographie_horloge_grammaire_premiers.png',facecolor=fig.get_facecolor())
print('saved')
