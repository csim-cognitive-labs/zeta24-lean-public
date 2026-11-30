# E234 — sortie

- queue du budget au-delà de T₅₀₀₀ = 5447.9 : 4.537e-04 (estimation externe)
- R − B_d ∈ C_auth sur toutes les fenêtres : |ΔQ_vrai| + |déplacement requis| ≤ budget(T_j)(a + b) : PASS — max 1.193e-01, médiane 1.048e-04 (224 cas)
- le déplacement requis est petit devant la marge démontrée (|ΔB_simple − ΔB_d| / budget(a+b) < 0,1 partout) : PASS — max 8.368e-02
- d = 0.05 : rapport (requis + vrai)/borne : médiane 8.170e-05, max 8.239e-02
- d = 0.1 : rapport (requis + vrai)/borne : médiane 8.479e-05, max 8.405e-02
- d = 0.25 : rapport (requis + vrai)/borne : médiane 1.118e-04, max 9.592e-02
- d = 0.4 : rapport (requis + vrai)/borne : médiane 2.318e-04, max 1.193e-01
- contre-modèle de compensation : queue Q' = Q_vrai + déplacement requis, dans C_auth et restituant exactement R : PASS — aucun théorème démontré n'exclut Q'
- canal de comptage : aucune borne du complément n'est compilée (formule explicite de J absente) ; C_auth = ℝ², la non-compensation n'y est pas formulable
- lecture : C_auth construit depuis les bornes démontrées (exposant 1 de la queue) contient le complément de toute paire testée ; un C_auth excluant la paire exigerait une borne de la queue d'exposant < 1/2 + d (bande sans zéro)
