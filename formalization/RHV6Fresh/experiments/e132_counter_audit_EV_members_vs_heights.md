# E132 — audit de définitions : que compte EV ? (membres ou hauteurs) — 2026-09-30

Aucune simulation. Lecture du code compilé (rhv3_lean et RHV6Fresh) et des maîtres.

## Les deux compteurs existent déjà, compilés

| Compteur | Définition | Fichier |
|---|---|---|
| n = EV = `nZeroSourceIndex z` | card {membres supérieurs w ≺ z}, ordre (hauteur, position radiale) ; points distincts de ℂ | MemberZeroSourceOccurrence.lean |
| h = `nZeroHeightEventIndex (tZeroHeightEvent z)` | card {hauteurs inhabitées < T(z)} ; « multiplicité en β délibérément quotientée » | HeightEventPrimeGap.lean |

- Occ(z) = P[n(z)] (`nMemberMZOccurrence`), pmin(z) = P[n(z)+1]. La grammaire (`expectedMinimumPrime`, `passage_event_increment`) lit n, jamais h.
- Le canal premier lit les deux de la même façon : `clock_pn_eq`, `clock_ph_eq` (primeAt = fnPrimeAtRank pour tout index, M9a).
- `nZeroMultiplicity` (ordre d'annulation) est un attribut séparé : ni n ni h ne comptent la multiplicité analytique. Aucun lien compilé trouvé entre n et le N(T) de Riemann–von Mangoldt (KadiriZeroCounting.lean est un port P4 sur les ordonnées, non relié à la grammaire).

## Théorèmes compilés qui répondent déjà à la question

- `heightEventIndex_le_sourceIndex` : h ≤ n.
- `off_heightEventIndex_lt_sourceIndex` : un OFF donne w avec h(w) < n(w) (c'est N − D ≥ 1 de la note).
- `off_clock_slip` : Δn = 1, Δh = 0, Δocc > 0, portée S_n inchangée, sur un même record.
- `grammarsAgree_at_iff_onLine_below`, `grammarsAgree_iff_riemannHypothesis`, `occurrences_agree_iff_riemannHypothesis` : n = h partout ⟺ RH.
- `explicitFormula_counts_members` : la formule explicite (ψ) compte les membres ; `explicitSum_reindex_invariant` : elle ne choisit aucun ordre ni aucun compteur.

## Verdict sur le « 1 = 0 »

L'argument exige EV_l = EV_e+1 ⟹ D_l = D_e+1, donc un énoncé indépendant « EV compte les hauteurs ». Il n'existe pas dans le code : EV est défini comme rang de membre. Poser h = n comme loi de la grammaire est exactement `grammarsAgree_iff_riemannHypothesis`, un équivalent de RH (interdit en prémisse). Le compteur analytique standard N(T) compte les zéros individuellement (ρ et 1−ρ̄ séparément), donc du côté de n, pas de h : la densité ne désigne pas h.

Les deux compteurs se séparent exactement au quartet OFF, déjà matérialisé. Cette séparation est un constat, pas une contradiction : le lien à établir reste « quelle loi analytique fait coïncider n et h », i.e. le verrou déjà connu.

RH_FOUND=FALSE.
