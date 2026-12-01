# PLAN TDD — E114 « répulsion inter-Tours » et catalogue des sondes externes — 2026-09-28

Suite de `PLAN_TDD_PROGRESSION_CONTINUE_20260928.md` (compilé : `ContinuousProgression.lean`,
commit `e842e35e`). Demande de l'auteur (2026-09-28) : combiner les acquis (plancher mobile `g_n`,
`ΔΘ_n`, `mirror_translation_lt`, `R_n`) avec une nouvelle piste — une « répulsion » entre Tours
consécutives qui forcerait `T_{n+1} > T_n` pour insérer un nouvel étage, et un audit de la
littérature externe (Montgomery, GUE, nearest-neighbor spacing, Fourier, de Bruijn–Newman, Lehmer,
Hilbert–Pólya, Berry–Keating, Euler–Hadamard hybride) comme catalogue de sondes, jamais de prémisses.

## 0. Ce que la littérature externe apporte, et ce qu'elle n'apporte PAS

Voir le tableau livré dans la réponse (catalogue à 9 pistes). Aucune n'est importée en Lean ; toutes
restent des sondes conceptuelles pour deviner la forme d'un éventuel invariant `J`, jamais des
prémisses de la preuve (discipline §2/§4 de `CLAUDE.md` : aucun énoncé équivalent à RH ne peut être
posé en hypothèse).

## 1. E114 — exécuté (`e114_inter_tower_repulsion_published.py`)

Mesure, sur les zéros ON réels (300 + 5000 hauteurs publiées) et un contrôle OFF à même hauteur :
- `δT_n = T_{n+1} − T_n`, `S_n = δT_n · log(T_n/2π)/(2π)` (normalisation type Montgomery) ;
- les bornes de cellule propres `C_n^+`, `C_{n+1}^-` et leur interaction croisée
  (`C_{n+1}^- < C_n^+` = chevauchement) ;
- le contrôle OFF (`β, T_n` / `1−β, T_n`, même hauteur, `δT_OFF = 0` par construction).

Résultat honnête : `δT_n > 0` certain (calcul consécutif certifié, AUCUNE causalité, §1 de l'audit de
l'auteur) ; `S_n` stable (~1, cohérent avec une normalisation par l'espacement moyen, aucune tendance
en `T` sur 5000 zéros) ; les cellules propres de Tours ON voisines NE se chevauchent PAS
majoritairement (115/299) alors que le contrôle OFF à même hauteur chevauche plus souvent (243/299,
199/299) — différence ALGÉBRIQUE directe de `mirror_translation_lt` (déjà compilé, décalage en
`O(1/T)`), pas un fait nouveau sur les premiers. Aucun candidat `J` séparateur construit.

## 2. Ce que ce plan NE fait PAS (et pourquoi)

- Aucune conjecture externe (Montgomery, GUE, Hilbert–Pólya, Berry–Keating) n'est énoncée en Lean :
  toutes sont hors de la hiérarchie d'autorité (`CLAUDE.md` §2), conjecturales ou statistiques, jamais
  des théorèmes disponibles à composer.
- Le contre-exemple Lehmer (paires de zéros exceptionnellement proches) interdit explicitement de
  chercher une distance minimale absolue `γ_{n+1} − γ_n ≥ c > 0` — exactement l'erreur déjà commise et
  corrigée avec le quantum de phase constant (E112). Le plancher mobile compilé cette session
  (`primeGap_ge_two_of_two_lt`, `phase_increment_ge_height_mul_log_one_add_inv`) reste la seule forme
  légitime de « répulsion » actuellement démontrable : elle se contracte avec le rang, jamais absolue.
- Aucun invariant `J(T_n, T_{n+1}, M_n)` n'est encore formalisé : E114 est une sonde préparatoire,
  pas une cible Lean. Le prochain travail Lean, s'il y en a un, devra partir d'un `J` mesuré
  positif sur ON et non positif sur le contrôle OFF de façon SYSTÉMATIQUE (pas 115/299 vs 243/299,
  qui n'est qu'une tendance) avant toute tentative de compilation.

## 3. Discipline

`main` uniquement. Script exécuté, sortie publiée
(`e114_inter_tower_repulsion_published_output.md`), citée désormais, jamais rejouée. Aucun `sorry`/
`admit`/axiome — aucun fichier Lean créé ce tour, le travail est resté au stade de sonde numérique,
honnêtement rapporté comme tel.
