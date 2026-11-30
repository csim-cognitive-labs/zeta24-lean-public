# E31 — Préenregistrement : audit exact des bornes historiques

Date : 2026-08-24  
Objet : décider si les bornes déjà prouvées dans le projet ferment la contradiction OFF, sans sommation expérimentale, lissage, approximation ni effacement des quatre membres.

## Porteur conservé

Le zéro hors ligne est traité comme un quartet distinct :

- `rho`
- `conj(rho)`
- `1-rho`
- `1-conj(rho)`

Aucune paire n'est substituée au quartet. Aucune contribution n'est fusionnée. La tour n'est pas utilisée comme source arithmétique indépendante : elle transporte le défaut radial déjà présent.

## Hypothèses testées

- **H31-A** — La borne barycentrique stricte du demi-plan droit est une borne prouvée et indépendante, mais elle ne peut fermer la contradiction que si son membre droit est une grandeur première indépendante du support hors ligne.
- **H31-B** — La borne d'énergie normalisée de fenêtre est prouvée, mais elle ne peut fermer la contradiction que si elle fournit une coercivité du porteur zéro sur le même objet, sans supposer une borne ponctuelle de type RH.
- **H31-C** — `PrimeChannelEnergyBounded` et `TowerTransportBounded` ferment immédiatement le défaut radial, mais sont recevables seulement si elles sont dérivées indépendamment de la criticalité.
- **H31-D** — Le pont Chebyshev–Mellin est prouvé ; il ferme RH seulement si sa source `ChebyshevExponentFamily` est déjà prouvée indépendamment.
- **H31-E** — La croissance exacte du mode OFF et sa persistance dans la tour ferment la contradiction seulement si une loi première indépendante interdit la compensation sur le même canal total.
- **H31-F** — Une borne de bande, une borne locale finie ou la borne de correction `psi-theta` ne remplacent pas une borne critique uniforme du porteur isolé.

## Critère de succès

La contradiction est fermée uniquement si une chaîne entièrement prouvée fournit simultanément :

1. le quartet OFF distinct et son défaut radial strictement positif ;
2. son transport exact jusqu'à un observable arithmétique des premiers ;
3. une borne supérieure indépendante sur ce même observable et le même domaine ;
4. une incompatibilité stricte entre la croissance OFF et cette borne ;
5. aucune prémisse équivalente à RH, aucune hypothèse de non-compensation, aucune agrégation destructive.

Sinon, le verdict est `CONTRADICTION_NOT_CLOSED`, avec localisation exacte du maillon manquant.
