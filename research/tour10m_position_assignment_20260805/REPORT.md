# Tour 10M — rapport : aucune règle canonique de position avec les objets actuels

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

## 1. Proposition locale examinée

Existe-t-il, sur le domaine exact déjà retrouvé, une règle déterministe et canonique qui
assigne les membres ordonnés de la constellation à des positions distinctes de l'histoire des
premiers, en n'utilisant que les écarts, les transitions, les patterns, les familles, les
entrées, les sorties, l'ordre et la densité globale ?

## 2. Décision

```text
DECISION = C_AUCUNE_ASSIGNATION_EXACTE_AVEC_LES_OBJETS_ACTUELS
SURVIVANTES_TOUS_PREFIXES = []
```

## 3. Premières différences exactes, par règle

Domaine exact retrouvé : 47 positions. Tailles de préfixe : 5, 10, 15, 20, 30, 40, 46.

| Règle | non définie | non injective | ordre non conservé | non exacte |
|---|---|---|---|---|
| ordre, décalage 0 | — | — | — | **0** |
| ordre, décalage 1 | — | — | — | **5** |
| ordre, décalage 2 | 45 | — | — | **0** |
| ordre, décalage 3 | 44 | — | — | **4** |
| densité globale par hauteur | — | **6** | **6** | **6** |
| position première la plus proche | — | **2** | **2** | **0** |
| famille de l'écart interne | **2** | — | 6 | **0** |

Trois règles survivent au préfixe 5 et aucune au préfixe 10. La survie au préfixe 5 est un
effet de troncature, non un acquis.

## 4. La dichotomie exacte observée

Le résultat n'est pas un simple échec : il a une forme précise et reproductible.

- Les règles qui SONT injectives et conservent l'ordre sont celles fondées sur le seul ordre.
  Elles ne reproduisent exactement AUCUN objet de l'histoire des premiers : leur première
  différence exacte apparaît à la position 0, 4 ou 5.
- Les règles qui pourraient porter un contenu arithmétique — densité globale par hauteur,
  position première la plus proche, famille de l'écart interne — ne sont PAS injectives :
  elles envoient des membres distincts sur une même position de l'histoire des premiers, dès
  la position 2 ou 6.

Autrement dit : l'injectivité ne vient que de l'ordre, qui ne porte aucun contenu
arithmétique ; le contenu arithmétique ne vient que des placements par grandeur, qui ne sont
pas injectifs.

**Aucun objet parmi les écarts, les transitions, les patterns, les familles, les entrées, les
sorties, l'ordre et la densité globale ne porte la position à la fois injectivement et
exactement.**

En particulier, la densité globale par hauteur cesse d'être injective à la position 6. Elle ne
porte pas la position. La poser comme mécanisme de placement aurait introduit exactement le
raccord à démontrer.

## 5. Contrôles négatifs

Les mêmes règles, inchangées, ont été appliquées à des constellations contenant des membres
hors de la ligne critique, fabriquées uniquement comme contrôles négatifs.

```text
CONTROLES_NEGATIFS_SURVIVANTES = [ordre_decalage_0, ordre_decalage_2]
```

Ces deux règles échouent sur la constellation des vrais zéros et survivent sur des
constellations fabriquées. Le critère d'exactitude testé ne distingue donc pas la présence de
membres hors de la ligne critique, et ne va pas dans le sens attendu. Il ne peut porter aucune
décision.

## 6. Portée exacte

Cette expérience est finie. Elle porte sur sept règles canoniques et sur le domaine exact
retrouvé de 47 positions.

Elle établit : sur ce domaine, aucune des règles testées n'est simultanément définie,
injective, conservatrice de l'ordre et exacte.

Elle n'établit pas : qu'aucune règle n'existe. Elle écarte la famille testée et identifie la
raison structurelle de l'échec, énoncée au paragraphe 4.

## 7. Conséquence sur le plan

L'assignation étiquetée des positions premières aux membres distincts ne peut pas être
construite à partir des objets actuels. Le raccord doit être reformulé : l'objet cherché doit
être déterminé par l'histoire des premiers, dépendre du membre, et NE PAS exiger une
assignation injective des membres aux positions premières.

L'information sémantique manquante est nommée exactement : un placement canonique qui soit à
la fois injectif sur les membres et porteur de contenu arithmétique. Aucun objet autorisé ne
la porte aujourd'hui.

```text
DENSITE_GLOBALE_PORTE_LA_POSITION = false
ASSIGNATION_INJECTIVE_ET_EXACTE_TROUVEE = false
RIEMANN_HYPOTHESIS_PROVED = false
TERMINAL_THEOREM_EVALUATION = NOT_RUN
```
