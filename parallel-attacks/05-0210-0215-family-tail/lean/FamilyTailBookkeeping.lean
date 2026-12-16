/- Attaque 5/6 Tours : relation 0,210799 / 0,214944, famille/queue/fenetre.
   Bookkeeping abstrait en entiers mis a l'echelle, aucune claim RH,
   aucune route spectrale. Les chiffres decimaux vivent dans results.json. -/
namespace FamilyTail

/-- Decomposition du deficit de variance : total identifie = mesure + deficit.
    Echelle 1e6 : 46201 = 44436 + 1765 (arrondis du modele). -/
theorem deficit_decomp : 46201 = 44436 + 1765 := by decide

/-- Degenerescence : le meme deficit peut etre porte par la queue seule,
    par la premiere Tour seule, ou par les autres seules. Bookkeeping :
    si deficit = a + b avec a,b >= 0, chaque part est <= deficit, donc
    aucune attribution unique ne suit du seul deficit total. -/
theorem deficit_attribution_not_unique (deficit a b : Int)
    (h : deficit = a + b) (ha : 0 <= a) (hb : 0 <= b) :
    a <= deficit ∧ b <= deficit := by omega

/-- Famille finie monotone : ajouter une Tour de poids positif ne peut
    qu'augmenter le budget partiel, donc l'ecart budget au total ne peut
    que decroitre. Il reste strictement positif tant que la queue l'est. -/
theorem family_gap_pos_of_tail_pos (total part tail : Int)
    (h : total = part + tail) (ht : 0 < tail) : part < total := by omega

/-- Troncature pure toujours sous le total : un budget de famille finie
    ne depasse jamais le total si la queue est positive. Donc une mesure
    au-dessus du total identifie refute la troncature comme explication
    unique (la fenetre finie, elle, peut passer des deux cotes). -/
theorem truncation_never_above (total part tail measured : Int)
    (h : total = part + tail) (ht : 0 <= tail)
    (hm : total < measured) : part < measured ∧ part <= total := by omega

/-- Masquage OFF : si l'exces OFF est sous la capacite de masquage
    (deficit + fluctuation fenetre), aucune contradiction avec la mesure.
    Au-dessus, l'exces est visible dans ce budget. -/
theorem off_masking (excess deficit fluct : Int)
    (h : excess <= deficit + fluct) : excess - fluct <= deficit := by omega

theorem off_visible (excess deficit fluct : Int)
    (h : deficit + fluct < excess) : deficit < excess - fluct := by omega

/-- Premiere vs autres : si la premiere porte moins que les autres et
    le mesure est entre les autres seules et le total, le mesure ne
    tranche ni "premiere absente" ni "autres absentes". Echelle 1e6 RMS :
    autres 190270 < mesure 210799 < total 214944, premiere 99990. -/
theorem measured_between : 190270 < 210799 ∧ 210799 < 214944 ∧ 99990 < 190270 := by
  decide

end FamilyTail
