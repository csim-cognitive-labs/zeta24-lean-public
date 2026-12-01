/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.Localization
import RHV2Fresh.Master.SixBlockMaterialization

/-!
F13 audit — honest canonical localization gate.

The audit certifies the zero-only entry theorem and the generic downstream
count-one equivalence.  It deliberately does NOT print a nonexistent
directCanonicalStateProducer/directCanonicalT1.  audit_f13.sh fails until those
two declarations are actual top-level bodies.
-/

#check RHV2Fresh.canonicalEntryAddressRelativeTo
#check RHV2Fresh.canonicalEntryAddressRelativeTo_existsUnique
#check RHV2Fresh.SixBlockE1a.directFirstEntryAddress
#check RHV2Fresh.SixBlockE1a.directFirstEntryAddress_existsUnique
#check RHV2Fresh.SixBlockE1a.directFirstEntryAddress_predecessor_le
#check RHV2Fresh.TCanonicalTowerTranslation
#check RHV2Fresh.PCanonicalPrimeCountEqOne
#check RHV2Fresh.canonicalPrimeCountEqOne_iff_existsUnique

#print axioms RHV2Fresh.canonicalEntryAddressRelativeTo_existsUnique
#print axioms RHV2Fresh.SixBlockE1a.directFirstEntryAddress_existsUnique
#print axioms RHV2Fresh.SixBlockE1a.directFirstEntryAddress_predecessor_le
#print axioms RHV2Fresh.canonicalPrimeCountEqOne_iff_existsUnique
