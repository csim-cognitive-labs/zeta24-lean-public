# RHV4 M9 port audit

Current RHV4 status after the contact/address correction:

- M9 scientific results already exist in the historical authorized chain.
- `RHV4Lean/Global/M9Port.lean` is now the RHV4 consumption surface.
- Downstream RHV4 modules should migrate to this surface instead of importing
  `RHV3Lean.Objects.MemberSensitiveMZCorrespondence` directly.
- This file is documentary only and introduces no Lean premise.

The remaining scientific bridge is NOT M9 itself. It is the production of the
member-sensitive authentic Tower address and then the proof that the addressed
contacts straddle the M9 canonical anchor in the required bilateral prime
window.
