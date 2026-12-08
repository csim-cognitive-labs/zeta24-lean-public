import New.Main
import Lean
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# E509 partie 1 : recensement des théorèmes externes dans la fermeture d'une constante

Mesure, aucun énoncé. Aucun import `Bridge.*`.
-/

open Lean Elab Command Meta

/-- Par indice de module : le module vient du paquet externe. -/
def e509ExtTable (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m =>
    [`Lib, `New, `Main, `Statements, `Challenge].contains m.getRoot

/-- Par indice de module : groupe (`New.X`, `Lib.X`, ou racine). -/
def e509GroupTable (env : Environment) : Array String :=
  env.header.moduleNames.map fun m =>
    let cs := m.components
    match cs with
    | a :: b :: _ => if a == `New || a == `Lib then s!"{a}.{b}" else a.toString
    | a :: _ => a.toString
    | [] => "?"

def e509Deps (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with
       | some v => v.getUsedConstants
       | none => #[])

elab "census_external " id:ident : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let ext := e509ExtTable env
  let grp := e509GroupTable env
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  let mut T := 0
  let mut O := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.getModuleIdxFor? n with
    | some idx =>
      if ext.getD idx.toNat false then
        let g := grp.getD idx.toNat "?"
        let (t, o) := counts.getD g (0, 0)
        match env.find? n with
        | some (.thmInfo _) =>
          counts := counts.insert g (t + 1, o); T := T + 1
        | _ =>
          counts := counts.insert g (t, o + 1); O := O + 1
    | none => pure ()
    for c in e509Deps env n do
      if !seen.contains c then stack := stack.push c
  let arr := counts.toArray.qsort fun a b =>
    a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.1 < b.1)
  let mut lines : Array String :=
    #[s!"{root} : recensement externe : {T} théorèmes, {O} autres, {seen.size} constantes parcourues"]
  for (g, (t, o)) in arr do
    lines := lines.push s!"  {g} : {t} théorèmes, {o} autres"
  logInfo (String.intercalate "\n" lines.toList)

census_external star_inequality
census_external Data.exists_family_covolumeSq_le
census_external Data.integral_forms_long
census_external Data.abs_mainHeight_add_remainder_le
census_external Data.finrank_rows_ne_zero
census_external Data.le_of_hasLogBound
census_external Data.short_forms
census_external Data.enough_forms
census_external Data.heightPerRow_le
census_external exists_isFitFamily
census_external Data.volume_iota_eq_prod_liftVolume
census_external Data.heightLe_liftVolume_ratio
census_external Data.heightLe_volume_ratio_sq
census_external Data.heightLe_volume_rows
census_external Data.crude_rows
census_external one_determinant
census_external exists_data
