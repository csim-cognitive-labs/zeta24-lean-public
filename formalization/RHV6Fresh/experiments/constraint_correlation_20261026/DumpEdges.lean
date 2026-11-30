/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Lean
open Lean

/-- Export direct des constantes du type et du corps, avec module de provenance.
Usage: lean --run DumpEdges.lean module-list output-jsonl -/
unsafe def main (args : List String) : IO UInt32 := do
  let mods := (← IO.FS.readFile args[0]!).splitOn "\n" |>.filter (· ≠ "")
    |>.map String.toName
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => ({ module := m } : Import)) {}
    (trustLevel := 0) (loadExts := true)
  let requested : Std.HashSet Name := Std.HashSet.ofList mods
  let mut moduleIds : Std.HashSet Nat := {}
  for i in [:env.header.moduleNames.size] do
    if requested.contains env.header.moduleNames[i]! then
      moduleIds := moduleIds.insert i
  let modOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.toString
    | none => ""
  let deps (e : Expr) : Array Json := e.getUsedConstants.filterMap fun n =>
    let m := modOf n
    if m.startsWith "RHV6Fresh" || m.startsWith "RHV3Lean" then
      some (Json.mkObj [("name", toJson n.toString), ("module", toJson m)])
    else none
  let output ← IO.FS.Handle.mk args[1]! .write
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless moduleIds.contains idx.toNat do continue
    let m := modOf n
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | _ => "other"
    output.putStrLn (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson m), ("kind", toJson kind),
      ("type_dependencies", toJson (deps ci.type)),
      ("body_dependencies", toJson (deps ((ci.value? true).getD (.sort .zero))))]).compress
    count := count + 1
  output.flush
  IO.eprintln s!"Exported {count} declarations with exact type/body dependencies"
  return 0
