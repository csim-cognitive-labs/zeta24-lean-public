import Bridge.StepBG
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# E506 (noyau efficace) : mesure de l'origine des constantes externes

Mesure, aucun énoncé. Mêmes commandes et même format de sortie que `Bridge/AuditE506.lean`,
avec : test « externe » mis en cache par indice de module, parcours à pile explicite avec
ensemble de visités par table de hachage, arêtes de frontière collectées dans un tableau plat
à propriétaire unique, BFS avec table des parents.
-/

open Lean Elab Command Meta

/-- Tableau, par indice de module, de « le module vient du paquet externe ». -/
def e506ExtTable (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m =>
    [`Lib, `New, `Main, `Statements, `Challenge].contains m.getRoot

def e506IsExtC (env : Environment) (tbl : Array Bool) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx => tbl.getD idx.toNat false

def e506Mod (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "module courant"
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | none => "?"
    | some m => m.toString

def e506Kind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "théorème"
  | some ci =>
    if Lean.Meta.isInstanceCore env n then "instance"
    else match ci with
      | .defnInfo _ => "définition"
      | _ => "autre"
  | none => "autre"

/-- Constantes directement utilisées : (type, valeur). -/
def e506Deps (env : Environment) (n : Name) : Array Name × Array Name :=
  match env.find? n with
  | none => (#[], #[])
  | some ci =>
    (ci.type.getUsedConstants,
     match ci.value? (allowOpaque := true) with
     | some v => v.getUsedConstants
     | none => #[])

elab "frontier_external " id:ident : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let tbl := e506ExtTable env
  -- parcours de la fermeture, arêtes collectées linéairement
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut edges : Array (Name × Name × String) := #[]
  let mut parents : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let (t, v) := e506Deps env n
    if !e506IsExtC env tbl n then
      let tset : Std.HashSet Name := t.foldl (fun s c => s.insert c) {}
      let vset : Std.HashSet Name := v.foldl (fun s c => s.insert c) {}
      let mut done : Std.HashSet Name := {}
      let mut any := false
      for c in t ++ v do
        if done.contains c then continue
        done := done.insert c
        if !e506IsExtC env tbl c then continue
        let tag := if tset.contains c && vset.contains c then "type+valeur"
          else if tset.contains c then "type" else "valeur"
        edges := edges.push (c, n, tag)
        any := true
      if any then parents := parents + 1
    for c in t do
      if !seen.contains c then stack := stack.push c
    for c in v do
      if !seen.contains c then stack := stack.push c
  -- tri et regroupement
  let keyed : Array (String × String × Name × Name × String) :=
    edges.map fun (c, p, tag) => (c.toString, p.toString, c, p, tag)
  let sorted := keyed.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
  let mut groups : Array (Name × Array (Name × String)) := #[]
  let mut lastKey : String := ""
  for (ck, _, c, p, tag) in sorted do
    if groups.isEmpty || ck != lastKey then
      groups := groups.push (c, #[(p, tag)])
      lastKey := ck
    else
      let i := groups.size - 1
      let (c0, arr) := groups[i]!
      groups := groups.set! i (c0, arr.push (p, tag))
  let mut lines : Array String := #[s!"{root} : frontière externe : {groups.size} enfants externes, {parents} parents, {edges.size} arêtes"]
  for (c, ps) in groups do
    lines := lines.push s!"{c} [{e506Kind env c}] ←"
    for (p, tag) in ps.toList.take 12 do
      lines := lines.push s!"    {p} ({e506Mod env p}) [{tag}]"
    if ps.size > 12 then
      lines := lines.push s!"    … (+{ps.size - 12} autres)"
  logInfo (String.intercalate "\n" lines.toList)

elab "trace_external " id:ident " : " tgt:ident : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let r? ← try pure (some (← realizeGlobalConstNoOverload tgt)) catch _ => pure none
  match r? with
  | none => logWarning m!"nom non résolu : {tgt.getId}"
  | some target =>
    let mut prev : Std.HashMap Name (Name × String) := {}
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut queue : Array Name := #[root]
    let mut i := 0
    let mut found := root == target
    while !found && i < queue.size do
      let n := queue[i]!
      i := i + 1
      let (t, v) := e506Deps env n
      let tset : Std.HashSet Name := t.foldl (fun s c => s.insert c) {}
      for c in t ++ v do
        if seen.contains c then continue
        seen := seen.insert c
        prev := prev.insert c (n, if tset.contains c then "type" else "valeur")
        queue := queue.push c
        if c == target then found := true
    if !found then
      logInfo m!"{target} : hors de la fermeture de {root}"
    else
      let mut path : Array (Name × String) := #[]
      let mut cur := target
      while cur != root do
        match prev[cur]? with
        | some (p, how) =>
          path := path.push (cur, how)
          cur := p
        | none => cur := root
      path := path.push (root, "")
      path := path.reverse
      let mut lines : Array String := #[s!"trace {root} -> {target}"]
      let mut j := 1
      for (c, how) in path.toList do
        let via := if how == "" then "" else s!" via {how} depuis le précédent"
        lines := lines.push s!"{j}. {c} ({e506Mod env c}) [{e506Kind env c}]{via}"
        j := j + 1
      logInfo (String.intercalate "\n" lines.toList)
