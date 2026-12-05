import Bridge.StepBG

/-!
# E506 : origine des théorèmes externes restés dans la fermeture du choix de `d`

Mesure, aucun énoncé. Pré-enregistrement :
`RHV6Fresh/PREENREGISTREMENT_E506_ORIGINE_DES_62_CONSTANTES_EXTERNES_DU_CHOIX_DE_D_20261205.md`.
Les constantes externes sont de Levent Alpöge avec Claude (paquet GRH, Apache 2.0).
-/

open Lean Elab Command Meta

/-- `n` vient du paquet externe (modules `Lib.*`, `New.*`, `Main`, `Statements`, `Challenge`). -/
def e506IsExt (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | none => false
    | some m => [`Lib, `New, `Main, `Statements, `Challenge].contains m.getRoot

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

def e506Closure (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let (t, v) := e506Deps env n
    stack := stack ++ t ++ v
  return order

def e506Sort (a : Array Name) : Array Name :=
  a.qsort (fun x y => x.toString < y.toString)

elab "frontier_external " id:ident : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let order := e506Closure env root
  let mut edges : NameMap (Array (Name × String)) := {}
  let mut parents : NameSet := {}
  let mut keys : Array Name := #[]
  let mut nEdges := 0
  for p in order do
    if e506IsExt env p then continue
    let (t, v) := e506Deps env p
    let tset : NameSet := t.foldl (fun s c => s.insert c) {}
    let vset : NameSet := v.foldl (fun s c => s.insert c) {}
    let mut done : NameSet := {}
    for c in t ++ v do
      if done.contains c then continue
      done := done.insert c
      if !e506IsExt env c then continue
      let tag := if tset.contains c && vset.contains c then "type+valeur"
        else if tset.contains c then "type" else "valeur"
      if (edges.find? c).isNone then keys := keys.push c
      edges := edges.insert c (((edges.find? c).getD #[]).push (p, tag))
      parents := parents.insert p
      nEdges := nEdges + 1
  let children := e506Sort keys
  let mut lines : Array String := #[s!"{root} : frontière externe : {children.size} enfants externes, {parents.size} parents, {nEdges} arêtes"]
  for c in children do
    lines := lines.push s!"{c} [{e506Kind env c}] ←"
    let ps := ((edges.find? c).getD #[]).qsort (fun x y => x.1.toString < y.1.toString)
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
    let mut prev : NameMap (Name × String) := {}
    let mut seen : NameSet := NameSet.empty.insert root
    let mut queue : Array Name := #[root]
    let mut i := 0
    let mut found := root == target
    while !found && i < queue.size do
      let n := queue[i]!
      i := i + 1
      let (t, v) := e506Deps env n
      let tset : NameSet := t.foldl (fun s c => s.insert c) {}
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
        match prev.find? cur with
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

frontier_external RHClosure.own_exists_entireL_quadTwist_ne_zero
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : HasGaussianIntegral.integral_exp_eq
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : isAddHaarMeasure_pi
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : map_mulVec_haar
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : instSecondCountableTopologyComplex_lib
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : instContinuousAddComplex_lib
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : instFactPrimeValNat_lib
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : instHasGaussianIntegralComplexOfNatRealHPowNorm
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : instValuativeArcComplex
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : Place.toPolishSpace
trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : ValuativeArc.toIsDomain
frontier_external RHClosure.own_exists_isPrimitive_changeLevel_eq
frontier_external RHClosure.own_exists_pos_le_norm_gaussianMellin
frontier_external RHClosure.own_gaussianMellin_differentiableOn_and_bdd
frontier_external RHClosure.own_gaussianMellin_eq
frontier_external RHClosure.own_gaussianTheta_poisson_summation
frontier_external RHClosure.own_mellin_differentiableOn_and_bounded
frontier_external RHClosure.own_mellin_gaussianTheta
frontier_external RHClosure.own_mellin_gaussianTheta_char
frontier_external RHClosure.own_norm_gaussSum_of_isPrimitive
frontier_external RHClosure.own_norm_gaussianMonomial_le
frontier_external RHClosure.own_norm_gaussianTheta_char_le
frontier_external RHClosure.own_norm_gaussianTheta_functional_equation
frontier_external RHClosure.own_norm_mul_moebius_le_one
frontier_external RHClosure.own_norm_sum_jacobiSym_le
frontier_external RHClosure.own_poisson_summation_gaussianMonomial
frontier_external RHClosure.own_polya_vinogradov
frontier_external RHClosure.own_prod_euler_factor_ne_zero
frontier_external RHClosure.own_quadTwist_apply
frontier_external RHClosure.own_quadTwist_ne_one
frontier_external RHClosure.own_sum_sq_gaussianTheta_jacobiSym_le
frontier_external RHClosure.own_sum_thetaTailIntegral_le
frontier_external RHClosure.own_summable_and_norm_gaussianTheta_le
frontier_external RHClosure.own_thetaTailIntegral_zero_le_two_mul
frontier_external RHClosure.own_three_lines_bound_of_LFunction_eq_zero
frontier_external RHClosure.own_twist_class_by_own_density
frontier_external RHClosure.own_two_mul_gaussianTheta
frontier_external RHClosure.own_zero_density_quadTwist
frontier_external RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist
frontier_external RHClosure.offCarrier_excess_own_at_exponent_own_twist
