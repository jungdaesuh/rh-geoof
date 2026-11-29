import Main
import Lean

namespace EndpointAuditControls
axiom fakeCustomAxiom : False
theorem badAxiomUse : False := fakeCustomAxiom
def goodNegative : Prop := True
def fakeBanned : Prop := True
def badBannedUse : Prop := fakeBanned
end EndpointAuditControls

open Lean in
run_cmd do
  let env ← Lean.getEnv

  -- 1. Environment presence / absence checks
  let mustBeAbsent : List Name := [
    `GlobalTheory.Mem.Top.Bl.anyGeometry,
    `GlobalTheory.Mem.Top.Bl.OXModel.oAt_any,
    `GlobalTheory.Mem.Top.DivRec.divEx_prov,
    `GlobalTheory.Mem.Top.DivRec.divEx_of_ox,
    `New.grh
  ]
  for nm in mustBeAbsent do
    if env.contains nm then
      throwError "Forbidden identifier present in Main environment: {nm}"
  logInfo "ENV_ABSENCE_CHECK PASS"

  let mustBePresent : List Name := [
    `GlobalTheory.Mem.Top.Bl.geoOf,
    `GlobalTheory.Mem.Top.Bl.canonicalStFams,
    `GlobalTheory.Mem.Top.Bl.canonicalKitClass,
    `ProductionGeoOf.divEx_geoCl_geoOf,
    `FormsPackage.formsAre,
    `LatticeSaturation.saturated
  ]
  for nm in mustBePresent do
    unless env.contains nm do
      throwError "Required geoOf repair identifier missing from Main environment: {nm}"
  logInfo "ENV_PRESENCE_CHECK PASS"

  -- 2. Positive & negative axiom-collector controls
  let badAx ← Lean.collectAxioms `EndpointAuditControls.badAxiomUse
  unless badAx.contains `EndpointAuditControls.fakeCustomAxiom do
    throwError "Custom axiom positive control failed"
  let negAx ← Lean.collectAxioms `EndpointAuditControls.goodNegative
  unless negAx.isEmpty do
    throwError "Axiom negative control failed"
  logInfo "AXIOM_CONTROLS PASS"

  -- 3. Axiom audit of all five challenge endpoints
  let endpoints : List Name := [
    `riemannHypothesis,
    `riemannZeta_eq_zero_re,
    `LFunction_ne_zero_of_half_lt_re,
    `LFunction_eq_zero_re,
    `LFunction_eq_zero_re_of_isPrimitive
  ]
  for ep in endpoints do
    unless env.contains ep do
      throwError "Missing endpoint theorem: {ep}"
    let axs ← Lean.collectAxioms ep
    for ax in axs do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "Forbidden axiom {ax} in endpoint {ep}"
    logInfo m!"ENDPOINT_AXIOMS {ep} {axs}"

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let forbidden : List Name := [
    `EndpointAuditControls.fakeBanned,
    `GlobalTheory.Mem.Top.Bl.anyGeometry,
    `GlobalTheory.Mem.Top.Bl.OXModel.oAt_any,
    `GlobalTheory.Mem.Top.DivRec.divEx_prov,
    `GlobalTheory.Mem.Top.DivRec.divEx_of_ox,
    `GlobalTheory.Mem.Top.DivRec.geoOver_stages,
    `GlobalTheory.Mem.Top.DivRec.exists_divT,
    `New.grh
  ]
  let requiredInRH : List Name := [
    `GlobalTheory.Mem.Top.Bl.geoOf,
    `GlobalTheory.Mem.Top.Bl.canonicalKitClass,
    `ProductionGeoOf.divEx_geoCl_geoOf,
    `FormsPackage.formsAre,
    `LatticeSaturation.saturated
  ]

  -- 4a. Negative & positive term controls (tiny closures)
  for seed in [`EndpointAuditControls.goodNegative, `EndpointAuditControls.badBannedUse] do
    let mut queue : Array Name := #[seed]
    let mut seen : Std.HashSet Name := {}
    let mut i : Nat := 0
    while i < queue.size do
      let name := queue[i]!
      i := i + 1
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing reference {name}"
      let deps := info.type.getUsedConstants ++ ((info.value? true).map Expr.getUsedConstants).getD #[]
      for dep in deps do
        if !seen.contains dep then queue := queue.push dep
    let mut badHits : List Name := []
    for bad in forbidden do
      if seen.contains bad then badHits := bad :: badHits
    if seed == `EndpointAuditControls.goodNegative && !badHits.isEmpty then
      throwError "Negative term control failed"
    if seed == `EndpointAuditControls.badBannedUse && !badHits.contains `EndpointAuditControls.fakeBanned then
      throwError "Positive term control failed"
    logInfo m!"TERM_CONTROL {seed} VISITED {seen.size} HITS {badHits}"

  -- 4b. Single-pass BFS from riemannHypothesis, then continue the SAME visited set across the 4 companions
  let mut queue : Array Name := #[`riemannHypothesis]
  let mut seen : Std.HashSet Name := {}
  let mut parent : Std.HashMap Name Name := {}
  let mut i : Nat := 0
  while i < queue.size do
    let name := queue[i]!
    i := i + 1
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing reference {name}"
    let deps := info.type.getUsedConstants ++ ((info.value? true).map Expr.getUsedConstants).getD #[]
    for dep in deps do
      if !seen.contains dep && !parent.contains dep && dep != `riemannHypothesis then
        parent := parent.insert dep name
        queue := queue.push dep

  let mut rhBad : List Name := []
  for bad in forbidden do
    if seen.contains bad then rhBad := bad :: rhBad
  unless rhBad.isEmpty do
    throwError "Forbidden dependency {rhBad} reachable from riemannHypothesis"
  logInfo m!"ENDPOINT_REACH riemannHypothesis VISITED {seen.size} FORBIDDEN {rhBad}"

  for req in requiredInRH do
    unless seen.contains req do
      throwError "Required geoOf repair theorem {req} is NOT reachable from riemannHypothesis"
    let mut path := [req]
    let mut cur := req
    while cur != `riemannHypothesis do
      let some prev := parent[cur]? | throwError "Missing witness path for {req}"
      path := prev :: path
      cur := prev
    logInfo m!"RH_TO_GEOOF_PATH {req} LEN {path.length} {path}"

  -- Continue BFS from the 4 companion endpoints reusing `seen` (union reachability = exact union of all 5 closures)
  for ep in [`riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re, `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive] do
    if !seen.contains ep then queue := queue.push ep
  while i < queue.size do
    let name := queue[i]!
    i := i + 1
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing reference {name}"
    let deps := info.type.getUsedConstants ++ ((info.value? true).map Expr.getUsedConstants).getD #[]
    for dep in deps do
      if !seen.contains dep then queue := queue.push dep

  let mut allBad : List Name := []
  for bad in forbidden do
    if seen.contains bad then allBad := bad :: allBad
  unless allBad.isEmpty do
    throwError "Forbidden dependency {allBad} reachable from the 5 challenge endpoints"
  logInfo m!"ENDPOINT_REACH ALL_5_ENDPOINTS_UNION VISITED {seen.size} FORBIDDEN {allBad}"
  logInfo "ENDPOINT_AUDIT PASS"

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive
