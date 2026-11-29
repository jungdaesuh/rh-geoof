import Lean

namespace CustomAxiomControl
axiom unauthorizedAxiom : False
theorem usesUnauthorized : False := unauthorizedAxiom
end CustomAxiomControl

open Lean in
run_cmd do
  let axs ← Lean.collectAxioms `CustomAxiomControl.usesUnauthorized
  for ax in axs do
    unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
      throwError "Forbidden axiom {ax} in CustomAxiomControl.usesUnauthorized"
