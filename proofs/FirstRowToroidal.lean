import Development.AbelianVarietyTheory.Proofs.DivisorProofs.SiegelToroidalIntegralHolds
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.ToroidalCompactificationFanLogKodairaSpencerIsoStatement
import Development.AbelianVarietyTheory.PublishedTheorems.Divisors₂.ToroidalCompactificationBis
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ToroidalSystemOfSiegelStatement

namespace FirstRowToroidalProbe

theorem siegel : GlobalTheory.Published.SiegelToroidalIntegral :=
  GlobalTheory.siegelToroidalIntegral_holds

theorem fan : GlobalTheory.Published.ToroidalChartsForFan :=
  GlobalTheory.Published.ToroidalForFanKS.toroidalChartsForFan
    GlobalTheory.T.toroidalCompactificationFan_logKodairaSpencer_iso

theorem system : GlobalTheory.ShFam.SysExSt :=
  GlobalTheory.T.toroidal_system_of_siegel siegel fan

#print axioms system

end FirstRowToroidalProbe
