import StageFamily

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace DivisorSource

/-- The release permits requiring finitely many algebraic coefficients before the later rows are supplied. -/
theorem large_values (K : Ctx) :
    large₂ K (fun B _ _ => CompatibleBase.ContainsValues B) := by
  refine ⟨fun _ _ _ => ∅, fun _ _ _ _ => ∅, fun _ _ _ _ _ => ∅,
    fun P _ _ _ _ => CompatibleBase.values P, by simp, fun P _ _ _ _ => CompatibleBase.values_algebraic P,
    fun _ _ _ _ hin _ _ => hin.2⟩

/-- The exact quantifier order used by the original DivEx theorem: on one selected base,
    every subsequently supplied divisor row has a common matching source at auxiliary exponent one. -/
theorem for_divisor_rows (S : Slots) : StepW Pinned fun K _ _ _ w =>
    ∀ (Z : w.Lt) (l : Lv4 S K w Z),
      ∃ F : SrcFam (ambOf l.what₂.r.z.core.Q l.what₂.r.z.geo.fw.laws.pins.1),
        ParTie l.what₂.r.z.core.Q l.what₂.r.z.geo.fw.laws.pins.1 F ∧ F.κs.l.A = 15 ^ 1 := by
  apply evG_all
  intro K
  apply (large_values K).imp
  intro B f T _ hv _ _ _ w _ Z l
  exact StageFamily.of_stage (w.st Z) hv _ l.what₂.r.z.geo.fw.laws.pins

#print axioms large_values
#print axioms for_divisor_rows
end DivisorSource
