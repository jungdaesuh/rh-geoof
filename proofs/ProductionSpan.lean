import FullSections
import SingleSpan
import SpanBridge
import DivisorSource

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.L2.Pj Formalism.L2.Geo Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace ProductionSpan

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- The original normalized comparisons span every tuple of geometric cusp sections. -/
theorem spans : FullSections.Spans h t k := by
  classical
  apply FullSections.spans_of_single
  intro j hj w i v hv
  obtain ⟨g, hg, he⟩ := SingleSpan.exists_preimage h t k hj w i v hv
  have he' : SpanBridge.normalizedTuple k j w.n g = Pi.single i v := funext he
  exact he' ▸ SpanBridge.normalized_mem_span h t k hj w hg

/-- The pre-divisor arithmetic data admit genuine local packages for which both
the forward and spanning clauses hold simultaneously, using the very same keys. -/
theorem selected {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (hv : CompatibleBase.ContainsValues B) (u : RowsT K w Z Wt p0) :
    ∃ (F : SrcFam (ambOf u.r.z.core.Q u.r.z.geo.fw.laws.pins.1))
      (t : ParTie u.r.z.core.Q u.r.z.geo.fw.laws.pins.1 F)
      (st : StFams (w.D Z)) (G : LocalKits.FamilyData st F),
      CoreBoundary.Sections u.r.z.geo.fw.laws.toLawsM t G.k ∧
      FullSections.Spans u.r.z.geo.fw.laws.toLawsM t G.k := by
  obtain ⟨F, st, t, ⟨G⟩⟩ := LocalKits.selected_row_closed hv u
  exact ⟨F, t, st, G, FullSections.sections _ t G.k, spans _ t G.k⟩

theorem for_divisor_rows (S : Slots) : StepW Pinned fun K _ _ _ w =>
    ∀ (Z : w.Lt) (l : Lv4 S K w Z),
      ∃ (F : SrcFam (ambOf l.what₂.r.z.core.Q l.what₂.r.z.geo.fw.laws.pins.1))
        (t : ParTie l.what₂.r.z.core.Q l.what₂.r.z.geo.fw.laws.pins.1 F)
        (st : StFams (w.D Z)) (G : LocalKits.FamilyData st F),
        CoreBoundary.Sections l.what₂.r.z.geo.fw.laws.toLawsM t G.k ∧
        FullSections.Spans l.what₂.r.z.geo.fw.laws.toLawsM t G.k := by
  apply evG_all
  intro K
  apply (DivisorSource.large_values K).imp
  intro B f T _ hv _ _ _ w _ Z l
  exact selected hv l.what₂

#print axioms spans
#print axioms selected
#print axioms for_divisor_rows

end ProductionSpan
