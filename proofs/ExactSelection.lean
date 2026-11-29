import CompatibleBase
import StageFamily
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.KsCondExact
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsPrePin

noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.Inhab Formalism.L2.Host
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
open GlobalTheory.Mem.Fld GlobalTheory.NT GlobalTheory.Published GlobalTheory.ShFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace ExactSelection

theorem containsValues_enl {B B' : Base} (e : Enl B B')
    (h : CompatibleBase.ContainsValues B) : CompatibleBase.ContainsValues B' := by
  intro z hz
  exact e.2.2.2 (h z (e.1 ▸ hz))

/-- The production small field stays exact; only the unconstrained ambient field grows. -/
theorem exists_base_listField_values (hR : RayField) (hP : PrincipalIdealSt)
    (P : Pre) (f : Fr P) (δ : FieldDat P) :
    listField δ f ≤ δ.Om ∧ ∃ B : Base,
      B.toPre = P ∧ B.KsC = listField δ f ∧ CompatibleBase.ContainsValues B := by
  obtain ⟨ho, B, he, hk⟩ := GlobalTheory.Mem.KsBase.exists_base_listField hR hP P f δ
  obtain ⟨B', e, hs⟩ := BaseEnl.exists_enl B (CompatibleBase.values P) (CompatibleBase.values_algebraic P)
  refine ⟨ho, B', e.1.trans he, e.KsC_eq.trans hk, ?_⟩
  intro z hz
  exact hs z ((e.1.trans he) ▸ hz)

/-- Original KsCond quantifier order, strengthened by the discriminant-only packet. -/
theorem ksCond_exact_values (hR : RayField) (hP : PrincipalIdealSt)
    (hA : CMCurveGoodOutsidePrimeSt) :
    V4.KsCond fun B f => (∃ δ : FieldDat B.toPre, B.KsExact δ f) ∧ CompatibleBase.ContainsValues B := by
  refine ⟨InEx.ev_of_forall fun K B₀ f₀ S₁ S₂ hO s1 s2 => ?_, ?_⟩
  · obtain ⟨δ⟩ := nonempty_fieldDat hR hA B₀.toPre
    obtain ⟨B₁, e₁, k, hv⟩ := (exists_base_listField_values hR hP _ f₀ δ).2
    obtain ⟨B₂, e₂, k₂, l₂⟩ := Inh.exists_fixed B₁ (S₁ B₁.KsC) (s1 _)
    -- exists_fixed preserves KsC but resets LL0; its full ambient field still contains B₁.LLC.
    -- To avoid requiring that unexported inclusion, request the packet again at the final enlargement.
    obtain ⟨B, e, l₃⟩ := BaseEnl.exists_enl B₂
      (S₂ B₁.KsC B₂.fixedCoefficientFieldInComplex ∪ CompatibleBase.values B₂.toPre)
      (fun z hz => (Finset.mem_union.1 hz).elim (s2 _ _ z) (CompatibleBase.values_algebraic _ z))
    have hk : B.KsC = B₁.KsC := e.KsC_eq.trans k₂
    have e' : B.toPre = B₀.toPre := e.1.trans (e₂.trans e₁)
    have hH : Has₂ B (S₁ B.KsC) (S₂ B.KsC B.fixedCoefficientFieldInComplex) := by
      rw [hk, Has₂, e.fixedCoefficientField_eq]
      exact ⟨l₂, fun z hz => l₃ z (Finset.mem_union_left _ hz)⟩
    have hV : CompatibleBase.ContainsValues B := by
      intro z hz
      exact l₃ z (Finset.mem_union_right _ (e.1 ▸ hz))
    rw [← hk] at k
    clear e e₁ e₂ hO hv
    generalize B₀.toPre = P₀ at *
    subst e'
    exact ⟨B, f₀, rfl, HEq.rfl, ⟨⟨δ, k⟩, hV⟩, hH⟩
  · intro B B' f f' e hf hS
    refine ⟨?_, containsValues_enl e hS.2⟩
    have e' := e.1
    have hs := hS.1
    unfold Base.KsExact at hs ⊢
    rw [e.KsC_eq]
    clear e hS
    generalize B.KsC = F at *
    generalize B.toPre = P at *
    subst e'
    obtain rfl := eq_of_heq hf
    exact hs

/-- The exact original base-condition interface can select a single packet-bearing base. -/
theorem baseCond_values (hR : RayField) (hP : PrincipalIdealSt)
    (hA : CMCurveGoodOutsidePrimeSt) (h2b : StandardLattice.SiegelMassRatioCM) :
    BaseCond fun B f => ((∃ δ : FieldDat B.toPre, B.KsExact δ f) ∧ CompatibleBase.ContainsValues B) ∧ PrePin B.toPre := by
  exact baseCond_of (PP := fun P _ => PrePin P) (ksCond_exact_values hR hP hA)
    (EvG.imp (evG_of_ev (ev_preX_frame h2b)) fun K _ _ _ _ hfr => by
      obtain ⟨P, hO, hp⟩ := KPxCond.exists_prePin K
      obtain ⟨f⟩ := (hfr P hO).2
      exact ⟨P, f, hO, hp⟩)

/-- Same selected scope, displayed with the unchanged original KPx predicate. -/
theorem baseCond_KPx_values (hR : RayField) (hP : PrincipalIdealSt)
    (hA : CMCurveGoodOutsidePrimeSt) (h2b : StandardLattice.SiegelMassRatioCM) :
    BaseCond fun B f => KPx B f ∧ CompatibleBase.ContainsValues B := by
  convert baseCond_values hR hP hA h2b using 1
  funext B f
  apply propext
  dsimp only [KPx]
  tauto

/-- Every later row on a selected base admits a matching source family. -/
theorem selected_rows {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (h : CompatibleBase.ContainsValues B) (t : RowsT K w Z Wt p0) :
    ∃ F : SrcFam (ambOf t.r.z.core.Q t.r.z.geo.fw.laws.pins.1),
      ParTie t.r.z.core.Q t.r.z.geo.fw.laws.pins.1 F :=
  (CompatibleBase.rows_iff t).2 h

#print axioms containsValues_enl
#print axioms exists_base_listField_values
#print axioms ksCond_exact_values
#print axioms baseCond_values
#print axioms baseCond_KPx_values
#print axioms selected_rows
end ExactSelection
