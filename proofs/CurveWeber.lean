import FirstRowCriterion
import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.ExistsLatticeCoord
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.MemIntermediateFieldOfForallComplexAutFixed

noncomputable section

namespace CurveWeber

open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompRat GlobalTheory.FinalJoin GlobalTheory.FieldSize
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl

attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- Curve descent forces every normalized Weber value into the same coefficient field.
No finite-degree, algebraicity, or positivity assumption is needed for this converse. -/
theorem weberSet_subset_of_curveOver (H : Host E) (F : IntermediateField ℚ ℂ) (n : ℕ)
    (hC : CurveOver H F n) (L : PeriodPair)
    (hL : ∀ x, x ∈ L.lattice ↔ ∃ s, x = wC H s) : weberSet L n ⊆ F := by
  intro x hx
  exact GlobalTheory.CMModel.mem_of_forall_ringEquiv_fixed F x fun τ hτ =>
    GlobalTheory.WeberFixed.weber_fixed H L hL (hC τ hτ) x hx

theorem weberIn_of_curveOver (H : Host E) (F : IntermediateField ℚ ℂ) (n : ℕ)
    (hC : CurveOver H F n) : WeberIn H F n := by
  intro L hL
  have hw := weberSet_subset_of_curveOver H F n hC L hL
  refine ⟨hw (Set.mem_insert _ _), fun s hs => ?_⟩
  exact hw (Set.mem_insert_of_mem _ ⟨wC H s, (hL _).2 ⟨s, rfl⟩, hs, rfl⟩)

/-- At level at least two, descent forces the original imaginary quadratic root into F. -/
theorem root_mem_of_curveOver (H : Host E) (F : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 2 ≤ n) (hC : CurveOver H F n) : H.rt0 ∈ F := by
  apply GlobalTheory.CMModel.mem_of_forall_ringEquiv_fixed F H.rt0
  intro τ hτ
  obtain ⟨C, io, h⟩ := hC τ hτ
  exact GlobalTheory.CurveConjCompare.fixes_root_of_acts_torsion hn h

/-- The same descent condition also forces the primitive n-th root of unity into F. -/
theorem zeta_mem_of_curveOver (H : Host E) (F : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 2 ≤ n) (hC : CurveOver H F n) : zeta n ∈ F := by
  exact GlobalTheory.CMModel.mem_of_forall_ringEquiv_fixed F (zeta n) fun τ hτ =>
    GlobalTheory.WeberFixed.zeta_fixed H hn (hC τ hτ)

/-- Full equivalence, retaining the CM-root condition needed by the direct implication. -/
theorem curveOver_iff_root_weberIn (H : Host E) (F : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 2 ≤ n) : CurveOver H F n ↔ H.rt0 ∈ F ∧ WeberIn H F n := by
  constructor
  · intro hC
    exact ⟨root_mem_of_curveOver H F hn hC, weberIn_of_curveOver H F n hC⟩
  · rintro ⟨h0, hW⟩
    exact (GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn E H F n (by omega)).1 h0 hW

theorem curveOver_iff_weberIn_of_root (H : Host E) (F : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 0 < n) (h0 : H.rt0 ∈ F) : CurveOver H F n ↔ WeberIn H F n :=
  ⟨weberIn_of_curveOver H F n,
    (GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn E H F n hn).1 h0⟩

/-- A generated-field obstruction: all these Weber values must lie in F. -/
theorem weber_adjoin_le_of_curveOver (H : Host E) (F : IntermediateField ℚ ℂ) (n : ℕ)
    (hC : CurveOver H F n) (L : PeriodPair)
    (hL : ∀ x, x ∈ L.lattice ↔ ∃ s, x = wC H s) :
    IntermediateField.adjoin ℚ (weberSet L n) ≤ F :=
  IntermediateField.adjoin_le_iff.2 (weberSet_subset_of_curveOver H F n hC L hL)

/-- The actual original coefficient field already contains the pinned CM root. -/
theorem actual_root_mem {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) : t.r.z.core.Q.H.rt0 ∈ fieldLL (w.D Z) := by
  rw [t.r.z.geo.fw.laws.pins.1.2.2.1]
  change B.host.φ₀ B.host.sqrtMinusD ∈ B.LLC
  exact B.fixedField_le_coefficientField (B.KsC_le_LL0C
    (B.imField_le_KsC ⟨B.host.sqrtMinusD, rfl⟩))

/-- For the actual original rows, the source-family test is exactly a fixed-field
Weber-value test together with the original CM root, at the unchanged explicit level. -/
theorem actual_matched_iff_root_weberIn {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) :
    let D := w.D Z
    let Q := t.r.z.core.Q
    let hp := t.r.z.geo.fw.laws.pins
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F) ↔
      Q.H.rt0 ∈ fieldLL D ∧
        WeberIn Q.H (fieldLL D) (Nat.lcm (D.host.g 0 * D.host.g 1) 15) := by
  apply (FirstRowCriterion.matched_iff_curve t).trans
  apply curveOver_iff_root_weberIn
  have hM : 0 < (w.D Z).host.g 0 * (w.D Z).host.g 1 :=
    Nat.mul_pos ((w.D Z).host.g_prime 0).pos ((w.D Z).host.g_prime 1).pos
  have hp := Nat.lcm_pos hM (by decide : 0 < 15)
  have hl := Nat.le_of_dvd hp (Nat.dvd_lcm_right ((w.D Z).host.g 0 * (w.D Z).host.g 1) 15)
  omega

/-- The actual original source-family existence test is exactly WeberIn over the
unchanged coefficient field, with no additional CM-root premise. -/
theorem actual_matched_iff_weberIn {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) :
    let D := w.D Z
    let Q := t.r.z.core.Q
    let hp := t.r.z.geo.fw.laws.pins
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F) ↔
      WeberIn Q.H (fieldLL D) (Nat.lcm (D.host.g 0 * D.host.g 1) 15) :=
  (actual_matched_iff_root_weberIn t).trans
    ⟨And.right, fun hW => ⟨actual_root_mem t, hW⟩⟩

#print axioms weberSet_subset_of_curveOver
#print axioms weberIn_of_curveOver
#print axioms root_mem_of_curveOver
#print axioms zeta_mem_of_curveOver
#print axioms curveOver_iff_root_weberIn
#print axioms curveOver_iff_weberIn_of_root
#print axioms weber_adjoin_le_of_curveOver
#print axioms actual_root_mem
#print axioms actual_matched_iff_root_weberIn
#print axioms actual_matched_iff_weberIn

end CurveWeber
