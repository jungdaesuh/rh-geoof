import FirstRowMatchedFamily
import FirstRowObstruction
import Development.AbelianVarietyTheory.Proofs.HeightProofs.CmCurveTorsionDefinedOverOfWeberValues

noncomputable section
namespace FirstRowCriterion

open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- For the original inputs, existence of a source family that matches the prescribed rows
    is equivalent to the curve-and-torsion condition at one explicit level over the original field. -/
theorem matched_iff_curve {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) :
    let D := w.D Z
    let Q := t.r.z.core.Q
    let hp := t.r.z.geo.fw.laws.pins
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F) ↔
      GlobalTheory.CompRat.CurveOver Q.H (fieldLL D) (Nat.lcm (D.host.g 0 * D.host.g 1) 15) := by
  let D := w.D Z
  let M := D.host.g 0 * D.host.g 1
  let Q := t.r.z.core.Q
  have hM : 0 < M := Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  change _ ↔ GlobalTheory.CompRat.CurveOver Q.H (fieldLL D) (Nat.lcm M 15)
  constructor
  · intro hF
    obtain ⟨c, hc, _, haux⟩ := (FirstRowMatchedFamily.actual_rows_iff t).1 hF
    have hd : 15 ∣ (15 : ℕ) ^ c := dvd_pow_self _ (Nat.ne_of_gt hc)
    have hdiv : Nat.lcm M 15 ∣ Nat.lcm M (15 ^ c) :=
      Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (hd.trans (Nat.dvd_lcm_right _ _))
    exact (GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn _ Q.H (fieldLL D)
      (Nat.lcm M (15 ^ c)) (Nat.lcm_pos hM (by positivity))).2 _ hdiv haux.2
  · intro hC
    apply (FirstRowMatchedFamily.actual_rows_iff t).2
    have hbase := (GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn _ Q.H (fieldLL D)
      (Nat.lcm M 15) (Nat.lcm_pos hM (by decide))).2 M (Nat.dvd_lcm_left _ _) hC
    refine ⟨1, Nat.zero_lt_one, ⟨?_, hbase⟩, ?_⟩
    · change zeta ((w.D Z).host.g 0 * (w.D Z).host.g 1) ∈ fieldLL (w.D Z)
      simpa only [pow_zero, Nat.lcm_one_right] using
        FirstRowObstruction.actual_full_aux_roots_up_to_four w Z (c := 0) (by decide)
    · refine ⟨FirstRowObstruction.actual_full_aux_roots_up_to_four w Z (c := 1) (by decide), ?_⟩
      change GlobalTheory.CompRat.CurveOver Q.H (fieldLL D) (Nat.lcm M (15^1))
      simpa only [pow_one] using hC

private theorem source_of_geometry {D : D7} {q : KitClass D} {J : Core D} {c : ℕ} {X : DivX D}
    (g : IsGeoOf q J c X) :
    ∃ (pins : J.Q.Pins) (F : SrcFam (ambOf J.Q pins.1)), ParTie J.Q pins.1 F := by
  obtain ⟨T, h, Φ, _, _, _, rfl, _⟩ := g
  exact ⟨h.pins, Φ.F, Φ.t⟩

/-- Any realization of the original stronger geometry on the prescribed core
    must pass the fixed-field test, regardless of the chosen divisor or package class. -/
theorem curve_of_original_geometry {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) {q : KitClass (w.D Z)} {c : ℕ} {X : DivX (w.D Z)}
    (g : IsGeoOf q t.r.z.core.toCore c X) :
    GlobalTheory.CompRat.CurveOver t.r.z.core.Q.H (fieldLL (w.D Z))
      (Nat.lcm ((w.D Z).host.g 0 * (w.D Z).host.g 1) 15) := by
  obtain ⟨_, F, h⟩ := source_of_geometry g
  exact (matched_iff_curve t).1 ⟨F,h⟩

#print axioms matched_iff_curve
#print axioms curve_of_original_geometry
end FirstRowCriterion
