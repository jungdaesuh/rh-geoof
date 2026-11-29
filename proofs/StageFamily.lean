import CompatibleBase
import RayCriterion

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.Inhab Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
open GlobalTheory.CompRat GlobalTheory.MomOne.Basic GroundTheory.Global
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace StageFamily

/-- On a stage carrying the chosen coefficients, one source family matches all
    the rows of every pinned parameter Q on that same stage. -/
theorem of_stage (X : Stages) (h : CompatibleBase.ContainsValues X.B)
    (Q : Par X.toD7) (hp : Q.Pins) :
    ∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F ∧ F.κs.l.A = 15 ^ 1 := by
  let M := X.B.host.g 0 * X.B.host.g 1
  let n := CompatibleBase.level X.B.toPre
  have hn : 0 < n := CompatibleBase.level_pos _
  have hM : 2 ≤ M := by
    have h0 := (X.B.host.g_prime 0).two_le
    have h1 := (X.B.host.g_prime 1).two_le
    dsimp [M]; nlinarith
  have h15 : 15 ∣ n := Nat.dvd_lcm_right M 15
  have hn2 : 2 ≤ n := by have := Nat.le_of_dvd hn h15; omega
  have hr : Q.H.rt0 ∈ fieldLL X.toD7 := by
    rw [hp.1.2.2.1]
    exact X.B.fixedField_le_coefficientField (X.B.KsC_le_LL0C
      (X.B.imField_le_KsC ⟨X.B.host.sqrtMinusD, rfl⟩))
  have hd : Q.H.d = X.B.host.d := hp.1.1
  have he : CanonicalWeber.values Q.H.d n Q.H.d_prime.pos hn = CompatibleBase.values X.B.toPre := by
    unfold CompatibleBase.values; simp only [hd]; rfl
  have hc : CurveOver Q.H (fieldLL X.toD7) n := by
    apply (CanonicalWeber.curve_iff Q.H _ n hn hr).2
    intro z hz
    exact h z (he ▸ (CanonicalWeber.mem_all_values Q.H hn z).2 hz)
  have hb := (GlobalTheory.FinalJoin.CurveField.curveOver_of_weberIn _ Q.H (fieldLL X.toD7) n hn).2
    M (Nat.dvd_lcm_left M 15) hc
  apply FirstRowMatchedFamily.exists_matched_family Q hp 1 (by decide)
  change (ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta M ∈ fieldLL X.toD7 ∧ _) ∧ _
  refine ⟨⟨CurveWeber.zeta_mem_of_curveOver Q.H _ hM hb, hb⟩, ?_⟩
  rw [pow_one]
  change ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta n ∈ fieldLL X.toD7 ∧ CurveOver Q.H (fieldLL X.toD7) n
  exact ⟨CurveWeber.zeta_mem_of_curveOver Q.H _ hn2 hc, hc⟩

/-- A test against the class field itself on a previously fixed original row. -/
theorem rows_iff_ray {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B} {w : ColW B f Tw}
    {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)} (t : RowsT K w Z Wt p0) :
    let Q := t.r.z.core.Q
    let n := CompatibleBase.level B.toPre
    (∃ F : SrcFam (ambOf Q t.r.z.geo.fw.laws.pins.1), ParTie Q t.r.z.geo.fw.laws.pins.1 F) ↔
      ((Modulus.ofNat (K := RayCriterion.hostQuadratic Q.H) n (CompatibleBase.level_pos B.toPre).ne').rayClassField ℂ).restrictScalars ℚ ≤ fieldLL (w.D Z) := by
  dsimp only
  let Q := t.r.z.core.Q
  have hr := CurveWeber.actual_root_mem t
  have hn := CompatibleBase.level_pos B.toPre
  exact ((FirstRowCriterion.matched_iff_curve t).trans (CanonicalWeber.curve_iff Q.H _ _ hn hr)).trans
    (RayCriterion.host_ray_le_iff_weber Q.H (okPair Q.H.d Q.H.d_prime.pos) (CanonicalWeber.lattice Q.H)
      hn.ne' _ hr).symm

#print axioms of_stage
#print axioms rows_iff_ray
end StageFamily
