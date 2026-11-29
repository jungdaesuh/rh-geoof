import FirstRowModel
import FirstRowToroidal

noncomputable section
namespace FirstRowTower

open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- Each prescribed row extends to a geometric system across levels.
    The dependent triple equality fixes the original level, defining datum and moduli scheme simultaneously. -/
theorem exact_signature {D : D7} (Q : Par D) (p : Q.Pins) {j : ℕ} (hj : InR D j) :
    ∃ S : Sig (ambOf Q p.1) D.R.r (D.R.sigW j).1,
      (⟨Q.l, S.Dw, S.Xo Q.l⟩ : MD Q.H) = ⟨Q.l, Q.Dw j, Q.Xo j⟩ := by
  have hd := p.2.2.2 j hj
  have hrank : (Q.Dw j).p + (Q.Dw j).q = D.R.r := by
    rw [hd.1, hd.2.1]
    exact Formalism.L2.Geo.sigW_sum D hj.1 hj.2
  have htwo := Formalism.L2.Geo.two_le_r D
  have hpq : 1 ≤ (Q.Dw j).p + (Q.Dw j).q := hrank.ge.trans' (one_le_two.trans htwo)
  let X := FirstRowModel.extendLevel Q hpq
  obtain ⟨sys, ⟨tor⟩⟩ := FirstRowToroidalProbe.system _ Q.H (Q.Dw j) hpq X
  let S : Sig (ambOf Q p.1) D.R.r (D.R.sigW j).1 :=
    ⟨Q.Dw j, hd.1, hrank, htwo, X, sys, tor⟩
  refine ⟨S, ?_⟩
  change (⟨Q.l, Q.Dw j, FirstRowModel.extendLevel Q hpq Q.l⟩ : MD Q.H) = _
  rw [FirstRowModel.extendLevel_self]

/-- Unconditional specialization to the actual first row of the original divisor inputs. -/
theorem original_first {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) :
    let Q := t.r.z.core.Q
    let p := t.r.z.geo.fw.laws.pins
    let D := (w.st Z).toD7
    ∃ S : Sig (ambOf Q p.1) D.R.r (D.R.sigW 1).1,
      (⟨Q.l, S.Dw, S.Xo Q.l⟩ : MD Q.H) = ⟨Q.l, Q.Dw 1, Q.Xo 1⟩ :=
  exact_signature t.r.z.core.Q t.r.z.geo.fw.laws.pins ⟨le_rfl, one_le_two.trans (w.D Z).R.two_le_m⟩

#print axioms exact_signature
#print axioms original_first
end FirstRowTower
