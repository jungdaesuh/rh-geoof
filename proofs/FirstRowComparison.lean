import FirstRowSaturation
import FirstRowGeometricSaturation
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.AMiEqAMinusQ

noncomputable section
namespace FirstRowComparison

open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Pj
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.RealGeo
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl Formalism.L2.Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar

private theorem move_core {D : D7} {J J' : Core D} (e : J = J') {h : LawsCore J} {h' : LawsCore J'}
    {j : ℕ} {w : WeightFamilies.Wt D j} {vol : ℝ} (hm : MjCusp h j w vol) :
    MjCusp h' j w vol := by cases e; exact hm

variable {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B} {w : ColW B f Tw}
  {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}

/-- With a genuine family over the supplied arithmetic core, its own cusp forms
    recover the original lattices, complex spans and scaled norms. -/
theorem saturation_on_same_core (t : RowsT K w Z Wt p0) (rx : RXs t)
    {q : KitClass (w.D Z)} {U : Formalism.L2.Pj.Top (w.D Z)} {hU : LawsP U} {c : ℕ}
    (Φ : FamOver q U hU c) (e : t.r.z.core.toCore = U.toCore) (i : Fin (w.D Z).R.m) :
    Φ.P.MjSat ((i : ℕ) + 1) (volRec t.r.z.R.toRealDat t.r.z.F.lv2 i) := by
  have hm := OriginalFirstRowSaturation.rows_mjCusp t rx i
  have hk := KapIs.eq (κ := t.r.z.geo.κ) t.r.z.geo.fw.kap ⟨(w.D Z).eTau.symm 1⟩
  have hw := GlobalTheory.RecordWeightVec.wtOf_kapTop (w.D Z) t.r.Y.kap i
  have hweight : (t.r.z.geo.κ i).n = (w.D Z).R.nV ∧
      Formalism.L2.Geo.wtOf (t.r.z.geo.κ i) = DV.kapW (w.D Z) ((i : ℕ) + 1) := by
    rw [hk]
    exact hw
  exact FirstRowGeometricSaturation.candidate_mjSat Φ (inR i) hweight.1 hweight.2 (move_core e hm)

/-- On an original selected first row, the selection theorem supplies the same core's laws. -/
theorem selected_first {hL : GlobalTheory.Published.LocalLanglandsGL}
    {N : NExt hL} {Γ : GeoP} {p : Prm hL} (hp : p = prmR N SExt.none Γ)
    {K : Ctx} (a : WPt p.s K) {q : KitClass (a.w.D a.Z)}
    {U : Formalism.L2.Pj.Top (a.w.D a.Z)} {hU : LawsP U} {c : ℕ} (Φ : FamOver q U hU c)
    (e : a.x.what₂.r.z.core.toCore = U.toCore) :
    Φ.P.MjSat 1 (volRec a.x.what₂.r.z.R.toRealDat a.x.what₂.r.z.F.lv2
      (OriginalFirstRowSaturation.firstIndex (a.w.D a.Z))) := by
  obtain ⟨rx⟩ := R3.SelectionPairing.rx_at hp a
  exact saturation_on_same_core a.x.what₂ rx Φ e (OriginalFirstRowSaturation.firstIndex _)

#print axioms saturation_on_same_core
#print axioms selected_first
end FirstRowComparison
