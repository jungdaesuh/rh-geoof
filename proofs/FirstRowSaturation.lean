import FirstRowMap
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsSelectedRealization

noncomputable section

open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
  Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT GlobalTheory.RealGeo

attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace OriginalFirstRowSaturation

open OriginalFirstRowMap

variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type}
  {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {T : CoreJ D}
  [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {ph : Fin D.R.m → ℂ} {F : Face D A}

/-- The scalar embedding of the original row map is the core's distinguished embedding. -/
theorem scalar_eq (B : GeoHalf T R ph) : res T (sg0 D A) = T.σ₀ := by
  rw [show sg0 D A = D.what₂.embLL from sgAt_mk _ R.hv0]
  exact res_embLL T B.fw.alg_eq B.fw.laws.pins.2.2.1

set_option synthInstance.maxHeartbeats 200000 in
/-- The same original row map, with its already equal scalar embedding made explicit. -/
def rowMap0 (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m) :
    rowSpace B M i →ₛₗ[T.σ₀] D.what₂.Mj ((i : ℕ) + 1) where
  toFun := rowMap B M i
  map_add' := map_add (rowMap B M i)
  map_smul' a f := by
    change rowMap B M i (a • f) = T.σ₀ a • rowMap B M i f
    rw [map_smulₛₗ]
    exact congrArg (fun z : ℂ => z • rowMap B M i f)
      (congrArg (fun e : T.Q.c.F →+* ℂ => e a) (scalar_eq B))

/-- Original arithmetic MjCusp, with the original weight and quotient volume.
The cusp subspace and map are explicit; no geometric family realization is assumed. -/
theorem mjCusp (B : GeoHalf T R ph) (hB : InGeo B) (M : MjTie R F)
    (h : LawsCore T.toCore) (hK : DV.KapDef D) (hR : PreChar R) (i : Fin D.R.m) :
    MjCusp h ((i : ℕ) + 1) (B.κ i) (volRec R F i) := by
  refine ⟨rowSpace B M i, rowMap0 B M i, ?_, ?_, ?_, ?_, ?_⟩
  · intro n v hv
    exact rowMap_independent B hB M i v hv
  · exact rowMap_span B M i
  · intro x hx
    obtain ⟨f, _, he⟩ := lattice_covered B M i x hx
    exact ⟨f, he⟩
  · intro f
    exact rowMap_integral_iff B hB M i f
  · intro f
    exact rowMap_norm B hB M h hK hR i f

section ActualRows

open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting Formalism.L2.Host

variable {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B} {w : ColW B f Tw}
  {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}

theorem rows_preChar (t : RowsT K w Z Wt p0) : PreChar t.r.z.R.toRealDat := by
  have hc := RealDat3.characterisation_of_weak t.r.z.pins.char t.exAt
  exact ⟨hc.lev, hc.grp.red_R, hc.grp.red_L, hc.grp.record,
    hc.fam, hc.models, hc.chain, hc.thP⟩

/-- Every actual arithmetic row with RXs satisfies the original named condition. -/
theorem rows_mjCusp (t : RowsT K w Z Wt p0) (rx : RXs t) (i : Fin (w.D Z).R.m) :
    MjCusp rx.laws ((i : ℕ) + 1) (t.r.z.geo.κ i)
      (volRec t.r.z.R.toRealDat t.r.z.F.lv2 i) :=
  mjCusp t.r.z.geo t.inGeo t.r.Y.mj rx.laws t.r.Y.kap (rows_preChar t) i

def firstIndex (D : D7) : Fin D.R.m := ⟨0, by have := D.R.two_le_m; omega⟩

theorem first_row_mjCusp (t : RowsT K w Z Wt p0) (rx : RXs t) :
    MjCusp rx.laws 1 (t.r.z.geo.κ (firstIndex (w.D Z)))
      (volRec t.r.z.R.toRealDat t.r.z.F.lv2 (firstIndex (w.D Z))) :=
  rows_mjCusp t rx (firstIndex (w.D Z))

/-- In the actual selected branch the same LawsCore works for every original row. -/
theorem selected_rows_mjCusp {hL : GlobalTheory.Published.LocalLanglandsGL}
    {N : NExt hL} {Γ : GeoP} {p : Prm hL} (hp : p = prmR N SExt.none Γ)
    {K : Ctx} (q : WPt p.s K) :
    ∃ h : LawsCore q.x.what₂.r.z.core.toCore, ∀ i : Fin (q.w.D q.Z).R.m,
      MjCusp h ((i : ℕ) + 1) (q.x.what₂.r.z.geo.κ i)
        (volRec q.x.what₂.r.z.R.toRealDat q.x.what₂.r.z.F.lv2 i) := by
  obtain ⟨rx⟩ := R3.SelectionPairing.rx_at hp q
  exact ⟨rx.laws, rows_mjCusp q.x.what₂ rx⟩

theorem selected_first_row_mjCusp {hL : GlobalTheory.Published.LocalLanglandsGL}
    {N : NExt hL} {Γ : GeoP} {p : Prm hL} (hp : p = prmR N SExt.none Γ)
    {K : Ctx} (q : WPt p.s K) :
    ∃ h : LawsCore q.x.what₂.r.z.core.toCore,
      MjCusp h 1 (q.x.what₂.r.z.geo.κ (firstIndex (q.w.D q.Z)))
        (volRec q.x.what₂.r.z.R.toRealDat q.x.what₂.r.z.F.lv2 (firstIndex (q.w.D q.Z))) := by
  obtain ⟨rx⟩ := R3.SelectionPairing.rx_at hp q
  exact ⟨rx.laws, first_row_mjCusp q.x.what₂ rx⟩

end ActualRows

end OriginalFirstRowSaturation

#print axioms OriginalFirstRowSaturation.scalar_eq
#print axioms OriginalFirstRowSaturation.rowMap0
#print axioms OriginalFirstRowSaturation.mjCusp
#print axioms OriginalFirstRowSaturation.rows_preChar
#print axioms OriginalFirstRowSaturation.rows_mjCusp
#print axioms OriginalFirstRowSaturation.first_row_mjCusp
#print axioms OriginalFirstRowSaturation.selected_rows_mjCusp
#print axioms OriginalFirstRowSaturation.selected_first_row_mjCusp
