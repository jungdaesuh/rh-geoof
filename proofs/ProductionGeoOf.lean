import FormsPackage
import ProductionFamilies
import DivisorSource
import Development.AbelianVarietyTheory.Proofs.HeightProofs.ExistsTopOfCore
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.HermitianCodeWordStagesTypeNormsPrincipal
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NotGeoClFalse

noncomputable section

open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.L2.Pj Formalism.L2.Geo Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.GeoGraft
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
open GlobalTheory.Mem.Top.DivRec

attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace ProductionGeoOf

/-- Fixed canonical stage family for every `D : D7`, independent of any row or divisor. -/
def st0 (D : D7) : StFams D :=
  fun _ _ _ S κ => AllPrimesCheck.stFam0 S κ

/-- Fixed canonical kit class for `geoOf`, backed by `st0`. -/
def kitClass0 (D : D7) : KitClass D :=
  IsKitOf (st0 D)

/-- Every row carrying `RXs` over a compatible base realizes a genuine `HasFamily` witness
on its unchanged arithmetic core via `exists_top_of_core`, `LatticeSaturation`, and `FormsPackage`. -/
theorem hasFamily_of_rxs {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (hv : CompatibleBase.ContainsValues B) (u : RowsT K w Z Wt p0) (rx : RXs u) :
    Realization.HasFamily (kitClass0 (w.D Z)) u.r.z.core.toCore := by
  obtain ⟨T, hT, hTc⟩ := GlobalTheory.FinalJoin.exists_top_of_core (w.D Z) u.r.z.core.toCore
    rx.laws rx.rank
    (GlobalTheory.Mem.TypeNormPin.hermitianCodeWordStages_typeNorms_principal (w.st Z))
  obtain ⟨F, t, -⟩ := StageFamily.of_stage (w.st Z) hv T.Q hT.pins
  obtain ⟨G⟩ := LocalKits.familyData_nonempty (st0 (w.D Z)) F
  exact hTc ▸ FormsPackage.hasFamily hT t G

/-- Every row carrying `RXs` over a compatible base satisfies `GeoOver` for the real
geometric predicate `geoOf kitClass0` on every divisor `X`. -/
theorem geoOver_of_rxs {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (hv : CompatibleBase.ContainsValues B) (u : RowsT K w Z Wt p0) (rx : RXs u)
    (X : DivX (w.D Z)) :
    GeoOver (geoOf kitClass0 (w.D Z) u.r.z.core.toCore) X :=
  (Realization.rows_iff u rx kitClass0 X).2 (hasFamily_of_rxs hv u rx)

/-- Pre-divisor production rows with `Rx = RX` carry a genuine `HasFamily` witness for
the fixed global `kitClass0`. -/
theorem hasFamily_for_divisor_rows (N : NCondition) (S : SPosition) (Ox : OComponent₂) :
    StepW Pinned fun K _ _ _ w =>
      ∀ (Z : w.Lt) (l : Lv4 ⟨RX, N, S, Ox⟩ K w Z),
        Realization.HasFamily (kitClass0 (w.D Z)) l.what₂.r.z.core.toCore := by
  apply evG_all
  intro K
  apply (DivisorSource.large_values K).imp
  intro B f T _ hv _ _ _ w _ Z l
  exact hasFamily_of_rxs hv l.what₂ l.rx

/-- Pre-divisor production rows with `Rx = RX` satisfy `GeoOver (geoOf kitClass0 ...)`
for every divisor `X`. -/
theorem geoOver_for_divisor_rows (N : NCondition) (S : SPosition) (Ox : OComponent₂) :
    StepW Pinned fun K _ _ _ w =>
      ∀ (Z : w.Lt) (l : Lv4 ⟨RX, N, S, Ox⟩ K w Z) (X : DivX (w.D Z)),
        GeoOver (geoOf kitClass0 (w.D Z) l.what₂.r.z.core.toCore) X := by
  refine (hasFamily_for_divisor_rows N S Ox).trans (StepW.of_all ?_)
  intro K B f T w _ _ hw Z l X
  exact (Realization.rows_iff l.what₂ l.rx kitClass0 X).2 (hw Z l)

private theorem geo_heq
    {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
    {Z : w.Lt} {Wt : Set B.places.Pl} {p0 p0' : BaseLevelRowSide (w.D Z)}
    {t : RowsT K w Z Wt p0} {t' : RowsT K w Z Wt p0'}
    (e : p0 = p0') (h : HEq t t') {X : DivX (w.D Z)}
    (hX : geoOf kitClass0 (w.D Z) t'.r.z.core.toCore X) :
    geoOf kitClass0 (w.D Z) t.r.z.core.toCore X := by
  subst e
  obtain rfl := eq_of_heq h
  exact hX

/-- Strengthened `DivEx` for the real geometric predicate `geoOf kitClass0`, uniform over
arbitrary `N : NCondition` and `S : SPosition` (covering both `prmR` and `ThirdPlaceSeries`). -/
theorem divEx_geoOf (N : NCondition) (S : SPosition) :
    DivEx ⟨RX, N, S, OX (geoOf kitClass0)⟩ := by
  have keep : StepW Pinned Pinned := StepW.of_all fun _ _ _ _ _ _ _ hp => hp
  refine (keep.and (hasFamily_for_divisor_rows N S (OX (geoOf kitClass0)))).trans
    (StepW.of_all fun K B f T w _ _ h Z l => ?_)
  let pin : ColPin w := h.1.some
  let hp : GlobalTheory.Mem.HD.TupPins l.n.tp :=
    tupPins_of_muIsW (w.st Z) f T l.Wt w.I.xi l.what₂.mu l.n.tp l.n.xi
  let X₁ := x0 l.what₂.r.Z l.what₂.r.z.pins l.what₂.r.intersectionNumber_baseChange
  let X₂ := GlobalTheory.Mem.HD.ReQ.reQ l.n.tp hp w.I.sel pin.above X₁
  have bridge := (Realization.rows_iff l.what₂ l.rx kitClass0 X₂).2 (h.2 Z l)
  obtain ⟨X, inK, ⟨Xg, iM, hiM, rfl⟩, hG, hg⟩ := bridge
  let ch := GlobalTheory.Mem.HD.ReQ.reducedDivisorCharacter l.n.tp hp w.I.sel pin.above X₁
  obtain ⟨h1, h2⟩ := GlobalTheory.Mem.HD.ReQ.reLoc l.n.tp hp w.I.sel pin.above X₁
  let chr : DivisorCharacterCompatibility (w.D Z) (TC.cf w.I w.l Z) _ l.n.tp
      (GlobalTheory.GeoGraft.graft Xg X₂ iM hiM) := ⟨ch.Qp_iff, ch.eQPl, ch.qv_eq⟩
  refine ⟨GlobalTheory.GeoGraft.graft Xg X₂ iM hiM,
    ⟨{ Qp := qpIs_qpSet w pin Z l.n.tp l.n.xi hp, chr := chr,
       loc := ⟨h1, ⟨h2.qv_eq, h2.deg1, h2.ram, h2.off_g, h2.nu_eq, h2.typeDim_eq,
         h2.ZQ_eq, h2.quotientLocalValueFirst_eq⟩⟩,
       inK := inK, geo := hG }⟩,
    GlobalTheory.Mem.R3.exists_mjHTie l.what₂.r.Z _ rfl HEq.rfl, fun _ => rfl, ?_⟩
  intro O t hX hp0 ht
  exact ⟨⟨geo_heq hp0 ht (hX ▸ hg),
    lamAre_heq hp0 ht (hX ▸ lamAre_of_eq l.what₂.r.Z l.what₂.r.intersectionNumber_baseChange _ rfl)⟩⟩

/-- Direct specialization of `divEx_geoOf` to the `prmR` slot shape via `ProductionFamilies`. -/
theorem divEx_geoOf_prmR {hL : GlobalTheory.Published.LocalLanglandsGL} (N : NExt hL) :
    DivEx (prmR N SExt.none (geoOf kitClass0)).s :=
  ProductionFamilies.divEx_of_hasFamily N kitClass0
    (hasFamily_for_divisor_rows _ _ _)

/-- Drop-in replacement for `GlobalTheory.Mem.Top.Closing.divEx_geoCl` at `R = RX`,
replacing `anyGeometry` with the real geometric predicate `geoOf kitClass0`. -/
theorem divEx_geoCl_geoOf (N : NCondition) (S : SPosition) :
    DivEx ⟨RX, N, S, OX (geoCl (geoOf kitClass0))⟩ := by
  refine GlobalTheory.Mem.Top.Bl.StepW.trans (divEx_geoOf N S) (StepW.of_all ?_)
  intro K B f T w _ _ hw Z l
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := hw Z
    { g := l.g, coh := l.coh, Wt := l.Wt, p0 := l.p0, what₂ := l.what₂, rx := l.rx,
      nch := l.nch, n := l.n, xd := l.xd, chiT := l.chiT, nx := l.nx, col := l.col,
      real := l.real, dsig_eq := l.dsig_eq, del := l.del, sx := l.sx }
  refine ⟨Y, hY1, hY2, hY3, fun O t e1 e2 e3 => ?_⟩
  obtain ⟨o⟩ := hY4 O t e1 e2 e3
  exact ⟨⟨geoCl_of o.geo, o.lam⟩⟩

/-- Every divisor satisfying `geoCl (geoOf kitClass0)` carries genuine surfaces (`HasTrueSurf`). -/
theorem geoCl_geoOf_hasTrueSurf {D : D7} {J : Formalism.L2.Pj.Core D} {X : DivX D}
    (h : geoCl (geoOf kitClass0) D J X) : GlobalTheory.ShFam.Pad.HasTrueSurf X := by
  induction h with
  | base hg => exact hg.2
  | step _ _ _ ih => exact ih

#print axioms hasFamily_of_rxs
#print axioms geoOver_of_rxs
#print axioms hasFamily_for_divisor_rows
#print axioms geoOver_for_divisor_rows
#print axioms divEx_geoOf
#print axioms divEx_geoOf_prmR
#print axioms divEx_geoCl_geoOf
#print axioms geoCl_geoOf_hasTrueSurf

end ProductionGeoOf
