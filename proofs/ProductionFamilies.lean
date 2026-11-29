import Realization
import ProducerReduction

noncomputable section
namespace ProductionFamilies

open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
open GlobalTheory.Mem.Top.DivRec NumberField IsDedekindDomain

attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {hL : GlobalTheory.Published.LocalLanglandsGL}

/-- The actual pre-divisor Lv4 already carries RXs. A same-core family therefore
produces the genuine geometry on the original reduced divisor before grafting. -/
theorem exists_divT_of_family (N : NExt hL)
    (q : ∀ D : D7, GlobalTheory.ShFam.KitClass D)
    {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    (w : ColW B f T) (pin : ColPin w) (Z : w.Lt)
    (l : Lv4 (prmR N SExt.none (GlobalTheory.Mem.Top.Bl.geoOf q)).s K w Z)
    (family : Realization.HasFamily (q _) l.what₂.r.z.core.toCore) :
    ∃ Y : DivX (w.D Z), Nonempty (DivT l.n Y) ∧ MjAre l.what₂.r.Z Y ∧
      (∀ σ, Y.kapR σ = kapSharp (w.D Z)) ∧ LamAre l.what₂.r.Z Y ∧
      GlobalTheory.Mem.Top.Bl.geoOf q (w.D Z) l.what₂.r.z.core.toCore Y := by
  let hp : GlobalTheory.Mem.HD.TupPins l.n.tp :=
    tupPins_of_muIsW (w.st Z) f T l.Wt w.I.xi l.what₂.mu l.n.tp l.n.xi
  let X₁ := x0 l.what₂.r.Z l.what₂.r.z.pins l.what₂.r.intersectionNumber_baseChange
  let X₂ := GlobalTheory.Mem.HD.ReQ.reQ l.n.tp hp w.I.sel pin.above X₁
  have bridge := (Realization.rows_iff l.what₂ l.rx q X₂).2 family
  obtain ⟨X, inK, ⟨Xg, iM, hiM, rfl⟩, hG, hg⟩ := bridge
  let ch := GlobalTheory.Mem.HD.ReQ.reducedDivisorCharacter l.n.tp hp w.I.sel pin.above X₁
  obtain ⟨h1, h2⟩ := GlobalTheory.Mem.HD.ReQ.reLoc l.n.tp hp w.I.sel pin.above X₁
  let chr : DivisorCharacterCompatibility (w.D Z) (TC.cf w.I w.l Z) _ l.n.tp
      (GlobalTheory.GeoGraft.graft Xg X₂ iM hiM) := ⟨ch.Qp_iff, ch.eQPl, ch.qv_eq⟩
  refine ⟨GlobalTheory.GeoGraft.graft Xg X₂ iM hiM,
    ⟨{ Qp := qpIs_qpSet w pin Z l.n.tp l.n.xi hp, chr := chr, loc := ⟨h1, ?_⟩,
       inK := inK, geo := hG }⟩,
    GlobalTheory.Mem.R3.exists_mjHTie l.what₂.r.Z _ rfl HEq.rfl, fun _ => rfl,
    lamAre_of_eq l.what₂.r.Z l.what₂.r.intersectionNumber_baseChange _ rfl, hg⟩
  exact ⟨h2.qv_eq, h2.deg1, h2.ram, h2.off_g, h2.nu_eq, h2.typeDim_eq,
    h2.ZQ_eq, h2.quotientLocalValueFirst_eq⟩

private theorem geo_heq (q : ∀ D : D7, GlobalTheory.ShFam.KitClass D)
    {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
    {Z : w.Lt} {Wt : Set B.places.Pl} {p0 p0' : BaseLevelRowSide (w.D Z)}
    {t : RowsT K w Z Wt p0} {t' : RowsT K w Z Wt p0'}
    (e : p0 = p0') (h : HEq t t') {X : DivX (w.D Z)}
    (hX : GlobalTheory.Mem.Top.Bl.geoOf q (w.D Z) t'.r.z.core.toCore X) :
    GlobalTheory.Mem.Top.Bl.geoOf q (w.D Z) t.r.z.core.toCore X := by
  subst e
  obtain rfl := eq_of_heq h
  exact hX

/-- An eventual family supply at the actual pre-divisor stage is enough for the
strengthened original DivEx. No chosen divisor, WPt, or Reads witness is an input. -/
theorem divEx_of_hasFamily (N : NExt hL)
    (q : ∀ D : D7, GlobalTheory.ShFam.KitClass D)
    (input : StepW Pinned fun K _ _ _ w =>
      ∀ (Z : w.Lt) (l : Lv4 (prmR N SExt.none (GlobalTheory.Mem.Top.Bl.geoOf q)).s K w Z),
        Realization.HasFamily (q _) l.what₂.r.z.core.toCore) :
    DivEx (prmR N SExt.none (GlobalTheory.Mem.Top.Bl.geoOf q)).s := by
  have keep : StepW Pinned Pinned := StepW.of_all fun _ _ _ _ _ _ _ hp => hp
  exact (keep.and input).trans (StepW.of_all fun _ _ _ _ w _ _ h Z l => by
    obtain ⟨Y, h1, h2, h3, h4, h5⟩ := exists_divT_of_family N q w h.1.some Z l (h.2 Z l)
    refine ⟨Y, h1, h2, h3, ?_⟩
    intro O t hX hp ht
    exact ⟨⟨geo_heq q hp ht (hX ▸ h5), lamAre_heq hp ht (hX ▸ h4)⟩⟩)

/-- A pointwise family supply is a sufficient special case of the eventual result. -/
theorem divEx_of_all_hasFamily (N : NExt hL)
    (q : ∀ D : D7, GlobalTheory.ShFam.KitClass D)
    (input : ∀ {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T),
      Pinned K B f T w → ∀ (Z : w.Lt)
        (l : Lv4 (prmR N SExt.none (GlobalTheory.Mem.Top.Bl.geoOf q)).s K w Z),
        Realization.HasFamily (q _) l.what₂.r.z.core.toCore) :
    DivEx (prmR N SExt.none (GlobalTheory.Mem.Top.Bl.geoOf q)).s :=
  divEx_of_hasFamily N q (StepW.of_all fun _ _ _ _ w _ _ hp => input w hp)

#print axioms exists_divT_of_family
#print axioms divEx_of_hasFamily
#print axioms divEx_of_all_hasFamily

end ProductionFamilies
