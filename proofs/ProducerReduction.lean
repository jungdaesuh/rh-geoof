import ExactRealization
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.TupPinsOfMuIsW

noncomputable section
namespace OriginalProducer
open GlobalTheory.Mem.Top.DivRec
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  NumberField IsDedekindDomain

attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- The missing assertion is indexed by the actual original input, including its selected divisor and core. -/
def RealizesRows (Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D) : Prop :=
  ∀ {𝒮 : Slots} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T) (pin : ColPin w) (Z : w.Lt) (l : Lv4 𝒮 K w Z),
    let hp : GlobalTheory.Mem.HD.TupPins l.n.tp := tupPins_of_muIsW (w.st Z) f T l.Wt w.I.xi l.what₂.mu l.n.tp l.n.xi
    let X₁ := x0 l.what₂.r.Z l.what₂.r.z.pins l.what₂.r.intersectionNumber_baseChange
    let X₂ := GlobalTheory.Mem.HD.ReQ.reQ l.n.tp hp w.I.sel pin.above X₁

    ∃ (c : ℕ) (T' : Formalism.L2.Pj.Top (w.D Z)) (h : Formalism.L2.Pj.LawsP T')
      (Φ : GlobalTheory.ShFam.FamOver (Q _) T' h c),
      T'.toCore = l.what₂.r.z.core.toCore ∧ ∃ m, Φ.Reads X₂ m

variable {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem exists_divT_of_realizes (Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D) (input : RealizesRows Q) {𝒮 : Slots} {K : Ctx} (w : ColW B f T) (pin : ColPin w) (Z : w.Lt) (l : Lv4 𝒮 K w Z) :
    ∃ Y : DivX (w.D Z), Nonempty (DivT l.n Y) ∧ MjAre l.what₂.r.Z Y ∧ (∀ σ, Y.kapR σ = kapSharp (w.D Z)) ∧
      LamAre l.what₂.r.Z Y ∧ geoOf Q (w.D Z) l.what₂.r.z.core.toCore Y := by
  let hp : GlobalTheory.Mem.HD.TupPins l.n.tp := tupPins_of_muIsW (w.st Z) f T l.Wt w.I.xi l.what₂.mu l.n.tp l.n.xi
  let X₁ := x0 l.what₂.r.Z l.what₂.r.z.pins l.what₂.r.intersectionNumber_baseChange
  let X₂ := GlobalTheory.Mem.HD.ReQ.reQ l.n.tp hp w.I.sel pin.above X₁

  have bridge := input (𝒮 := 𝒮) (K := K) w pin Z l
  obtain ⟨X, inK, ⟨Xg, iM, hiM, rfl⟩, hG, hg⟩ :=
    (GenuineRowSections.geoOver_iff_realization Q l.what₂.r.z.core.toCore X₂).2 bridge
  let c := GlobalTheory.Mem.HD.ReQ.reducedDivisorCharacter l.n.tp hp w.I.sel pin.above X₁
  obtain ⟨h1, h2⟩ := GlobalTheory.Mem.HD.ReQ.reLoc l.n.tp hp w.I.sel pin.above X₁
  let chr : DivisorCharacterCompatibility (w.D Z) (TC.cf w.I w.l Z) _ l.n.tp (GlobalTheory.GeoGraft.graft Xg X₂ iM hiM) := ⟨c.Qp_iff, c.eQPl, c.qv_eq⟩
  refine ⟨GlobalTheory.GeoGraft.graft Xg X₂ iM hiM,
    ⟨{ Qp := qpIs_qpSet w pin Z l.n.tp l.n.xi hp, chr := chr, loc := ⟨h1, ?_⟩, inK := inK, geo := hG }⟩,
    GlobalTheory.Mem.R3.exists_mjHTie l.what₂.r.Z _ rfl HEq.rfl, fun _ => rfl,
    lamAre_of_eq l.what₂.r.Z l.what₂.r.intersectionNumber_baseChange _ rfl, hg⟩
  exact ⟨h2.qv_eq, h2.deg1, h2.ram, h2.off_g, h2.nu_eq, h2.typeDim_eq, h2.ZQ_eq, h2.quotientLocalValueFirst_eq⟩
private theorem geo_heq (Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D) {K : Ctx} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 p0' : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0}
    {t' : RowsT K w Z Wt p0'} (e : p0 = p0') (h : HEq t t') {X : DivX (w.D Z)} (hX : geoOf Q (w.D Z) t'.r.z.core.toCore X) : geoOf Q (w.D Z) t.r.z.core.toCore X := by
  subst e
  obtain rfl := eq_of_heq h
  exact hX

theorem divEx_of_realizes (Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D) (input : RealizesRows Q)
    (𝒮 : Slots) (hOx : 𝒮.Ox = OX (geoOf Q)) : DivEx 𝒮 :=
  StepW.of_all fun _ _ _ _ w _ _ hpin Z l =>
    let ⟨Y, h1, h2, h3, h4, h5⟩ := exists_divT_of_realizes Q input w hpin.some Z l
    ⟨Y, h1, h2, h3, fun O t hX hp ht => by
      rw [hOx]
      exact ⟨⟨geo_heq Q hp ht (hX ▸ h5), lamAre_heq hp ht (hX ▸ h4)⟩⟩⟩

#print axioms divEx_of_realizes
end OriginalProducer
