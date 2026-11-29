import CrossModelLattice
import RowTransport
import ChartLift
import LocalKits
import Provenance

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.LocM
open GlobalTheory.LocM.Cht
open Formalism.MainNotions.DIV.Cons (SCF intO)

namespace LatticeSaturation

private theorem generic_with_heq {D : D7} {A : Amb D} {N j p : ℕ}
    {S : Sig A N j} {κ : Lv A} (ct : At S κ p)
    {m : MD A.H} (hm : m = ⟨κ.l, S.Dw, S.Xo κ.l⟩)
    {c₁ : Coeff m.1} (hle : c₁.F ≤ κ.c.F) {C : SCF p}
    (f₁ : c₁.F →+* ↥C.S) (f₂ : κ.c.F →+* ↥C.S)
    (he : f₂.comp (IntermediateField.inclusion hle).toRingHom = f₁)
    (hb : ∀ a : κ.c.V ct.W, ‖f₂ a.val‖ ≤ 1)
    (x : Sp ↥C.S ⟶ m.2.2.XF c₁) (hx : x ≫ pullback.snd _ _ = spMap f₁) :
    ∃ (g : ct.YY.i.c.F →+* ↥C.S) (q : Sp ↥C.S ⟶ (S.Xo ct.YY.i.l).XF ct.YY.i.c),
      HEq g f₂ ∧ (∀ a : ct.YY.i.c.V ct.W, ‖g a.val‖ ≤ 1) ∧
      q ≫ pullback.snd _ _ = spMap g ∧
      HEq (q ≫ pullback.fst _ _) (x ≫ pullback.fst _ _) := by
  rw [RowTransport.selected_index ct]
  obtain ⟨q, hq, hxq⟩ := RowTransport.generic_point hm hle f₁ f₂ he x hx
  exact ⟨f₂, q, HEq.rfl, hb, hq, hxq⟩

private theorem equiv_on_selected_chart {D : D7} {A : Amb D} {N j p : ℕ}
    {S : Sig A N j} {κ : Lv A} (ct : At S κ p)
    {m : MD A.H} (hm : m = ⟨κ.l, S.Dw, S.Xo κ.l⟩)
    {c₁ : Coeff m.1} (hle : c₁.F ≤ κ.c.F)
    {O₁ : Type} [CommRing O₁] {β₁ : O₁ →+* c₁.F}
    (Y₁ : Model m.2.2 c₁ β₁)
    {la₁ : HeightOneSpectrum (𝓞 c₁.F)} (hB₁ : PointsOfFlagModel.BaseAt la₁ β₁)
    (T₀ : CDVR) (hT₀ : T₀.FinRes) (io₁ : c₁.F →+* T₀.Fr) (e_ram : ℕ)
    (ho₁ : OverLa la₁ T₀.V io₁ e_ram)
    (x₀ : Sp T₀.Fr ⟶ m.2.2.X)
    (hxs₀ : x₀ ≫ m.2.2.s = spMap (io₁.comp (IntermediateField.inclusion c₁.le).toRingHom))
    (G₀ : SAB A.H (Sp T₀.V)) (t₀' : SAB A.H (Sp T₀.Fr))
    (m1₀ : SABMap t₀' m.2.2.univ.t x₀)
    (m2₀ : SABMap t₀' G₀ (spMap (algebraMap T₀.V T₀.Fr)))
    {C : SCF p} (P₁ : PointsOfFlagModel.PtC Y₁ C)
    (eF : T₀.Fr →+* ↥C.S)
    (a1 : eF.comp io₁ = P₁.fK)
    (a2 : ∀ a : T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ ≤ 1)
    (a3 : ∀ a ∈ maximalIdeal T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ < 1)
    (a4 : P₁.y ≫ pullback.fst _ _ = spMap eF ≫ x₀)
    {la₂ : HeightOneSpectrum (𝓞 κ.c.F)}
    (hB₂ : PointsOfFlagModel.BaseAt la₂ (κ.c.V ct.W).subtype)
    (f₂ : κ.c.F →+* ↥C.S)
    (hf₂ : f₂.comp (IntermediateField.inclusion hle).toRingHom = P₁.fK)
    (hcompat₂ : ∀ x : κ.c.F, ‖f₂ x‖ ≤ 1 ↔ la₂.valuation κ.c.F x ≤ 1)
    (i : Idx A.H p) (hi : i = ⟨κ.l, κ.c, κ.good p ct.hp⟩)
    (P₂ : PointsOfFlagModel.PtC (ct.Y i) C)
    (hP₂fK : HEq P₂.fK f₂)
    (hP₂y : HEq (P₂.y ≫ pullback.fst _ _) (P₁.y ≫ pullback.fst _ _))
    (A₁ : DatAt Y₁ P₁) (A₂ : DatAt (ct.Y i) P₂) :
    ∃ e : A₂.Ylat ≃ₗ[𝓞 D.host.E] A₁.Ylat, ∀ a b, A₁.beta (e a) (e b) = A₂.beta a b := by
  subst hm
  subst hi
  obtain rfl := eq_of_heq hP₂fK
  have hsame : P₂.y ≫ pullback.fst _ _ = P₁.y ≫ pullback.fst _ _ := eq_of_heq hP₂y
  exact CrossModelLattice.exists_equiv_across_coeff hle Y₁ (ct.Y ⟨κ.l, κ.c, κ.good p ct.hp⟩) hB₁ hB₂
    T₀ hT₀ io₁ e_ram ho₁ x₀ hxs₀ G₀ t₀' m1₀ m2₀ ct.hp P₁ P₂ eF a1 a2 a3 a4
    hf₂ hsame hcompat₂ A₁ A₂

private theorem match_of_w_eq {D : D7} {Q : Par D} {G : In66 Q} {j p : ℕ}
    {Lev : Type} (locOf : ∀ w : Dat D Lev, ModuliIntegralCharts.Loc D w.N w.j p)
    {w₁ w₂ : Dat D Lev} (hw : w₁ = w₂)
    {z : PointsOfFlagModel.Pt (G.Tw j p) .yy}
    (h₂ : ∃ η : (locOf w₂).Pt (locOf w₂).YY, (locOf w₂).fld η = PointsOfFlagModel.fld z ∧
      ∀ A₁ : DatAt ((G.Tw j p).Y z.1) z.2.2.1,
        ∃ e : (locOf w₂).Ylat η ≃ₗ[𝓞 D.host.E] A₁.Ylat,
          ∀ a b, A₁.beta (e a) (e b) = (locOf w₂).be η a b) :
    ∃ η : (locOf w₁).Pt (locOf w₁).YY, (locOf w₁).fld η = PointsOfFlagModel.fld z ∧
      ∀ A₁ : DatAt ((G.Tw j p).Y z.1) z.2.2.1,
        ∃ e : (locOf w₁).Ylat η ≃ₗ[𝓞 D.host.E] A₁.Ylat,
          ∀ a b, A₁.beta (e a) (e b) = (locOf w₁).be η a b := by
  subst hw
  exact h₂

private theorem match_of_loc_eq {D : D7} {Q : Par D} {G : In66 Q} {N j_loc j_row p : ℕ}
    {loc₁ loc₂ : ModuliIntegralCharts.Loc D N j_loc p} (h : loc₁ = loc₂)
    {z : PointsOfFlagModel.Pt (G.Tw j_row p) .yy}
    (h₂ : ∃ η : loc₂.Pt loc₂.YY, loc₂.fld η = PointsOfFlagModel.fld z ∧
      ∀ A₁ : DatAt ((G.Tw j_row p).Y z.1) z.2.2.1,
        ∃ e : loc₂.Ylat η ≃ₗ[𝓞 D.host.E] A₁.Ylat,
          ∀ a b, A₁.beta (e a) (e b) = loc₂.be η a b) :
    ∃ η : loc₁.Pt loc₁.YY, loc₁.fld η = PointsOfFlagModel.fld z ∧
      ∀ A₁ : DatAt ((G.Tw j_row p).Y z.1) z.2.2.1,
        ∃ e : loc₁.Ylat η ≃ₗ[𝓞 D.host.E] A₁.Ylat,
          ∀ a b, A₁.beta (e a) (e b) = loc₁.be η a b := by
  subst h
  exact h₂

private theorem saturated_on_pi {D : D7} {Q : Par D} {pin : Q.PinHost} {F : SrcFam (ambOf Q pin)}
    (t : ParTie Q pin F) (G : In66 Q) (hTw : G.PinTower)
    {j : ℕ} (h1 : 1 ≤ j) (hm : j < D.R.m)
    (la : HeightOneSpectrum (𝓞 Q.c.F)) [hp : Fact (WeightAlgebra.resCh la).Prime]
    (z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy)
    (hz : G.IsAlgPt j la z)
    (jC : JC D) (hjC : ∀ v, JcPin D (WeightAlgebra.resCh la) v (jC (WeightAlgebra.resCh la) v))
    (stF : StFam (F.sigW j) F.κg)
    (cts : Ats (F.sigW j) F.κg) (hats : cts.Over jC) :
    ∃ η : (Loc.pi (fun v => (stF.st (cts (WeightAlgebra.resCh la) v)).fix.loc)).Pt
        (Loc.pi (fun v => (stF.st (cts (WeightAlgebra.resCh la) v)).fix.loc)).YY,
      (Loc.pi (fun v => (stF.st (cts (WeightAlgebra.resCh la) v)).fix.loc)).fld η =
        PointsOfFlagModel.fld z ∧
      ∀ A₁ : DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1,
        ∃ e : (Loc.pi (fun v => (stF.st (cts (WeightAlgebra.resCh la) v)).fix.loc)).Ylat η
            ≃ₗ[𝓞 D.host.E] A₁.Ylat,
          ∀ a b, A₁.beta (e a) (e b) =
            (Loc.pi (fun v => (stF.st (cts (WeightAlgebra.resCh la) v)).fix.loc)).be η a b := by
  let p := WeightAlgebra.resCh la
  rcases hz with ⟨T₀, io₁, e_ram, y₀, ho₁, hy₀, hLies⟩
  let : Algebra Q.c.F T₀.Fr := io₁.toAlgebra
  rcases y₀.2.2 with ⟨G₀, t₀', m1₀, m2₀, -⟩
  rcases hLies with ⟨hv, eF, a1, a2, a3, a4, -⟩
  have hB₁ : PointsOfFlagModel.BaseAt la ((G.Tw j p).β z.1) := by
    rw [hv]
    exact ((hTw j h1 hm p hp.out).1 (lamOf la)).1
  obtain ⟨v, la₂, f₂, hf₂, hnorm₂, hmem₂, hB₂⟩ :=
    SingleEmbeddingVal.exists_extension_with_place F.κg z.2.1 t.le z.2.2.1.fK (jC p) hjC
  have hW : (cts p v).W = placeW D p v (jC p v) := hats p v
  have hb : ∀ a : F.κg.c.V (cts p v).W, ‖f₂ a.val‖ ≤ 1 := fun a =>
    (hnorm₂ a.val).2 ((hmem₂ a.val).1 (hW ▸ a.property))
  have hB₂' : PointsOfFlagModel.BaseAt la₂ (F.κg.c.V (cts p v).W).subtype := by
    rw [hW]
    exact hB₂
  obtain ⟨g, q, hg, hbg, hq, hxq⟩ :=
    generic_with_heq (cts p v) (t.same j ⟨h1, hm.le⟩) t.le z.2.2.1.fK f₂ (RingHom.ext hf₂) hb
      z.2.2.1.y z.2.2.1.y_over
  let alg := (g.comp ((cts p v).YY.i.c.V (cts p v).W).subtype).codRestrict (intO ↥z.2.1.S) hbg
  obtain ⟨y_cht, hy_cht, hf_cht⟩ := ChartLift.exists_point_over (cts p v).YY z.2.1 g q hq alg rfl
  refine ⟨⟨v, y_cht.toPt⟩, rfl, fun A₁ => ?_⟩
  exact equiv_on_selected_chart (cts p v) (t.same j ⟨h1, hm.le⟩) t.le
    ((G.Tw j p).Y z.1) hB₁ T₀ hy₀ io₁ e_ram ho₁ y₀.1.x y₀.1.x_over
    G₀ t₀' m1₀ m2₀ z.2.2.1 eF a1 a2 a3 a4 hB₂' f₂ (RingHom.ext hf₂) hnorm₂
    (cts p v).YY.i (RowTransport.selected_index (cts p v)) y_cht.toPt.P
    (by change HEq y_cht.P.fK f₂; rw [hf_cht]; exact hg)
    (by change HEq (y_cht.P.y ≫ pullback.fst _ _) _; rw [hy_cht]; exact hxq)
    A₁ ((cts p v).dat y_cht.toPt)

/-- Every prescribed algebraic flag point on every in-range row lifts to the genuine kit
pad with the identical complete valued field and a pairing-preserving linear equivalence
of integral degeneration lattices. -/
theorem saturated {D : D7} {Q : Par D} {pin : Q.PinHost} {F : SrcFam (ambOf Q pin)}
    (t : ParTie Q pin F) {st : StFams D} (K : LocalKits.FamilyData st F)
    (G : In66 Q) (hTw : G.PinTower) :
    Provenance.Saturated G (Provenance.family (shimOf (cutSt _) (resSt _) K.k) F.κg)
      (Provenance.rowIndex F.κg) := by
  intro j h1 hm la z hz
  let p := WeightAlgebra.resCh la
  have hp : p.Prime := resCh_prime la
  let : Fact p.Prime := ⟨hp⟩
  apply match_of_w_eq (fun w => (shimOf (cutSt _) (resSt _) K.k w).pad.loc p)
    (Provenance.rowIndex_val F.κg h1 hm)
  let w := datW D F.κg j
  obtain ⟨x, P, cts, hjC, hA, hk⟩ := K.mem w.N w.j w.two_le w.j_le F.κg
  have hloc : (shimOf (cutSt _) (resSt _) K.k w).pad.loc p =
      Loc.pi (fun v => ((st _ _ _ (F.sigW j) F.κg).st (cts p v)).fix.loc) := by
    change (K.k w.N w.j w.two_le w.j_le F.κg).pad.loc p = _
    rw [hk.pad]
    exact locStOf_loc _ cts p
  exact match_of_loc_eq hloc
    (saturated_on_pi t G hTw h1 hm la z hz K.jC (hjC p) (st _ _ _ (F.sigW j) F.κg) cts hk.ats)

/-- Substituting the genuine kit provenance preserves all original `LawsP` on the
exact unchanged arithmetic core. -/
theorem canonical_laws {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (K : LocalKits.FamilyData st F) :
    LawsP (Provenance.canonicalTop T (shimOf (cutSt _) (resSt _) K.k) F.κg) :=
  Provenance.canonicalLaws h (shimOf (cutSt _) (resSt _) K.k) F.κg
    (saturated t K T.G h.tower)

/-- The canonical provenance also discharges the original `LocTie` interface on the
unchanged arithmetic core. -/
theorem canonical_locTie {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (K : LocalKits.FamilyData st F) :
    LocTie (canonical_laws h t K) K.k :=
  Provenance.canonical_locTie h K.k (saturated t K T.G h.tower)

#print axioms saturated
#print axioms canonical_laws
#print axioms canonical_locTie

end LatticeSaturation
