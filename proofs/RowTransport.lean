import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.MultiplicationLatticeSecond
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.FormsOver
import Development.AbelianVarietyTheory.Proofs.UnitaryExistence.ExistsFlagModelBaseChangeIntegralFramedPoint

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
open Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (SCF intO)

namespace RowTransport

/-- Over identified moduli problems, an extended coefficient embedding lifts the original
generic point on the very same field. Forgetting the coefficients recovers the original map. -/
theorem generic_point {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {m m' : MD H} (hm : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    {L : Type} [Field L] (f : c.F →+* L) (f' : c'.F →+* L)
    (he : f'.comp (IntermediateField.inclusion hle).toRingHom = f)
    (x : Sp L ⟶ m.2.2.XF c) (hx : x ≫ pullback.snd _ _ = spMap f) :
    ∃ q : Sp L ⟶ m'.2.2.XF c', q ≫ pullback.snd _ _ = spMap f' ∧
      HEq (q ≫ pullback.fst _ _) (x ≫ pullback.fst _ _) := by
  subst m'
  have hb : (x ≫ pullback.fst _ _) ≫ m.2.2.s =
      spMap f' ≫ spMap (IntermediateField.inclusion c'.le).toRingHom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx,
        GlobalTheory.EtaVal.spMap_comp_spMap, GlobalTheory.EtaVal.spMap_comp_spMap, ← he]
    rfl
  exact ⟨pullback.lift _ _ hb, pullback.lift_snd _ _ _, heq_of_eq (pullback.lift_fst _ _ _)⟩

theorem selected_index {D : D7} {A : Amb D} {N j p : ℕ} {κ : Lv A} {S : Sig A N j}
    (ct : At S κ p) : ct.YY.i = ⟨κ.l, κ.c, κ.good p ct.hp⟩ :=
  ct.isYY.1.trans (ct.B.lvl none)

/-- Build the inputs for the local chart from the row identification, a coefficient
extension and its bound at the selected place. The generic map is kept in the conclusion. -/
theorem generic_on_chart {D : D7} {A : Amb D} {N j p : ℕ} {κ : Lv A} {S : Sig A N j}
    (ct : At S κ p) {m : MD A.H} (hm : m = ⟨κ.l, S.Dw, S.Xo κ.l⟩)
    {c : Coeff m.1} (hle : c.F ≤ κ.c.F) {C : SCF p}
    (f : c.F →+* ↥C.S) (f' : κ.c.F →+* ↥C.S)
    (he : f'.comp (IntermediateField.inclusion hle).toRingHom = f)
    (hb : ∀ a : κ.c.V ct.W, ‖f' a.val‖ ≤ 1)
    (x : Sp ↥C.S ⟶ m.2.2.XF c) (hx : x ≫ pullback.snd _ _ = spMap f) :
    ∃ (g : ct.YY.i.c.F →+* ↥C.S) (q : Sp ↥C.S ⟶ (S.Xo ct.YY.i.l).XF ct.YY.i.c),
      (∃ h : c.F ≤ ct.YY.i.c.F, g.comp (IntermediateField.inclusion h).toRingHom = f) ∧
      (∀ a : ct.YY.i.c.V ct.W, ‖g a.val‖ ≤ 1) ∧ q ≫ pullback.snd _ _ = spMap g ∧
      HEq (q ≫ pullback.fst _ _) (x ≫ pullback.fst _ _) := by
  rw [selected_index ct]
  obtain ⟨q, hq, hxq⟩ := generic_point hm hle f f' he x hx
  exact ⟨f', q, ⟨hle, he⟩, hb, hq, hxq⟩

#print axioms generic_on_chart
#print axioms generic_point
#print axioms selected_index

end RowTransport
