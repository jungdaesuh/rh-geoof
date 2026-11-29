import SelectedBoundary
import CoreInputs
import LocalKits

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.AllWt GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.TrueGeo
open GlobalTheory.LocM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace CoreBoundary

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

theorem exists_key {j : ℕ} (hj : InR D j) :
    ∃ key : KeySec (F.at (datW D F.κg j)).Xo F.κg.c,
      Boundary.Preserves (CoreInputs.arithmeticU h t hj) key := by
  obtain ⟨hu, hx, hgeo, hpos, hlev⟩ := CoreInputs.arithmetic_inputs h t hj
  exact GoodKey.exists_good_key _ _ _ _ _ _ _ _ (xiR D) hu hx hgeo hpos hlev

/-- The release comparison restricted to the data already present on the arithmetic core. -/
def compare {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : cutR T.C j w) :
    ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
  ((k.at (datW D F.κg j)).Φ.C i).val
    ((show Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c from
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1) * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2))

theorem compare_eq_cmpAt {U : Top D} (hU : LawsP U)
    {B : SrcFam (ambOf U.Q hU.pins.1)} (q : ParTie U.Q hU.pins.1 B)
    {L' : CmList (ambOf U.Q hU.pins.1)} (k' : Kits B L' C jC ng)
    {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (B.at (datW D B.κg j)).Comp) (f : (recB hU.toLawsCore).Cusp j w) :
    compare hU.toLawsM q k' hj w i f = cmpAt hU q k' hj w.n i f.1 := rfl

/-- All natural row indices match the original raw comparison's convention. -/
def raw (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : cutR T.C j w) :
    ((k.at (datW D F.κg j)).Φ.C i).Y.Fn := by
  classical
  exact if hj : InR D j then compare h t k hj w i f else 0

theorem raw_eq_release {U : Top D} (hU : LawsP U)
    {B : SrcFam (ambOf U.Q hU.pins.1)} (q : ParTie U.Q hU.pins.1 B)
    {L' : CmList (ambOf U.Q hU.pins.1)} (k' : Kits B L' C jC ng)
    {j : ℕ} (w : WeightFamilies.Wt D j)
    (i : (B.at (datW D B.κg j)).Comp) (f : (recB hU.toLawsCore).Cusp j w) :
    raw hU.toLawsM q k' j w i f = FormsBridge.rawCmp hU q k' j w i f := rfl

def Sections : Prop :=
  ∀ (j : ℕ) (w : WeightFamilies.Wt D j) (i : (F.at (datW D F.κg j)).Comp)
    (f : cutR T.C j w),
    raw h t k j w i f ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w)) ∧
    ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w))
      (raw h t k j w i f) ((k.at (datW D F.κg j)).Φ.C i).Ybd

theorem sections_of_keys
    (hkeys : ∀ j (hj : InR D j), Boundary.Preserves (CoreInputs.arithmeticU h t hj)
      (k.at (datW D F.κg j)).key) : Sections h t k := by
  intro j w i f
  classical
  by_cases hj : InR D j
  · simp only [raw, dif_pos hj]
    rw [AsmCheck.Lw_wtOfN (F.at (datW D F.κg j)) L w (F.dat j hj).1 (F.dat j hj).2.1]
    let σ := F.κg.c.F.val.toRingHom
    have hσ : GoodEmb F.κg.c σ := rfl
    exact SelectedBoundary.transported (t.same j hj) t.le (T.U j) _ (hkeys j hj) hσ
      ((CoreInputs.arithmetic_inputs h t hj).1 σ hσ)
      (CoreInputs.arithmetic_chi h t hj σ hσ) w.n_even (cutR_le T.C j w f.2)
  · simp only [raw, dif_neg hj]
    exact ⟨Submodule.zero_mem _, fun x _ => GlobalTheory.Cartier.CartierDiv.vanishesAt_zero _ x⟩

#print axioms exists_key
#print axioms compare_eq_cmpAt
#print axioms raw_eq_release
#print axioms sections_of_keys
end CoreBoundary
