import FlagRegularity
import FormsBridge

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace SelectedRegularity

section Transport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {m m' : MD H} (he : m = m') {c : Coeff m.1} {c' : Coeff m'.1}
  {O : Type} [CommRing O] {β : O →+* c'.F} {Z : Model m'.2.2 c' β}
  {K : Type} [Field K] {e : K ≃+* c'.F}

theorem twisted_regular_transport (C : FlagCpt Z e) (key : KeySec m'.2.2 c')
    (hle : c.F ≤ c'.F) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hn : Even n)
    {f : Rul m.2.2 c} (hf : f ∈ sec m.2.2 c a n) (y : C.Y.X)
    (hy : C.π y ∉ genBd Z) :
    (C.LEx (exKey m'.2.1 a n)).RegularAt y
      (C.val (trRul he hle f * key.ρ.val ^ (n / 2))) := by
  cases he
  exact FlagRegularity.twisted_regular_open C key hle hn hf y hy
end Transport

variable {D : D7} {T : Top D} (h : LawsP T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- The original arithmetic cusp predicate itself supplies the required section membership. -/
theorem arithmetic_mem_sec {j : ℕ} (w : WeightFamilies.Wt D j)
    (f : (recB h.toLawsCore).Cusp j w) :
    f.1 ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n :=
  cusp_le_sec _ _ _ _ _ (cutR_le T.C j w f.2)

/-- Exact original comparison, regular for its exKey line bundle on the open locus. -/
theorem cmpAt_regular_exKey {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w)
    (y : ((k.at (datW D F.κg j)).Φ.C i).Y.X)
    (hy : ((k.at (datW D F.κg j)).Φ.C i).π y ∉ genBd (F.at (datW D F.κg j)).T.Z) :
    (((k.at (datW D F.κg j)).Φ.C i).LEx
      (exKey (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtA w) w.n)).RegularAt y
      (cmpAt h t k hj w.n i f.1) := by
  exact twisted_regular_transport (t.same j hj) ((k.at (datW D F.κg j)).Φ.C i)
    (k.at (datW D F.κg j)).key t.le w.n_even (arithmetic_mem_sec h w f) y hy

/-- The same result for the zero-extended raw arithmetic comparison, on valid rows. -/
theorem rawCmp_regular_exKey {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w)
    (y : ((k.at (datW D F.κg j)).Φ.C i).Y.X)
    (hy : ((k.at (datW D F.κg j)).Φ.C i).π y ∉ genBd (F.at (datW D F.κg j)).T.Z) :
    (((k.at (datW D F.κg j)).Φ.C i).LEx
      (exKey (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtA w) w.n)).RegularAt y
      (FormsBridge.rawCmp h t k j w i f) := by
  rw [FormsBridge.rawCmp_in h t k hj]
  exact cmpAt_regular_exKey h t k hj w i f y hy

/-- The exKey divisor is exactly the original row-weight line bundle. -/
theorem cmpAt_regular_row {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w)
    (y : ((k.at (datW D F.κg j)).Φ.C i).Y.X)
    (hy : ((k.at (datW D F.κg j)).Φ.C i).π y ∉ genBd (F.at (datW D F.κg j)).T.Z) :
    ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
      (wtOfN (datW D F.κg j).N w)).RegularAt y (cmpAt h t k hj w.n i f.1) := by
  rw [AsmCheck.Lw_wtOfN (F.at (datW D F.κg j)) L w (F.dat j hj).1 (F.dat j hj).2.1]
  exact cmpAt_regular_exKey h t k hj w i f y hy

theorem rawCmp_regular_row {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w)
    (y : ((k.at (datW D F.κg j)).Φ.C i).Y.X)
    (hy : ((k.at (datW D F.κg j)).Φ.C i).π y ∉ genBd (F.at (datW D F.κg j)).T.Z) :
    ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
      (wtOfN (datW D F.κg j).N w)).RegularAt y (FormsBridge.rawCmp h t k j w i f) := by
  rw [FormsBridge.rawCmp_in h t k hj]
  exact cmpAt_regular_row h t k hj w i f y hy

#print axioms twisted_regular_transport
#print axioms arithmetic_mem_sec
#print axioms cmpAt_regular_exKey
#print axioms rawCmp_regular_exKey
#print axioms cmpAt_regular_row
#print axioms rawCmp_regular_row
end SelectedRegularity
