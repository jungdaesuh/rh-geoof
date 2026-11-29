import Boundary
import BoundInputs
import GoodKey
import SelectedRegularity
import Character

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.AllWt GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace SelectedBoundary
section Transport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {m m' : MD H} (he : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
  {r : ℕ} (V : ∀ σ : c.F →+* ℂ, Unf m.2.2 c σ r)
  {O : Type} [CommRing O] {β : O →+* c'.F} {Z : Model m'.2.2 c' β}
  {K : Type} [Field K] {e : K ≃+* c'.F}

theorem transported (C : FlagCpt Z e) {key : KeySec m'.2.2 c'}
    (hkey : Boundary.Preserves (BoundInputs.transportUnf he hle V) key)
    {σ : c'.F →+* ℂ} (hσ : GoodEmb c' σ)
    (hu : IsUnf (BoundInputs.transportUnf he hle V σ))
    (hχ : ∀ a n, Dom a n → ∀ i, ∀ γ ∈ ((BoundInputs.transportUnf he hle V σ).X i).Γ,
      ((BoundInputs.transportUnf he hle V σ).X i).χ (laU (BoundInputs.transportUnf he hle V σ) a n i) γ = 1)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hn : Even n) {f : Rul m.2.2 c}
    (hf : f ∈ cusp m.2.2 c V a n) :
    C.val (trRul he hle f * key.ρ.val ^ (n / 2)) ∈ C.Y.H0 (C.LEx (exKey m'.2.1 a n)) ∧
    C.Y.vanishOn (C.LEx (exKey m'.2.1 a n)) (C.val (trRul he hle f * key.ρ.val ^ (n / 2))) C.Ybd := by
  cases he
  apply Boundary.normalized C key hle hσ hu hn _ hkey hf
  exact Character.shifted_chi _ hχ a hn
end Transport

variable {D : D7} {T : Top D} (h : LawsP T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}

/-- One key on the actual row works across every arithmetic form, weight, and component. -/
theorem exists_key {j : ℕ} (hj : InR D j) :
    ∃ key : KeySec (F.at (datW D F.κg j)).Xo F.κg.c,
      Boundary.Preserves (BoundInputs.arithmeticU h t hj) key := by
  obtain ⟨hu, hx, hgeo, hpos, hlev⟩ := BoundInputs.arithmetic_inputs h t hj
  exact GoodKey.exists_good_key _ _ _ _ _ _ _ _ (xiR D) hu hx hgeo hpos hlev

/-- On an actual kit with the chosen normalization, the original comparison extends
across the boundary of every flag component and vanishes there. -/
theorem cmpAt_boundary (k : Kits F L C jC ng) {j : ℕ} (hj : InR D j)
    (hkey : Boundary.Preserves (BoundInputs.arithmeticU h t hj) (k.at (datW D F.κg j)).key)
    (w : WeightFamilies.Wt D j) (i : (F.at (datW D F.κg j)).Comp)
    (f : (recB h.toLawsCore).Cusp j w) :
    cmpAt h t k hj w.n i f.1 ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w)) ∧
    ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w))
      (cmpAt h t k hj w.n i f.1) ((k.at (datW D F.κg j)).Φ.C i).Ybd := by
  rw [AsmCheck.Lw_wtOfN (F.at (datW D F.κg j)) L w (F.dat j hj).1 (F.dat j hj).2.1]
  let σ := F.κg.c.F.val.toRingHom
  have hσ : GoodEmb F.κg.c σ := rfl
  exact transported (t.same j hj) t.le (T.U j) ((k.at (datW D F.κg j)).Φ.C i) hkey hσ
    ((BoundInputs.arithmetic_inputs h t hj).1 σ hσ)
    (BoundInputs.arithmetic_chi h t hj σ hσ) w.n_even (cutR_le T.C j w f.2)

#print axioms transported
#print axioms exists_key
#print axioms cmpAt_boundary
end SelectedBoundary
