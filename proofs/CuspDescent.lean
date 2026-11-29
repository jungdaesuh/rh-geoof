import CoreInputs
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.FlagNonempty
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.ExistsPnormEq
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.LeVolSlopeOfTendsto
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.LinearIndependentRulBC

set_option maxHeartbeats 200000
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.AllWt GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.CovHt.Link
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace CuspDescent

theorem uniformization_cuspW_eq {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
    {r r' : ℕ} (he : r = r') {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}
    {U' : ∀ σ : c.F →+* ℂ, Unf Xo c σ r'} {xr : ℝ}
    (hU : GlobalTheory.SlopeDesc.UnifOf U xr) (hU' : GlobalTheory.SlopeDesc.UnifOf U' xr)
    (hk : Nonempty (KeySec Xo c)) (hpq : 1 ≤ Dw.p + Dw.q) {G : WTZ E}
    (hG : GlobalTheory.SlopeDesc.Decr Dw G) : cuspW Xo c U G = cuspW Xo c U' G := by
  cases he
  exact le_antisymm (GlobalTheory.SlopeDesc.cuspW_le hU hU' hk hpq hG)
    (GlobalTheory.SlopeDesc.cuspW_le hU' hU hk hpq hG)

theorem source_unifOf {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
    (s : FinalTheorems S κ) : GlobalTheory.SlopeDesc.UnifOf (unf s) (xiR D) :=
  fun σ hσ => ⟨(GlobalTheory.ThetaDictCompare.isUnf_toU (s.U σ)).2 (s.unf σ hσ).1,
    s.xiAbs σ⟩

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)

set_option maxHeartbeats 600000 in
/-- Equality for every even decreasing integer weight on the exact matched row. -/
theorem cuspW_eq {j : ℕ} (hj : InR D j) {G : WTZ D.host.E}
    (hG : GlobalTheory.SlopeDesc.Decr (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw G) :
    cuspW (F.at (datW D F.κg j)).Xo F.κg.c (unf (F.at (datW D F.κg j))) G =
    cuspW (F.at (datW D F.κg j)).Xo F.κg.c (CoreInputs.arithmeticU h t hj) G := by
  have ha := CoreInputs.arithmetic_inputs h t hj
  have ht : GlobalTheory.SlopeDesc.UnifOf (CoreInputs.arithmeticU h t hj) (xiR D) :=
    fun σ hσ => ⟨ha.1 σ hσ, ha.2.1 σ hσ⟩
  exact uniformization_cuspW_eq
    (Xo := (F.at (datW D F.κg j)).Xo) (c := F.κg.c) (r := (datW D F.κg j).N) (r' := D.R.r)
    (datW_N D F.κg j)
    (U := unf (F.at (datW D F.κg j))) (U' := CoreInputs.arithmeticU h t hj)
    (source_unifOf (F.at (datW D F.κg j))) ht
    (KitEx.key_nonempty (F.at (datW D F.κg j))) ha.2.2.2.1 hG

/-- Equality transport commutes with the original cusp coefficient-span theorem. -/
theorem transported_cusp_eq_span {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {m m' : MD H} (he : m = m') {c : Coeff m.1} {c' : Coeff m'.1}
    (hle : c.F ≤ c'.F) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf m.2.2 c σ r)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    cusp m'.2.2 c' (BoundInputs.transportUnf he hle U) a n =
      Submodule.span c'.F (trRul he hle '' (cusp m.2.2 c U a n : Set (Rul m.2.2 c))) := by
  cases he
  exact GlobalTheory.CuspFieldChange.cusp_unfBC_eq_span hle U a n

/-- Source natural-weight cusps equal the span of base-changed arithmetic cusps. -/
theorem source_cusp_eq_span {j : ℕ} (hj : InR D j)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ha : Dom a n) :
    cusp (F.at (datW D F.κg j)).Xo F.κg.c (unf (F.at (datW D F.κg j))) a n =
      Submodule.span F.κg.c.F (trRul (t.same j hj) t.le ''
        (cusp (T.Q.Xo j) T.Q.c (T.U j) a n : Set (T.R j))) := by
  have hG : GlobalTheory.SlopeDesc.Decr (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtZ a n) := by
    refine ⟨?_, ?_⟩
    · change Even (n : ℤ)
      exact_mod_cast ha.2
    · intro τ i i' hii' _
      change (a (τ, i') : ℤ) ≤ (a (τ, i) : ℤ)
      exact_mod_cast ha.1 τ hii'
  exact (cuspW_wtZ (U := unf (F.at (datW D F.κg j))) a n).symm.trans
    ((cuspW_eq h t hj hG).trans
      ((cuspW_wtZ (U := CoreInputs.arithmeticU h t hj) a n).trans
        (transported_cusp_eq_span (t.same j hj) t.le (T.U j) a n)))

/-- The exact valid-row cut used by the original reconstructed arithmetic package. -/
theorem source_row_eq_span {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    cusp (F.at (datW D F.κg j)).Xo F.κg.c (unf (F.at (datW D F.κg j))) (wtA w) w.n =
      Submodule.span F.κg.c.F (trRul (t.same j hj) t.le ''
        (cutR T.C j w : Set (T.R j))) := by
  rw [cutR_eq T.C hj w]
  exact source_cusp_eq_span h t hj (wtA w) w.n (dom_wtA w)

#print axioms cuspW_eq
#print axioms transported_cusp_eq_span
#print axioms source_cusp_eq_span
end CuspDescent

#print axioms CuspDescent.source_row_eq_span
