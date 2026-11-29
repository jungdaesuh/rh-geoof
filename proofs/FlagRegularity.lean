import Development.AbelianVarietyTheory.Proofs.DivisorProofs.CuspFormRankLeSections
import Development.AbelianVarietyTheory.Definitions.ThetaValues.IoOverLeftUnique
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NotRedDouble
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.ShFam
namespace FlagRegularity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c'.F} {Z : Model Xo c' β}
  {F : Type} [Field F] {e : F ≃+* c'.F}
-- Section membership and even weight imply genuine regularity off the boundary.
theorem twisted_regular_open (C : FlagCpt Z e) (κ : KeySec Xo c')
    (hle : c.F ≤ c'.F) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hn : Even n)
    {f : Rul Xo c} (hf : f ∈ sec Xo c a n) (y : C.Y.X)
    (hy : C.π y ∉ genBd Z) :
    (C.LEx (exKey Dw a n)).RegularAt y (C.cmp κ hle n f) := by
  apply GlobalTheory.ShFam.OpenReg.regularAt_open E H Dw l Xo c' O β Z F e C
    (exKey Dw a n) (GlobalTheory.ShFam.FlagCheck.exKey_none a hn)
    (GlobalTheory.FieldBC.rulBC hle f * (κ.ρ : Rul Xo c') ^ (n / 2))
    (κ.mul_pow_mem (GlobalTheory.FieldBCModel.rulBC_mem_sec hle hf)) y hy

-- The existing analytic cusp theorem gives BOTH global regularity and boundary vanishing.
variable {D : Formalism.BasicNotions.D7} {A : Amb D} {N j : ℕ}
  {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
theorem cusp_regular_and_boundary (Φ : s.Flag) (k : s.Comp)
    (la : GlobalTheory.AllWt.Weight S.Dw) {g : Rul s.Xo κ.c}
    (hg : g ∈ GlobalTheory.AllWt.cuspW s.Xo κ.c (GlobalTheory.CovHt.Link.unf s)
      (GlobalTheory.AllWt.wtOf S.Dw la 0)) :
    (Φ.C k).val g ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) ∧
    (Φ.C k).Y.vanishOn ((Φ.C k).Lw la) ((Φ.C k).val g) (Φ.C k).Ybd := by
  have hσ : Formalism.L2.PjFree.GoodEmb κ.c κ.σ₀ := rfl
  have hu := s.unf κ.σ₀ hσ
  obtain ⟨h1, h2⟩ := GlobalTheory.AllWt.mem_cuspW.1 hg
  exact GlobalTheory.CovHt.RankInj.val_mem_H0 (Φ.C k) hσ
    ((GlobalTheory.ThetaDictCompare.isUnf_toU _).2 hu.1)
    (GlobalTheory.AllWt.modelWt (GlobalTheory.CovHt.Link.unf s κ.σ₀)
      (GlobalTheory.AllWt.wtOf S.Dw la 0))
    (fun k γ _ => hu.2.2.1 k _ γ) (GlobalTheory.CovHt.RankInj.exOf_none la) h1
    (GlobalTheory.CuspSecFin.mem_SS_of_mem_holSub _ _ (h2 _ hσ))
#print axioms twisted_regular_open
#print axioms cusp_regular_and_boundary
end FlagRegularity
