import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ClassNumberDvdHstar
import Development.AbelianVarietyTheory.Proofs.UnitaryExistence.ExistsCoeffCurveOver

noncomputable section

open NumberField
open GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.NT

namespace SelectedFields

theorem exists_base_fieldsOK_curve
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (n : ℕ) (hn : 0 < n) (hR : RayField)
    (P : Pre) (D : FieldDat P) (C : Chars P) (c M : ℕ)
    (S₁ S₂ : Finset ℂ)
    (h₁ : ∀ z ∈ S₁, IsAlgebraic ℚ z)
    (h₂ : ∀ z ∈ S₂, IsAlgebraic ℚ z) :
    ∃ (B : Base) (h : B.toPre = P),
      B.FieldsOK (h ▸ D) (h ▸ C) c M ∧ B.KsC = D.Om ∧
      (∀ z ∈ S₁, z ∈ B.fixedCoefficientFieldInComplex) ∧
      (∀ z ∈ S₂, z ∈ B.LLC) ∧
      GlobalTheory.CompRat.CurveOver H B.fixedCoefficientFieldInComplex n ∧
      GlobalTheory.CompRat.CurveOver H B.LLC n := by
  classical
  obtain ⟨F, hFfin, hF⟩ := GlobalTheory.CurveField.exists_curveOver H hn
  have : FiniteDimensional ℚ F := hFfin
  obtain ⟨S, hS, hle⟩ := GlobalTheory.Mem.FieldsEx.exists_gens_le F
  obtain ⟨B, h, hOK, hKs, hIn, hOut⟩ :=
    GlobalTheory.Mem.FieldsEx.exists_base_fieldsOK hR P D C c M (S₁ ∪ S) S₂
      (fun z hz => (Finset.mem_union.mp hz).elim (h₁ z) (hS z)) h₂
  have hfield : F ≤ B.fixedCoefficientFieldInComplex :=
    hle _ (fun z hz => hIn z (Finset.mem_union_right S₁ hz))
  have hcurve : GlobalTheory.CompRat.CurveOver H B.fixedCoefficientFieldInComplex n :=
    fun τ hτ => hF τ (fun z hz => hτ z (hfield hz))
  exact ⟨B, h, hOK, hKs,
    fun z hz => hIn z (Finset.mem_union_left S hz), hOut, hcurve,
    fun τ hτ => hcurve τ (fun z hz => hτ z (B.fixedField_le_coefficientField hz))⟩

#print axioms exists_base_fieldsOK_curve

theorem exists_base_fieldsOK_curve_lcm
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (hR : RayField) (P : Pre) (D : FieldDat P) (C : Chars P) (c M : ℕ)
    (S₁ S₂ : Finset ℂ)
    (h₁ : ∀ z ∈ S₁, IsAlgebraic ℚ z)
    (h₂ : ∀ z ∈ S₂, IsAlgebraic ℚ z) :
    ∃ (B : Base) (h : B.toPre = P),
      B.FieldsOK (h ▸ D) (h ▸ C) c M ∧ B.KsC = D.Om ∧
      (∀ z ∈ S₁, z ∈ B.fixedCoefficientFieldInComplex) ∧
      (∀ z ∈ S₂, z ∈ B.LLC) ∧
      GlobalTheory.CompRat.CurveOver H B.fixedCoefficientFieldInComplex
        (Nat.lcm (P.host.g 0 * P.host.g 1) 15) ∧
      GlobalTheory.CompRat.CurveOver H B.LLC
        (Nat.lcm (P.host.g 0 * P.host.g 1) 15) := by
  exact exists_base_fieldsOK_curve H _
    (Nat.lcm_pos (Nat.mul_pos (P.host.g_prime 0).pos (P.host.g_prime 1).pos) (by norm_num))
    hR P D C c M S₁ S₂ h₁ h₂

#print axioms exists_base_fieldsOK_curve_lcm

end SelectedFields
