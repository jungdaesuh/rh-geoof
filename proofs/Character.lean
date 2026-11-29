import Development.AbelianVarietyTheory.Definitions.Foundations.CanonicalExponents
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.ModuliLawsCoefficientFieldChange

noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
namespace Character

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c c' : Coeff l} {r : ℕ}

/-- Dominant-weight triviality implies triviality for every even central exponent. -/
theorem modelWt_chi {σ : c.F →+* ℂ} (U : Unf Xo c σ r)
    (hχ : ∀ a n, Dom a n → ∀ k, ∀ γ ∈ (U.X k).Γ,
      (U.X k).χ (laU U a n k) γ = 1)
    (G : WTZ E) (he : Even G.2) :
    ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (modelWt U G k) γ = 1 :=
  GlobalTheory.AllWt.Model.chi_modelWt U hχ G he

/-- The key-section shift preserves the parity needed by `modelWt_chi`. -/
theorem shifted_even (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hn : Even n) (m : ℕ) :
    Even (wtZ a n + m • wtOf Dw 0 (-1)).2 := by
  have hz : Even (wtZ a n).2 := by
    obtain ⟨q, hq⟩ := hn
    exact ⟨(q : ℤ), by change (n : ℤ) = _; exact_mod_cast hq⟩
  change Even ((wtZ a n).2 + m • (wtOf Dw 0 (-1)).2)
  rw [nsmul_eq_mul]
  exact hz.add ((even_wtOf (Dw := Dw) 0 (-1)).mul_left _)

/-- The exact normalized weight used by the boundary argument has trivial character. -/
theorem shifted_chi {σ : c.F →+* ℂ} (U : Unf Xo c σ r)
    (hχ : ∀ a n, Dom a n → ∀ k, ∀ γ ∈ (U.X k).Γ,
      (U.X k).χ (laU U a n k) γ = 1)
    (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hn : Even n) :
    ∀ k, ∀ γ ∈ (U.X k).Γ,
      (U.X k).χ (modelWt U (wtZ a n + (n / 2) • wtOf Dw 0 (-1)) k) γ = 1 :=
  modelWt_chi U hχ _ (shifted_even a hn (n / 2))

/-- Dominant-weight characters retain triviality after coefficient-field extension. -/
theorem baseChange_modelWt_chi (hle : c.F ≤ c'.F)
    (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
    (hχ : ∀ σ, GoodEmb c σ → ∀ a n, Dom a n → ∀ k,
      ∀ γ ∈ ((U σ).X k).Γ, ((U σ).X k).χ (laU (U σ) a n k) γ = 1)
    (σ' : c'.F →+* ℂ) (hσ' : GoodEmb c' σ') (G : WTZ E) (he : Even G.2) :
    ∀ k, ∀ γ ∈ ((unfBC hle U σ').X k).Γ,
      ((unfBC hle U σ').X k).χ (modelWt (unfBC hle U σ') G k) γ = 1 := by
  apply modelWt_chi _ _ G he
  intro a n hd k γ hγ
  rw [laU_unfBC]
  exact hχ (σ'.comp (incF c c' hle)) hσ' a n hd k γ hγ

/-- Base change also retains triviality at the exact normalized shifted weight. -/
theorem baseChange_shifted_chi (hle : c.F ≤ c'.F)
    (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
    (hχ : ∀ σ, GoodEmb c σ → ∀ a n, Dom a n → ∀ k,
      ∀ γ ∈ ((U σ).X k).Γ, ((U σ).X k).χ (laU (U σ) a n k) γ = 1)
    (σ' : c'.F →+* ℂ) (hσ' : GoodEmb c' σ')
    (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hn : Even n) :
    ∀ k, ∀ γ ∈ ((unfBC hle U σ').X k).Γ,
      ((unfBC hle U σ').X k).χ
        (modelWt (unfBC hle U σ') (wtZ a n + (n / 2) • wtOf Dw 0 (-1)) k) γ = 1 :=
  baseChange_modelWt_chi hle U hχ σ' hσ' _ (shifted_even a hn (n / 2))

#print axioms modelWt_chi
#print axioms shifted_even
#print axioms shifted_chi
#print axioms baseChange_modelWt_chi
#print axioms baseChange_shifted_chi
end Character
