import FlagRegularity
import Development.AbelianVarietyTheory.Proofs.CuspFormEvaluations.ExistsEmbExt

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.Toroidal GlobalTheory.ShFam
namespace Boundary
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l}
  {r : ℕ} {U : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r}

def keyWeight (Dw : Datum H) := wtOf Dw 0 (-1)

def Preserves (U : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r) (k : KeySec Xo c') : Prop :=
  ∀ (G : WTZ E), Even G.2 → ∀ f ∈ cuspW Xo c' U G,
    f * k.ρ.val ∈ cuspW Xo c' U (G + keyWeight Dw)

/-- A single compatible key handles all powers, with the prescribed signed weights. -/
theorem iterate {k : KeySec Xo c'} (hk : Preserves U k) {G : WTZ E}
    (he : Even G.2) {f : Rul Xo c'} (hf : f ∈ cuspW Xo c' U G) (m : ℕ) :
    f * k.ρ.val ^ m ∈ cuspW Xo c' U (G + m • keyWeight Dw) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    have hEven : Even (G + m • keyWeight Dw).2 := by
      change Even (G.2 + m • (wtOf Dw 0 (-1)).2)
      rw [nsmul_eq_mul]
      exact he.add ((even_wtOf (Dw := Dw) 0 (-1)).mul_left _)
    simpa only [pow_succ, ← mul_assoc, succ_nsmul, ← add_assoc] using
      hk (G + m • keyWeight Dw) hEven (f * k.ρ.val ^ m) ih

variable {O : Type} [CommRing O] {β : O →+* c'.F} {Z : Model Xo c' β}
  {K : Type} [Field K] {e : K ≃+* c'.F}

/-- A flag can be tested using an arithmetic uniformization of the same moduli space. -/
theorem normalized (C : FlagCpt Z e) (k : KeySec Xo c') (hle : c.F ≤ c'.F)
    {V : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}
    {σ : c'.F →+* ℂ} (hσ : GoodEmb c' σ) (hU : IsUnf (unfBC hle V σ))
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hn : Even n)
    (hχ : ∀ i, ∀ γ ∈ ((unfBC hle V σ).X i).Γ,
      ((unfBC hle V σ).X i).χ (modelWt (unfBC hle V σ)
        (wtZ a n + (n / 2) • keyWeight Dw) i) γ = 1)
    (hk : Preserves (unfBC hle V) k)
    {f : Rul Xo c} (hf : f ∈ cusp Xo c V a n) :
    C.cmp k hle n f ∈ C.Y.H0 (C.LEx (exKey Dw a n)) ∧
    C.Y.vanishOn (C.LEx (exKey Dw a n)) (C.cmp k hle n f) C.Ybd := by
  have hs := cusp_le_sec _ _ _ _ _ hf
  have hf' := (GlobalTheory.FieldBC.rulBC_cusp E H Dw l Xo c c' hle r V a n f hs).2.2 hf
  rw [← cuspW_wtZ] at hf'
  have hz : Even (wtZ a n).2 := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨(m : ℤ), by change (n : ℤ) = _; exact_mod_cast hm⟩
  have hg := iterate hk hz hf' (n / 2)
  exact GlobalTheory.CovHt.RankInj.val_mem_H0 C hσ hU _ hχ
    (GlobalTheory.ShFam.FlagCheck.exKey_none a hn)
    (k.mul_pow_mem (GlobalTheory.FieldBCModel.rulBC_mem_sec hle hs))
    (GlobalTheory.CuspSecFin.mem_SS_of_mem_holSub _ _ ((mem_cuspW.1 hg).2 σ hσ))

#print axioms iterate
#print axioms normalized
end Boundary
