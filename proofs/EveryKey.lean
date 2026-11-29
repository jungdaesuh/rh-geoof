import Boundary
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.OrdConjDifferentEqZero
import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.MemCuspFormsAllEmbeddingsOfInclusionReading
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.IsSecReadingDecreasingIntegerExponents
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.ShFam
namespace EveryKey
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}

-- For CM degree greater than two, any decreasing-weight section multiplies cusp forms into cusp forms.
theorem mul_section (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (hk : Nonempty (KeySec Xo c)) {G₀ : WTZ E} (h₀ : Even G₀.2)
    (hmono : ∀ (τ : E →+* ℂ) (i j : ℕ), i ≤ j → j < Dw.mult τ →
      G₀.1 (τ, j) ≤ G₀.1 (τ, i))
    {s : Rul Xo c} (hs : s ∈ secZ Xo c (exZ Dw G₀))
    {G : WTZ E} (hG : Even G.2) {f : Rul Xo c} (hcf : f ∈ cuspW Xo c U G) :
    f * s ∈ cuspW Xo c U (G + G₀) := by
  refine mem_cuspW.2 ⟨?_, fun σ hσ => ?_⟩
  · rw [GlobalTheory.FlatTw.exZ_add_eq]
    exact mul_mem_secZ (cuspW_le_secZ G hcf) hs
  · rw [GlobalTheory.AllWt.rdU_mul, GlobalTheory.CuspAllEmb.mem_holSub]
    intro k
    rw [modelWt_add (U σ) hG h₀ k]
    exact GlobalTheory.CuspAllEmb.ss_mul ((U σ).X k) hf
      ((GlobalTheory.CuspAllEmb.mem_holSub _ _ _).1 ((mem_cuspW.1 hcf).2 σ hσ) k)
      (GlobalTheory.FlatTw.Hol.isSec_modelWt_rdU E H Dw l Xo c σ r (U σ)
        hk hσ (hU σ hσ) hpq G₀ h₀ hmono s hs k)

theorem key_exponent (m : ℤ) : exZ Dw (wtOf Dw 0 m) = m • (-keyEx Dw) := by
  funext i
  rcases i with _ | ⟨τ, i⟩
  · simp [exZ, keyEx, wtOf_snd]
    ring
  · simp only [exZ, keyEx, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    rw [GlobalTheory.KeyRootTw.wtOf_zero_fst E H Dw m τ i i.2]
    ring

theorem key_monotone (m : ℤ) : ∀ (τ : E →+* ℂ) (i j : ℕ), i ≤ j →
    j < Dw.mult τ → (wtOf Dw 0 m).1 (τ, j) ≤ (wtOf Dw 0 m).1 (τ, i) := by
  intro τ i j hij hj
  rw [GlobalTheory.KeyRootTw.wtOf_zero_fst E H Dw m τ j hj, GlobalTheory.KeyRootTw.wtOf_zero_fst E H Dw m τ i (lt_of_le_of_lt hij hj)]

theorem preserves (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (key : KeySec Xo c) : Boundary.Preserves U key := by
  intro G hG f hcf
  apply mul_section hf hU hpq ⟨key⟩ (even_wtOf _ _) (key_monotone (-1)) _ hG hcf
  simpa only [key_exponent, neg_one_zsmul, neg_neg] using key.mem

theorem inverse (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (key : KeySec Xo c) {G : WTZ E} (hG : Even G.2) {f : Rul Xo c}
    (hcf : f ∈ cuspW Xo c U G) :
    f * (key.ρ⁻¹ : (Rul Xo c)ˣ).val ∈ cuspW Xo c U (G + wtOf Dw 0 1) := by
  apply mul_section hf hU hpq ⟨key⟩ (even_wtOf _ _) (key_monotone 1) _ hG hcf
  simpa only [key_exponent, one_zsmul] using inv_mem_secZ key.mem

theorem inverse_iterate (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (key : KeySec Xo c) {G : WTZ E} (hG : Even G.2) {f : Rul Xo c}
    (hcf : f ∈ cuspW Xo c U G) (m : ℕ) :
    f * (key.ρ⁻¹ : (Rul Xo c)ˣ).val ^ m ∈ cuspW Xo c U (G + m • wtOf Dw 0 1) := by
  induction m with
  | zero => simpa using hcf
  | succ m ih =>
    have hEven : Even (G + m • wtOf Dw 0 1).2 := by
      change Even (G.2 + m • (wtOf Dw 0 1).2)
      rw [nsmul_eq_mul]
      exact hG.add ((even_wtOf (Dw := Dw) 0 1).mul_left _)
    simpa only [pow_succ, ← mul_assoc, succ_nsmul, ← add_assoc] using
      inverse hf hU hpq key hEven ih

-- Undo exactly the weight shift used by Boundary.iterate, for every natural power.
theorem inverse_power (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (key : KeySec Xo c) {G : WTZ E} (hG : Even G.2) (m : ℕ) {f : Rul Xo c}
    (hcf : f ∈ cuspW Xo c U (G + m • Boundary.keyWeight Dw)) :
    f * (key.ρ⁻¹ : (Rul Xo c)ˣ).val ^ m ∈ cuspW Xo c U G := by
  have hEven : Even (G + m • Boundary.keyWeight Dw).2 := by
    change Even (G.2 + m • (wtOf Dw 0 (-1)).2)
    rw [nsmul_eq_mul]
    exact hG.add ((even_wtOf (Dw := Dw) 0 (-1)).mul_left _)
  have hc : Boundary.keyWeight Dw + wtOf Dw 0 1 = 0 := by
    unfold Boundary.keyWeight
    rw [← wtOf_add, add_zero, neg_add_cancel, wtOf_zero]
  have hw : (G + m • Boundary.keyWeight Dw) + m • wtOf Dw 0 1 = G := by
    rw [add_assoc, ← nsmul_add, hc, nsmul_zero, add_zero]
  simpa only [hw] using inverse_iterate hf hU hpq key hEven hcf m

-- Requested arithmetic-weight specialization, with no extra geometric premise.
theorem inverse_normalized (hf : 1 < Module.finrank ℚ E / 2)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hpq : 1 ≤ Dw.p + Dw.q)
    (key : KeySec Xo c) (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hn : Even n)
    {f : Rul Xo c}
    (hcf : f ∈ cuspW Xo c U (wtZ a n + (n / 2) • Boundary.keyWeight Dw)) :
    f * (key.ρ⁻¹ : (Rul Xo c)ˣ).val ^ (n / 2) ∈ cuspW Xo c U (wtZ a n) := by
  have he : Even (wtZ a n : WTZ E).2 := by
    obtain ⟨t, rfl⟩ := hn
    exact ⟨(t : ℤ), by simp [wtZ]⟩
  exact inverse_power hf hU hpq key he (n / 2) hcf

#print axioms mul_section
#print axioms preserves
#print axioms inverse
#print axioms inverse_iterate
#print axioms inverse_power
#print axioms inverse_normalized
end EveryKey
