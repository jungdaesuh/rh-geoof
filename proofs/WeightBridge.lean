import Boundary
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.OrdConjDifferentEqZero

noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.ShFam
namespace WeightBridge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  (Dw : Datum H)

theorem key_exponent : exZ Dw (Boundary.keyWeight Dw) = keyEx Dw := by
  funext i
  rcases i with _ | ⟨τ,i⟩
  · rfl
  · exact GlobalTheory.KeyRootTw.wtOf_zero_fst E H Dw (-1) τ i i.2

theorem shifted_exponent (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    exZ Dw (wtZ a n + (n / 2) • Boundary.keyWeight Dw) = exKey Dw a n := by
  have hpow (b : ℕ) : exZ Dw (b • Boundary.keyWeight Dw) = b • keyEx Dw := by
    induction b with
    | zero => funext i; cases i <;> simp [exZ]
    | succ b ih =>
      rw [succ_nsmul, GlobalTheory.FlatTw.exZ_add_eq, ih, key_exponent, succ_nsmul]
  rw [GlobalTheory.FlatTw.exZ_add_eq, GlobalTheory.AllWt.exZ_wtZ, hpow]
  funext i
  simp [exKey, nsmul_eq_mul]

theorem inverse_input (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (hn : Even n) :
    exZ Dw (wtOf Dw (weightOf Dw (fun x => (a x : ℤ)) ((n / 2 : ℕ) : ℤ)) 0) =
      exZ Dw (wtZ a n + (n / 2) • Boundary.keyWeight Dw) := by
  rw [shifted_exponent]
  obtain ⟨m, hm⟩ := hn
  have hn' : n = 2 * m := by omega
  rw [hn', exKey_two_mul]
  congr 3
  omega

#print axioms key_exponent
#print axioms shifted_exponent
#print axioms inverse_input
end WeightBridge
