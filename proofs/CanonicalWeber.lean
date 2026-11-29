import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.ExistsCoeffFieldCurve
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.MemIntermediateFieldOfForallComplexAutFixed

noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompRat GlobalTheory.CompRat.Weber GlobalTheory.FieldSize
open GlobalTheory.MomOne.Basic

namespace CanonicalWeber

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem lattice (H : Host E) : ∀ x, x ∈ (okPair H.d H.d_prime.pos).lattice ↔ ∃ s, x = wC H s :=
  fun x => (isOK_okPair H.d H.d_prime.pos x).trans (exists_wC_iff H x).symm

/-- A test with one period lattice, determined solely by the discriminant. -/
theorem curve_iff (H : Host E) (F : IntermediateField ℚ ℂ) (n : ℕ) (hn : 0 < n)
    (hr : H.rt0 ∈ F) :
    CurveOver H F n ↔ weberSet (okPair H.d H.d_prime.pos) n ⊆ (F : Set ℂ) := by
  let L := okPair H.d H.d_prime.pos
  have hL := lattice H
  constructor
  · intro h x hx
    exact GlobalTheory.CMModel.mem_of_forall_ringEquiv_fixed F x (fun τ hτ =>
      GlobalTheory.WeberFixed.weber_fixed H L hL (h τ hτ) x hx)
  · intro h τ hτ
    exact fixesCurve_of_weber E H L n hn hL τ (hτ _ hr) (hτ _ (h (.inl rfl)))
      (fun s hs => hτ _ (h (.inr ⟨_, (hL _).2 ⟨s, rfl⟩, hs, rfl⟩)))

theorem algebraic_value (H : Host E) {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ weberSet (okPair H.d H.d_prime.pos) n, IsAlgebraic ℚ x := by
  let L := okPair H.d H.d_prime.pos
  have hL := lattice H
  exact (weberSet_finite_algebraic_permuted L n hn (g₂_ne_zero H L hL)
    (g₃_ne_zero H L hL)).2.1 (GlobalTheory.WeberField.invariant_isAlgebraic H L hL)

/-- The algebraic part is selectable even before any candidate row or its host exists.
    For each actual host, algebraic_value proves that this includes every Weber value. -/
def values (d n : ℕ) (hd : 0 < d) (hn : 0 < n) : Finset ℂ :=
  ((weberSet_finite (okPair d hd) hn).inter_of_left {x : ℂ | IsAlgebraic ℚ x}).toFinset

theorem mem_values {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (x : ℂ) :
    x ∈ values d n hd hn ↔ x ∈ weberSet (okPair d hd) n ∧ IsAlgebraic ℚ x := by
  exact Set.Finite.mem_toFinset _

theorem mem_all_values (H : Host E) {n : ℕ} (hn : 0 < n) (x : ℂ) :
    x ∈ values H.d n H.d_prime.pos hn ↔ x ∈ weberSet (okPair H.d H.d_prime.pos) n := by
  rw [mem_values]
  exact ⟨And.left, fun h => ⟨h, algebraic_value H hn x h⟩⟩

#print axioms curve_iff
#print axioms algebraic_value
#print axioms mem_all_values
end CanonicalWeber
