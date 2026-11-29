import BoundInputs

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace CoreInputs

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)

/-- The exact arithmetic family on the source moduli and source coefficient field. -/
def arithmeticU {j : ℕ} (hj : InR D j) :
    ∀ σ : F.κg.c.F →+* ℂ, Unf (F.at (datW D F.κg j)).Xo F.κg.c σ D.R.r :=
  BoundInputs.transportUnf (t.same j hj) t.le (T.U j)

include h in
/-- All-prime goodness follows already from the two original pinned level primes. -/
theorem arithmetic_goodAt : ∀ p : ℕ, p.Prime → T.Q.l.GoodAt p :=
  goodAt_of_two_primes h.pins.2.1.1 (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne

/-- All five concrete hypotheses required by the key-section construction. -/
theorem arithmetic_inputs {j : ℕ} (hj : InR D j) :
    (∀ σ, GoodEmb F.κg.c σ → IsUnf (arithmeticU h t hj σ)) ∧
    (∀ σ, GoodEmb F.κg.c σ → ∀ k (τ : D.host.E →+* ℂ),
      ‖τ ((arithmeticU h t hj σ).X k).ξ0‖ = xiR D) ∧
    FnAlgClosed (F.at (datW D F.κg j)).Xo F.κg.c ∧
    1 ≤ (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw.p +
      (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw.q ∧
    (∀ p : ℕ, p.Prime → F.κg.l.GoodAt p) := by
  refine ⟨BoundInputs.transportUnf_good (t.same j hj) t.le (T.U j) (h.unf j hj),
    BoundInputs.transportUnf_xi (t.same j hj) t.le (T.U j) (h.xiAbs j hj),
    (F.at (datW D F.κg j)).geo, BoundInputs.source_rank _, ?_⟩
  exact F.κg.good

/-- The arithmetic comparison family also has the dominant-weight trivial character. -/
theorem arithmetic_chi {j : ℕ} (hj : InR D j) :
    ∀ σ, GoodEmb F.κg.c σ → ∀ a n, Dom a n → ∀ k,
      ∀ γ ∈ ((arithmeticU h t hj σ).X k).Γ,
        ((arithmeticU h t hj σ).X k).χ (laU (arithmeticU h t hj σ) a n k) γ = 1 :=
  BoundInputs.transportUnf_chi (t.same j hj) t.le (T.U j) (h.chiTriv j hj)

#print axioms arithmetic_inputs
#print axioms arithmetic_chi
#print axioms arithmetic_goodAt
end CoreInputs
