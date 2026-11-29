import SelectedRegularity
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.ModuliLawsCoefficientFieldChange
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.NonemptyTwistedSectionComponent

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace BoundInputs

section Transport
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {H : Host E} {m m' : MD H} (he : m = m')
  {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F) {r : ℕ}
  (U : ∀ σ : c.F →+* ℂ, Unf m.2.2 c σ r)

/-- Base change to a source coefficient field after identifying the moduli datum. -/
def transportUnf : ∀ σ' : c'.F →+* ℂ, Unf m'.2.2 c' σ' r := by
  cases he
  exact unfBC hle U

/-- Good arithmetic uniformizations remain good on the identified source model. -/
theorem transportUnf_good
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) :
    ∀ σ', GoodEmb c' σ' → IsUnf (transportUnf he hle U σ') := by
  cases he
  intro σ' hσ'
  exact GlobalTheory.OneMapAll.isUnf_unfExt hle σ' (fun _ => rfl)
    (hU (σ'.comp (incF c c' hle)) hσ')

/-- The base-changed arithmetic family retains its original norm constant. -/
theorem transportUnf_xi {x : ℝ}
    (hx : ∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x) :
    ∀ σ', GoodEmb c' σ' → ∀ k (τ : E →+* ℂ),
      ‖τ ((transportUnf he hle U σ').X k).ξ0‖ = x := by
  cases he
  intro σ' hσ' k τ
  exact hx (σ'.comp (incF c c' hle)) hσ' k τ

/-- Dominant-weight character triviality survives the same transport. -/
theorem transportUnf_chi
    (hχ : ∀ σ, GoodEmb c σ → ∀ a n, Dom a n → ∀ k, ∀ γ ∈ ((U σ).X k).Γ,
      ((U σ).X k).χ (laU (U σ) a n k) γ = 1) :
    ∀ σ', GoodEmb c' σ' → ∀ a n, Dom a n → ∀ k,
      ∀ γ ∈ ((transportUnf he hle U σ').X k).Γ,
        ((transportUnf he hle U σ').X k).χ
          (laU (transportUnf he hle U σ') a n k) γ = 1 := by
  cases he
  intro σ' hσ' a n hd k γ hγ
  change ((unfBC hle U σ').X k).χ (laU (unfBC hle U σ') a n k) γ = 1
  rw [laU_unfBC]
  exact hχ (σ'.comp (incF c c' hle)) hσ' a n hd k γ hγ
end Transport

variable {D : D7} {T : Top D} (h : LawsP T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)

/-- The exact arithmetic family on the source moduli and source coefficient field. -/
def arithmeticU {j : ℕ} (hj : InR D j) :
    ∀ σ : F.κg.c.F →+* ℂ, Unf (F.at (datW D F.κg j)).Xo F.κg.c σ D.R.r :=
  transportUnf (t.same j hj) t.le (T.U j)

include h in
/-- All-prime goodness follows already from the two original pinned level primes. -/
theorem arithmetic_goodAt : ∀ p : ℕ, p.Prime → T.Q.l.GoodAt p :=
  goodAt_of_two_primes h.pins.2.1.1 (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne

/-- The source datum has positive rank, with no additional row hypothesis. -/
theorem source_rank {A : Amb D} {N j : ℕ} (S : Sig A N j) :
    1 ≤ S.Dw.p + S.Dw.q := by
  rw [S.rank_eq]
  exact one_le_two.trans S.two_le

/-- All five concrete hypotheses required by the key-section construction. -/
theorem arithmetic_inputs {j : ℕ} (hj : InR D j) :
    (∀ σ, GoodEmb F.κg.c σ → IsUnf (arithmeticU h t hj σ)) ∧
    (∀ σ, GoodEmb F.κg.c σ → ∀ k (τ : D.host.E →+* ℂ),
      ‖τ ((arithmeticU h t hj σ).X k).ξ0‖ = xiR D) ∧
    FnAlgClosed (F.at (datW D F.κg j)).Xo F.κg.c ∧
    1 ≤ (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw.p +
      (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw.q ∧
    (∀ p : ℕ, p.Prime → F.κg.l.GoodAt p) := by
  refine ⟨transportUnf_good (t.same j hj) t.le (T.U j) (h.unf j hj),
    transportUnf_xi (t.same j hj) t.le (T.U j) (h.xiAbs j hj),
    (F.at (datW D F.κg j)).geo, source_rank _, ?_⟩
  exact F.κg.good

/-- The arithmetic comparison family also has the dominant-weight trivial character. -/
theorem arithmetic_chi {j : ℕ} (hj : InR D j) :
    ∀ σ, GoodEmb F.κg.c σ → ∀ a n, Dom a n → ∀ k,
      ∀ γ ∈ ((arithmeticU h t hj σ).X k).Γ,
        ((arithmeticU h t hj σ).X k).χ (laU (arithmeticU h t hj σ) a n k) γ = 1 :=
  transportUnf_chi (t.same j hj) t.le (T.U j) (h.chiTriv j hj)

/-- The original source also supplies geometric uniformizations with all-weight
character triviality; this does not identify them with the arithmetic family. -/
theorem source_geometric_inputs {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
    (s : FinalTheorems S κ) :
    (∀ σ, Formalism.L2.PjFree.GoodEmb κ.c σ →
      Formalism.L2.PjFree.IsUnf (s.U σ) ∧ Nonempty (s.U σ).Comp ∧
        ∀ k la γ, ((s.U σ).X k).χ la γ = 1) ∧
    (∀ σ k (τ : D.host.E →+* ℂ), ‖τ ((s.U σ).X k).ξ0‖ = xiR D) ∧
    FnAlgClosed s.Xo κ.c ∧ 1 ≤ S.Dw.p + S.Dw.q ∧
    (∀ p : ℕ, p.Prime → κ.l.GoodAt p) := by
  refine ⟨?_, s.xiAbs, s.geo, source_rank S, κ.good⟩
  intro σ hσ
  exact ⟨(s.unf σ hσ).1, (s.unf σ hσ).2.1, (s.unf σ hσ).2.2.1⟩

#print axioms source_geometric_inputs
#print axioms arithmetic_inputs
#print axioms arithmetic_chi
#print axioms arithmetic_goodAt
end BoundInputs
