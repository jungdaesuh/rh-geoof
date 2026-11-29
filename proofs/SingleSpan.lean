import CoreBoundary
import SectionInverse
import WeightBridge
import EveryKey
import CuspDescent

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.AllWt GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.TrueGeo
open GlobalTheory.CovHt.Link GlobalTheory.LocM
attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace SingleSpan

theorem cancel_unit_power {R : Type*} [CommMonoid R] (x : R) (u : Rˣ) (m : ℕ) :
    (x * (u⁻¹).val ^ m) * u.val ^ m = x := by
  rw [mul_assoc, ← mul_pow]
  simp

section WeightTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}

/-- Equality of divisor exponents identifies cusp spaces on good uniformizations. -/
theorem cuspW_of_exponents (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ))
    {G G' : WTZ E} (hex : exZ Dw G = exZ Dw G') :
    cuspW Xo c U G = cuspW Xo c U G' := by
  ext f
  simp only [mem_cuspW]
  rw [hex]
  exact and_congr_right fun _ => forall₂_congr fun σ hσ => by
    rw [modelWt_congr (U σ) hσ (hU σ hσ) hex]
end WeightTransport

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

open Classical in
/-- Every boundary-vanishing section has a source-row-span preimage supported
on its selected flag component after the prescribed key normalization. -/
theorem exists_preimage {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (kidx : (F.at (datW D F.κg j)).Comp)
    (componentSection : ((k.at (datW D F.κg j)).Φ.C kidx).Y.Fn)
    (hs : componentSection ∈ ((k.at (datW D F.κg j)).Φ.C kidx).Y.H0
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ kidx
          (wtOfN (datW D F.κg j).N w)) ∧
      ((k.at (datW D F.κg j)).Φ.C kidx).Y.vanishOn
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ kidx
          (wtOfN (datW D F.κg j).N w)) componentSection
        ((k.at (datW D F.κg j)).Φ.C kidx).Ybd) :
    ∃ g, g ∈ Submodule.span F.κg.c.F
        (Set.range fun f : cutR T.C j w =>
          trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1) ∧
      ∀ i, ((k.at (datW D F.κg j)).Φ.C i).val
        ((show Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c from g) *
          (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)) =
        Pi.single (M := fun i => ((k.at (datW D F.κg j)).Φ.C i).Y.Fn)
          kidx componentSection i := by
  classical
  rw [AsmCheck.Lw_wtOfN (F.at (datW D F.κg j)) L w
    (F.dat j hj).1 (F.dat j hj).2.1] at hs
  obtain ⟨q, hq, hqval⟩ := SectionInverse.exists_rule_exKey D _ _ _ _ F.κg
    (F.at (datW D F.κg j)) (k.at (datW D F.κg j)).Φ kidx
    (wtA w) w.n w.n_even componentSection hs
  have hu : ∀ σ, GoodEmb F.κg.c σ →
      IsUnf (unf (F.at (datW D F.κg j)) σ) := by
    intro σ hσ
    exact (GlobalTheory.ThetaDictCompare.isUnf_toU _).2
      ((F.at (datW D F.κg j)).unf σ hσ).1
  have hex := WeightBridge.inverse_input
    (F.sig (datW D F.κg j).N (datW D F.κg j).j
      (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtA w) w.n_even
  have hshift : q ∈ cuspW (F.at (datW D F.κg j)).Xo F.κg.c
      (unf (F.at (datW D F.κg j)))
      (wtZ (wtA w) w.n + (w.n / 2) • Boundary.keyWeight
        (F.sig (datW D F.κg j).N (datW D F.κg j).j
          (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw) :=
    (le_of_eq (cuspW_of_exponents hu hex)) hq
  have hdim : 1 < Module.finrank ℚ D.host.E / 2 := by
    have := (GlobalTheory.ShFam.CmDim.cm_dim D (ambOf T.Q h.pins.1)).2.1
    omega
  have hg := EveryKey.inverse_normalized hdim hu
    (CoreInputs.arithmetic_inputs h t hj).2.2.2.1
    (k.at (datW D F.κg j)).key (wtA w) w.n_even hshift
  have hgnat := (le_of_eq (cuspW_wtZ
    (Xo := (F.at (datW D F.κg j)).Xo) (c := F.κg.c)
    (U := unf (F.at (datW D F.κg j))) (wtA w) w.n)) hg
  have hgspan := (le_of_eq (CuspDescent.source_row_eq_span h t hj w)) hgnat
  have hrange :
      Set.range (fun f : cutR T.C j w =>
        trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1) =
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le ''
        (cutR T.C j w : Set (T.R j)) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.1, f.2, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
  refine ⟨(show Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c from q) *
    ((k.at (datW D F.κg j)).key.ρ⁻¹).val ^ (w.n / 2), ?_, ?_⟩
  · exact (le_of_eq (congrArg (Submodule.span F.κg.c.F) hrange.symm)) hgspan
  · intro i
    have hcancel :
        ((show Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c from q) *
          ((k.at (datW D F.κg j)).key.ρ⁻¹).val ^ (w.n / 2)) *
          (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2) = q := by
      exact cancel_unit_power
        (show Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c from q)
        (k.at (datW D F.κg j)).key.ρ (w.n / 2)
    rw [hcancel]
    exact hqval i

#print axioms exists_preimage
#print axioms cuspW_of_exponents
end SingleSpan
