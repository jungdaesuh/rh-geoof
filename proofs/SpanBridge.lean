import CoreBoundary
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.LinearIndependentRulBC

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.Toroidal

attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace SpanBridge

section ParameterTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {m m' : MD H} (he : m = m') {c : Coeff m.1} {c' : Coeff m'.1}
  (hle : c.F ≤ c'.F) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf m.2.2 c σ r)

/-- Original coefficient descent, transported to the exact matched moduli. -/
theorem transported_cusp_eq_span (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    cusp m'.2.2 c' (BoundInputs.transportUnf he hle U) a n =
      Submodule.span c'.F (trRul he hle '' (cusp m.2.2 c U a n : Set (Rul m.2.2 c))) := by
  cases he
  exact GlobalTheory.CuspFieldChange.cusp_unfBC_eq_span hle U a n
end ParameterTransport

section Tuples
variable {D : D7} {A : Amb D} {F : SrcFam A}
  {L : CmList A} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- Simultaneous evaluations on all components after the fixed key normalization. -/
def normalizedTuple (j n : ℕ) (g : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c) :
    ∀ i : (F.at (datW D F.κg j)).Comp, ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
  fun i => ((k.at (datW D F.κg j)).Φ.C i).val
    (g * (k.at (datW D F.κg j)).key.ρ.val ^ (n / 2))

theorem normalizedTuple_zero (j n : ℕ) : normalizedTuple k j n 0 = 0 := by
  funext i
  change ((k.at (datW D F.κg j)).Φ.C i).val (0 * _) = 0
  rw [zero_mul]
  let : Algebra (datW D F.κg j).κ.c.F ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
    (constF (datW D F.κg j).κ.e ((k.at (datW D F.κg j)).Φ.C i).Y).toAlgebra
  exact evalAt_zero _ _ _

theorem normalizedTuple_add (j n : ℕ)
    (g g' : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c) :
    normalizedTuple k j n (g + g') = normalizedTuple k j n g + normalizedTuple k j n g' := by
  funext i
  change ((k.at (datW D F.κg j)).Φ.C i).val ((g + g') * _) = _
  rw [add_mul]
  let : Algebra (datW D F.κg j).κ.c.F ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
    (constF (datW D F.κg j).κ.e ((k.at (datW D F.κg j)).Φ.C i).Y).toAlgebra
  exact evalAt_add _ _ _ _ _

/-- Extended coefficients act through the inverse of the actual level-field isomorphism. -/
theorem normalizedTuple_smul (j n : ℕ) (a : (datW D F.κg j).κ.c.F)
    (g : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c) :
    normalizedTuple k j n (a • g) = (datW D F.κg j).κ.e.symm a • normalizedTuple k j n g := by
  funext i
  change ((k.at (datW D F.κg j)).Φ.C i).val ((a • g) * _) =
    (datW D F.κg j).κ.e.symm a • ((k.at (datW D F.κg j)).Φ.C i).val _
  rw [smul_mul_assoc]
  let : Algebra (datW D F.κg j).κ.c.F ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
    (constF (datW D F.κg j).κ.e ((k.at (datW D F.κg j)).Φ.C i).Y).toAlgebra
  conv_rhs => rw [Algebra.smul_def]
  exact evalAt_smul _ _ a
    (g * (k.at (datW D F.κg j)).key.ρ.val ^ (n / 2)) ((k.at (datW D F.κg j)).Φ.C i).y0

end Tuples

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- Core arithmetic cusp forms generate precisely the transported extended cusp. -/
theorem arithmetic_cusp_eq_span {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    cusp (F.at (datW D F.κg j)).Xo F.κg.c (CoreInputs.arithmeticU h t hj) (wtA w) w.n =
      Submodule.span F.κg.c.F (Set.range fun f : cutR T.C j w =>
        trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1) := by
  refine (transported_cusp_eq_span (t.same j hj) t.le (T.U j) (wtA w) w.n).trans ?_
  apply congrArg (Submodule.span F.κg.c.F)
  apply Set.ext
  intro g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, (cutR_eq T.C hj w).symm ▸ hf⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.1, cutR_le T.C j w f.2, rfl⟩

/-- Linear-algebra bridge: coefficient extension followed by key normalization
lands in the LL-span of the actual original comparison tuples. -/
theorem normalized_mem_span {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    {g : Rul (F.at (datW D F.κg j)).Xo F.κg.c}
    (hg : g ∈ Submodule.span F.κg.c.F (Set.range fun f : cutR T.C j w =>
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1)) :
    normalizedTuple k j w.n g ∈ Submodule.span D.what₂.LL
      (Set.range fun (f : cutR T.C j w) (i : (F.at (datW D F.κg j)).Comp) =>
        CoreBoundary.compare h t k hj w i f) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact Submodule.subset_span ⟨f, rfl⟩
  | zero =>
    exact (normalizedTuple_zero k j w.n).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    exact (normalizedTuple_add k j w.n x y).symm ▸ Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    exact (normalizedTuple_smul k j w.n a x).symm ▸
      Submodule.smul_mem _ (F.κg.e.symm a) hx

/-- Applicable cusp version, with coefficient descent discharged by the original theorem. -/
theorem normalized_cusp_mem_span {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    {g : Rul (F.at (datW D F.κg j)).Xo F.κg.c}
    (hg : g ∈ cusp (F.at (datW D F.κg j)).Xo F.κg.c
      (CoreInputs.arithmeticU h t hj) (wtA w) w.n) :
    normalizedTuple k j w.n g ∈ Submodule.span D.what₂.LL
      (Set.range fun (f : cutR T.C j w) (i : (F.at (datW D F.κg j)).Comp) =>
        CoreBoundary.compare h t k hj w i f) := by
  exact normalized_mem_span h t k hj w ((arithmetic_cusp_eq_span h t hj w) ▸ hg)

#print axioms transported_cusp_eq_span
#print axioms normalizedTuple_smul
#print axioms arithmetic_cusp_eq_span
#print axioms normalized_mem_span
#print axioms normalized_cusp_mem_span

end SpanBridge
