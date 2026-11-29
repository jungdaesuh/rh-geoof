import FirstRowTransfer
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.JEvExists

noncomputable section
namespace FirstRowGeometricSaturation

open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- A fixed-weight saturation comparison, before choosing a geometric forms package. -/
def SatAt {D : D7} (B : WeightFamilies.Prov D) (σ : B.KO →+* ℂ)
    (j : ℕ) (w : WeightFamilies.Wt D j) (vol : ℝ) : Prop :=
  ∃ (s : Submodule B.KO (B.Cusp j w)) (φ : s →ₛₗ[σ] D.what₂.Mj j),
    (∀ {n : ℕ} (v : Fin n → s), LinearIndependent B.KO v → LinearIndependent ℂ (φ ∘ v)) ∧
    Submodule.span ℂ (Set.range φ) = ⊤ ∧
    (D.what₂.MjLat j).carrier ⊆ Set.range φ ∧
    (∀ x : s, (x : B.Cusp j w) ∈ B.Mlat j w ↔ φ x ∈ (D.what₂.MjLat j).carrier) ∧
    ∀ x : s, ‖φ x‖ = Real.sqrt (vol * dimKap D j) * B.l2NormAlt j w σ x

/-- At a valid row, cutR retains the cusp space and latOf retains exactly the original valuations. -/
theorem recB_of_mjCusp {D : D7} {T : Core D} (h : LawsCore T) {j : ℕ} (hj : InR D j)
    {w : WeightFamilies.Wt D j} {vol : ℝ} (hm : MjCusp h j w vol) :
    SatAt (recB h) T.σ₀ j w vol := by
  have aux (C' : Submodule T.Q.c.F (T.R j)) (he : C' = T.C j w) :
      ∃ (s : Submodule T.Q.c.F C') (φ : s →ₛₗ[T.σ₀] D.what₂.Mj j),
        (∀ {n : ℕ} (v : Fin n → s), LinearIndependent T.Q.c.F v → LinearIndependent ℂ (φ ∘ v)) ∧
        Submodule.span ℂ (Set.range φ) = ⊤ ∧
        (D.what₂.MjLat j).carrier ⊆ Set.range φ ∧
        (∀ x : s, (∀ la, ∀ v ∈ T.Vs j la, 0 ≤ v ((x : C') : T.R j)) ↔
          φ x ∈ (D.what₂.MjLat j).carrier) ∧
        ∀ x : s, ‖φ x‖ = Real.sqrt (vol * dimKap D j) * h.Nl j w T.σ₀ ((x : C') : T.R j) := by
    subst C'
    obtain ⟨s, φ, hind, hspan, hlat, hint, hnorm⟩ := hm
    refine ⟨s, φ, hind, hspan, hlat, ?_, hnorm⟩
    intro x
    apply Iff.trans ?_ (hint x)
    constructor
    · intro hv la y
      exact hv la y.1 y.2
    · intro hv la v hmem
      exact hv la ⟨v, hmem⟩
  obtain ⟨s, φ, hind, hspan, hlat, hint, hnorm⟩ := aux (cutR T.C j w) (cutR_eq T.C hj w)
  refine ⟨s, φ, hind, hspan, hlat, hint, ?_⟩
  intro x
  change ‖φ x‖ = Real.sqrt (vol * dimKap D j) * cutN T.C h.Nl j w T.σ₀ x
  simpa only [cutN, if_pos hj] using hnorm x

private theorem transport {D : D7} {B B' : WeightFamilies.Prov D} (e : B = B')
    {σ : B.KO →+* ℂ} {σ' : B'.KO →+* ℂ} (he : HEq σ σ')
    {j : ℕ} {w : WeightFamilies.Wt D j} {vol : ℝ} :
    SatAt B σ j w vol → SatAt B' σ' j w vol := by
  cases e
  have hs : σ = σ' := eq_of_heq he
  subst σ'
  exact id

/-- Original arithmetic MjCusp and the recorded weight equalities imply geometric saturation
for any supplied genuine FamOver. Neither Reads nor geometric MjSat is assumed. -/
theorem candidate_mjSat {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Q T h c) {j : ℕ} (hj : InR D j) {w : WeightFamilies.Wt D j} {vol : ℝ}
    (hn : w.n = D.R.nV) (hw : wtOf w = DV.kapW D j)
    (hm : MjCusp h.toLawsCore j w vol) : Φ.P.MjSat j vol := by
  refine ⟨w, hn, hw, ?_⟩
  exact transport Φ.forms.base.symm (FirstRowTransfer.candidate_embedding Φ).symm
    (recB_of_mjCusp h.toLawsCore hj hm)

#print axioms recB_of_mjCusp
#print axioms candidate_mjSat
end FirstRowGeometricSaturation
