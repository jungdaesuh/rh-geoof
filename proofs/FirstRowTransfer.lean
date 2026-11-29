import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor

noncomputable section
namespace FirstRowTransfer

open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar

private theorem embeddings_heq {D : D7} {B B' : WeightFamilies.Prov D} (e : B = B')
    (σ : B.KO →+* ℂ) (σ' : B'.KO →+* ℂ)
    (h : ∀ (x : B.KO) (x' : B'.KO), HEq x x' → σ x = σ' x') : HEq σ σ' := by
  cases e
  exact heq_of_eq (RingHom.ext fun x => h x x HEq.rfl)

/-- The candidate's complex scalar embedding agrees with the original arithmetic embedding. -/
theorem candidate_embedding {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Q T h c) : HEq Φ.P.sig0 T.σ₀ :=
  embeddings_heq Φ.forms.base Φ.P.sig0 T.σ₀ (fun x x' hx => Φ.forms.kL x x' hx)

/-- Transport a specified arithmetic comparison, rather than assuming geometric saturation.
It preserves its range, its integral iff, and its exact volume-scaled norm. -/
theorem transfer_integral_norm {D : D7} {B B' : WeightFamilies.Prov D} (e : B = B')
    {σ : B.KO →+* ℂ} {σ' : B'.KO →+* ℂ} (he : HEq σ σ')
    {j : ℕ} {w : WeightFamilies.Wt D j} {vol : ℝ}
    (s : Submodule B.KO (B.Cusp j w)) (φ : s →ₛₗ[σ] D.what₂.Mj j)
    (hi : ∀ x : s, (x : B.Cusp j w) ∈ B.Mlat j w ↔ φ x ∈ (D.what₂.MjLat j).carrier)
    (hn : ∀ x : s, ‖φ x‖ = Real.sqrt (vol * dimKap D j) * B.l2NormAlt j w σ x) :
    ∃ (s' : Submodule B'.KO (B'.Cusp j w)) (φ' : s' →ₛₗ[σ'] D.what₂.Mj j),
      HEq s' s ∧ HEq φ' φ ∧ Set.range φ' = Set.range φ ∧
      (∀ x : s', (x : B'.Cusp j w) ∈ B'.Mlat j w ↔ φ' x ∈ (D.what₂.MjLat j).carrier) ∧
      (∀ x : s', ‖φ' x‖ = Real.sqrt (vol * dimKap D j) * B'.l2NormAlt j w σ' x) := by
  cases e
  have hσ : σ = σ' := eq_of_heq he
  subst σ'
  exact ⟨s, φ, HEq.rfl, HEq.rfl, rfl, hi, hn⟩

/-- Given a genuine candidate and an explicit arithmetic map on recB, the integral and norm
clauses of geometric MjSat transfer without assuming MjSat or Reads. No map existence is asserted. -/
theorem candidate_integral_norm {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Q T h c) {j : ℕ} {w : WeightFamilies.Wt D j} {vol : ℝ}
    (s : Submodule T.Q.c.F ((recB h.toLawsCore).Cusp j w))
    (φ : s →ₛₗ[T.σ₀] D.what₂.Mj j)
    (hi : ∀ x : s, (x : (recB h.toLawsCore).Cusp j w) ∈ (recB h.toLawsCore).Mlat j w ↔
      φ x ∈ (D.what₂.MjLat j).carrier)
    (hn : ∀ x : s, ‖φ x‖ = Real.sqrt (vol * dimKap D j) *
      (recB h.toLawsCore).l2NormAlt j w T.σ₀ x) :
    ∃ (s' : Submodule Φ.P.KO (Φ.P.Cusp j w)) (φ' : s' →ₛₗ[Φ.P.sig0] D.what₂.Mj j),
      HEq s' s ∧ HEq φ' φ ∧ Set.range φ' = Set.range φ ∧
      (∀ x : s', (x : Φ.P.Cusp j w) ∈ Φ.P.Mlat j w ↔ φ' x ∈ (D.what₂.MjLat j).carrier) ∧
      (∀ x : s', ‖φ' x‖ = Real.sqrt (vol * dimKap D j) * Φ.P.l2NormAlt j w Φ.P.sig0 x) :=
  transfer_integral_norm Φ.forms.base.symm (candidate_embedding Φ).symm s φ hi hn

#print axioms candidate_embedding
#print axioms transfer_integral_norm
#print axioms candidate_integral_norm
end FirstRowTransfer
