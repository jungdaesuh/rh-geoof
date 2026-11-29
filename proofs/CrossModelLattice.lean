import SingleEmbeddingVal
import Development.AbelianVarietyTheory.Proofs.UnitaryExistence.LatticePeriodFormIndependentOfModels
import Development.AbelianVarietyTheory.Proofs.UnitaryExistence.ExistsDegenerationDataAlgebraicPointModel

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons

namespace CrossModelLattice

/-- Compare degeneration lattices and bilinear pairings across two integral models of the same
PEL moduli space over an extension of coefficient fields `c₁.F ≤ c₂.F`, using one shared
complete valued field `C` and one finite CDVR extension `T₁` containing `c₂.F`. -/
theorem exists_equiv_across_coeff
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
    {c₁ c₂ : Coeff l} (hle : c₁.F ≤ c₂.F)
    {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂]
    {β₁ : O₁ →+* c₁.F} {β₂ : O₂ →+* c₂.F}
    (Y₁ : Model Xo c₁ β₁) (Y₂ : Model Xo c₂ β₂)
    {la₁ : HeightOneSpectrum (𝓞 c₁.F)} (hB₁ : PointsOfFlagModel.BaseAt la₁ β₁)
    {la₂ : HeightOneSpectrum (𝓞 c₂.F)} (hB₂ : PointsOfFlagModel.BaseAt la₂ β₂)
    (T₀ : CDVR) (hT₀ : T₀.FinRes) (io₁ : c₁.F →+* T₀.Fr) (e₁_ram : ℕ)
    (ho₁ : OverLa la₁ T₀.V io₁ e₁_ram)
    (x₀ : Sp T₀.Fr ⟶ Xo.X)
    (hxs₀ : x₀ ≫ Xo.s = spMap (io₁.comp (IntermediateField.inclusion c₁.le).toRingHom))
    (G₀ : SAB H (Sp T₀.V)) (t₀' : SAB H (Sp T₀.Fr))
    (m1₀ : SABMap t₀' Xo.univ.t x₀)
    (m2₀ : SABMap t₀' G₀ (spMap (algebraMap T₀.V T₀.Fr)))
    {p : ℕ} (hp : p.Prime) {C : SCF p}
    (P₁ : PointsOfFlagModel.PtC Y₁ C) (P₂ : PointsOfFlagModel.PtC Y₂ C)
    (eF : T₀.Fr →+* ↥C.S)
    (a1 : eF.comp io₁ = P₁.fK)
    (a2 : ∀ a : T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ ≤ 1)
    (a3 : ∀ a ∈ maximalIdeal T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ < 1)
    (a4 : P₁.y ≫ pullback.fst _ _ = spMap eF ≫ x₀)
    (hres : P₂.fK.comp (IntermediateField.inclusion hle).toRingHom = P₁.fK)
    (hsame : P₂.y ≫ pullback.fst _ _ = P₁.y ≫ pullback.fst _ _)
    (hcompat₂ : ∀ x : c₂.F, ‖P₂.fK x‖ ≤ 1 ↔ la₂.valuation c₂.F x ≤ 1)
    (A₁ : DatAt Y₁ P₁) (A₂ : DatAt Y₂ P₂) :
    ∃ e : A₂.Ylat ≃ₗ[𝓞 E] A₁.Ylat, ∀ a b, A₁.beta (e a) (e b) = A₂.beta a b := by
  have := c₂.fin
  obtain ⟨T₁, φ₁, e₁, io₂, hφ₁, hφ₁f, hT₁, he₁io₂, hagree⟩ :=
    GlobalTheory.DatAtPoint.exists_ext_containing T₀ hT₀ eF P₂.fK
  obtain ⟨hle₁, hlt₁⟩ :=
    SingleEmbeddingVal.norm_bounds_of_integral_ext T₀ T₁ φ₁ hφ₁ hφ₁f eF e₁ hagree a2 a3
  obtain ⟨i₁, ρ, -, hi₁, ho₁'⟩ :=
    SingleEmbeddingVal.overLa_cdvr_ext ho₁ T₁ φ₁ hφ₁ hφ₁f
  have he₁i₁ : e₁.comp i₁ = eF := by
    apply IsFractionRing.ringHom_ext (A := T₀.V)
    intro a
    change e₁ (i₁ (algebraMap T₀.V T₀.Fr a)) = eF (algebraMap T₀.V T₀.Fr a)
    rw [hi₁ a, hagree a]
  have he₁_P₁ : e₁.comp (i₁.comp io₁) = P₁.fK := by
    rw [← RingHom.comp_assoc, he₁i₁, a1]
  have hio₂_res : io₂.comp (IntermediateField.inclusion hle).toRingHom = i₁.comp io₁ := by
    ext x
    apply e₁.injective
    have h1 : e₁ (io₂ (IntermediateField.inclusion hle x)) = P₁.fK x := by
      have q1 := DFunLike.congr_fun he₁io₂ (IntermediateField.inclusion hle x)
      have q2 := DFunLike.congr_fun hres x
      exact q1.trans q2
    have h2 : e₁ ((i₁.comp io₁) x) = P₁.fK x := DFunLike.congr_fun he₁_P₁ x
    exact h1.trans h2.symm
  have hcompat₂' : ∀ x : c₂.F, ‖e₁ (io₂ x)‖ ≤ 1 ↔ la₂.valuation c₂.F x ≤ 1 := by
    intro x
    have hx : e₁ (io₂ x) = P₂.fK x := DFunLike.congr_fun he₁io₂ x
    rw [hx]
    exact hcompat₂ x
  obtain ⟨e₂, ho₂⟩ := SingleEmbeddingVal.overLa_of_norm_compat la₂ T₁ io₂ e₁ hle₁ hlt₁ hcompat₂'
  let x₁ : Sp T₁.Fr ⟶ Xo.X := spMap i₁ ≫ x₀
  have hxs₁ : x₁ ≫ Xo.s = spMap ((i₁.comp io₁).comp (IntermediateField.inclusion c₁.le).toRingHom) := by
    dsimp only [x₁]
    rw [Category.assoc, hxs₀, GlobalTheory.EtaVal.spMap_comp_spMap, RingHom.comp_assoc]
  have hxs₂ : x₁ ≫ Xo.s = spMap (io₂.comp (IntermediateField.inclusion c₂.le).toRingHom) := by
    rw [hxs₁]
    congr 1
    ext x
    have hinc : (IntermediateField.inclusion hle).toRingHom
        ((IntermediateField.inclusion c₁.le).toRingHom x) =
        (IntermediateField.inclusion c₂.le).toRingHom x := Subtype.ext rfl
    have hq := DFunLike.congr_fun hio₂_res ((IntermediateField.inclusion c₁.le).toRingHom x)
    exact hq.symm.trans (congrArg io₂ hinc)
  have h2₁ : P₁.y ≫ pullback.fst _ _ = spMap e₁ ≫ x₁ := by
    dsimp only [x₁]
    rw [a4, ← Category.assoc, GlobalTheory.EtaVal.spMap_comp_spMap, he₁i₁]
  have h2₂ : P₂.y ≫ pullback.fst _ _ = spMap e₁ ≫ x₁ := hsame.trans h2₁
  obtain ⟨G₁, ⟨mφ⟩⟩ : ∃ G₁ : SAB H (Sp T₁.V), Nonempty (SABMap G₁ G₀ (spMap φ₁)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap φ₁) G₀
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨t₁, ⟨m2₁⟩⟩ : ∃ t₁ : SAB H (Sp T₁.Fr),
      Nonempty (SABMap t₁ G₁ (spMap (algebraMap T₁.V T₁.Fr))) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap (algebraMap T₁.V T₁.Fr)) G₁
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨mcomp, -⟩ :=
    sabComp pullCubComp E H _ _ _ G₀ G₁ t₁ (spMap φ₁) (spMap (algebraMap T₁.V T₁.Fr)) mφ m2₁
  have hsq : spMap (algebraMap T₁.V T₁.Fr) ≫ spMap φ₁ =
      spMap i₁ ≫ spMap (algebraMap T₀.V T₀.Fr) := by
    rw [GlobalTheory.EtaVal.spMap_comp_spMap, GlobalTheory.EtaVal.spMap_comp_spMap]
    congr 1
    exact RingHom.ext fun a => (hi₁ a).symm
  obtain ⟨mt, -⟩ :=
    sabCancel pullCubCancel E H _ _ _ G₀ t₀' t₁ (spMap (algebraMap T₀.V T₀.Fr)) (spMap i₁) m2₀
      (PullbackSections.sabMapCast mcomp hsq)
  obtain ⟨m1₁, -⟩ := sabComp pullCubComp E H _ _ _ Xo.univ.t t₀' t₁ x₀ (spMap i₁) m1₀ mt
  obtain ⟨T', φ', G', mG, hφ', hφ'f, -, -, U, hU, hTo⟩ :=
    GlobalTheory.UnifAfterExt.exists_finite_ext_uniformised E H Dw l Xo T₁ G₁ t₁ m2₁ x₁ m1₁ hT₁
  obtain ⟨f₁, q₁, hq₁⟩ :=
    GlobalTheory.ModelIndep.exists_equiv_of_uniformisation Y₁ hB₁ T₁ hT₁ (i₁.comp io₁) (ρ * e₁_ram)
      ho₁' x₁ hxs₁ G₁ t₁ m1₁ m2₁ T' φ' hφ' hφ'f G' mG U hU hTo hp P₁ e₁ he₁_P₁ hle₁ hlt₁ h2₁ A₁
  obtain ⟨f₂, q₂, hq₂⟩ :=
    GlobalTheory.ModelIndep.exists_equiv_of_uniformisation Y₂ hB₂ T₁ hT₁ io₂ e₂
      ho₂ x₁ hxs₂ G₁ t₁ m1₁ m2₁ T' φ' hφ' hφ'f G' mG U hU hTo hp P₂ e₁ he₁io₂ hle₁ hlt₁ h2₂ A₂
  refine ⟨q₂.symm.trans q₁, fun a b => ?_⟩
  have h2 := hq₂ (q₂.symm a) (q₂.symm b)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
  exact (hq₁ (q₂.symm a) (q₂.symm b)).trans
    ((GlobalTheory.ModelIndep.betaAt_eq_of_dvr hp C C f₁ f₂ U.D.toPre _ _).trans h2.symm)

#print axioms exists_equiv_across_coeff

end CrossModelLattice
