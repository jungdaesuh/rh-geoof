import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ChartEmbeddingHolds
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.NatCastMemNonunitsOfInduces
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.CmHostRootComplexEqPmSqrt

noncomputable section

open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.ShFam.Pad

namespace ValuationLift

/-- The original finite-place construction, without its incidental `Coeff` packaging. -/
theorem exists_prime_eq {K : Type} [Field K] [NumberField K]
    (U : ValuationSubring K) (p : ℕ) (hp : p.Prime)
    (hU : (p : K) ∈ U.nonunits) :
    ∃ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal ∧
      v.valuationSubringAtPrime K = U := by
  have hm : ∀ x : 𝓞 K, (x : K) ∈ U := by
    intro x
    have hi : IsIntegral U (x : K) := (RingOfIntegers.isIntegral_coe x).tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hy]
    exact y.2
  let b : 𝓞 K →+* U := (algebraMap (𝓞 K) K).codRestrict U.toSubring hm
  have hb : ∀ x : 𝓞 K, ((b x : U) : K) = (x : K) := fun _ => rfl
  have hn : ¬ IsUnit (p : U) := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 : (p : K) * (v : K) = 1 := congrArg Subtype.val hv
    have hi : (p : K)⁻¹ ∈ U := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact v.2
    rcases ((ValuationSubring.mem_nonunits_iff_or U).1 hU) with h0 | h0
    · rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · exact h0 hi
  have hpm : (p : 𝓞 K) ∈ (IsLocalRing.maximalIdeal U).comap b := by
    rw [Ideal.mem_comap, map_natCast]
    exact hn
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨(IsLocalRing.maximalIdeal U).comap b, inferInstance, fun h => by
      rw [h, Ideal.mem_bot] at hpm
      exact hp.ne_zero (by exact_mod_cast hpm)⟩
  refine ⟨v, hpm, ?_⟩
  have : IsLocalization v.asIdeal.primeCompl (v.valuationSubringAtPrime K) :=
    Localization.subalgebra.isLocalization_ofField K v.asIdeal.primeCompl
      v.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (v.valuationSubringAtPrime K) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot _
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_
  · intro x hx
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj v.asIdeal.primeCompl
      (⟨x, hx⟩ : v.valuationSubringAtPrime K)
    have hs : IsUnit (b s) := by
      by_contra h'
      exact s.2 h'
    obtain ⟨u, hu⟩ := hs.exists_right_inv
    have h1 : x * ((s : 𝓞 K) : K) = (a : K) := congrArg Subtype.val h
    have h2 : ((s : 𝓞 K) : K) * (u : K) = 1 := by
      rw [← hb]
      exact congrArg Subtype.val hu
    have : x = ((b a * u : U) : K) := by
      push_cast
      rw [hb, ← h1, mul_assoc, h2, mul_one]
    rw [this]
    exact (b a * u).2
  · intro h
    apply hn
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    refine IsUnit.of_mul_eq_one ⟨(p : K)⁻¹, h ▸ ValuationSubring.mem_top _⟩
      (Subtype.ext ?_)
    simp [hp0]

theorem extend_embedding {K L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ L]
    {C : Type} [Field C] [IsAlgClosed C]
    (hle : K ≤ L) (f₁ : K →+* C) :
    ∃ f₂ : L →+* C, ∀ x : K,
      f₂ (IntermediateField.inclusion hle x) = f₁ x := by
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : Algebra K C := f₁.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let f₂ : L →ₐ[K] C := IsAlgClosed.lift
  exact ⟨f₂.toRingHom, fun x => f₂.commutes x⟩

/-- Extend the prescribed coefficient embedding first, then choose the corresponding
finite place of the original arithmetic field. -/
theorem exists_extension {D : D7} {A : Amb D} (κ : Lv A)
    {p : ℕ} [hp : Fact p.Prime] (C : SCF p)
    {K : IntermediateField ℚ ℂ} (hle : K ≤ κ.c.F) (f₁ : K →+* ↥C.S)
    (jC : PlL D p → (DV.KW p →+* ℂ))
    (hjC : ∀ v, JcPin D p v (jC v)) :
    ∃ (v : PlL D p) (f₂ : κ.c.F →+* ↥C.S),
      (∀ x : K, f₂ (IntermediateField.inclusion hle x) = f₁ x) ∧
      ∀ x ∈ κ.c.V (placeW D p v (jC v)), ‖f₂ x‖ ≤ 1 := by
  have := κ.c.fin
  obtain ⟨f₂, hf₂⟩ := extend_embedding hle f₁
  let f : D.what₂.LL →+* ↥C.S := f₂.comp κ.e.toRingHom
  let U := GlobalTheory.LocM.Cht.EmbExt.ballPre f
  have hpC : ‖(p : ↥C.S)‖ < 1 := by
    rw [C.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpU : (p : D.what₂.LL) ∈ U.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff,
      GlobalTheory.LocM.Cht.EmbExt.ballPre_lt_one]
    simpa using hpC
  obtain ⟨v, hv, heq⟩ := exists_prime_eq U p hp.out hpU
  let vv : PlL D p := ⟨v, hv⟩
  refine ⟨vv, f₂, hf₂, ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := κ.e.surjective x
  have ha : D.what₂.embLL a ∈ placeW D p vv (jC vv) := by
    rw [← κ.e_emb a]
    exact hx
  have hva : v.valuation D.what₂.LL a ≤ 1 :=
    ((placeW_spec D p vv (jC vv) (hjC vv)).1 a).1 ha
  have hau : a ∈ U := by
    rw [← heq, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact hva
  exact hau

#print axioms exists_prime_eq
#print axioms extend_embedding
#print axioms exists_extension

end ValuationLift
