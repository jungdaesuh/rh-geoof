import Development.AutomorphicSpectrum.Proofs.GlobalProofs.DiagonalMulMemCongruenceSubgroup
import Development.AbelianVarietyTheory.Proofs.HeightProofs.WeberValuesMemOfContainsRayField

noncomputable section

open NumberField Module IsDedekindDomain GlobalTheory.FieldSize GroundTheory.Global
open scoped IntermediateField

namespace RayCriterion

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [IsTotallyComplex K]

/-- The actual ray class field is contained in an extension exactly when its Weber generators are. -/
theorem ray_le_iff_weber (hK : finrank ℚ K = 2) (hd : discr K < -4)
    (L : PeriodPair) (hL : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, algebraMap K ℂ (a : K) = z)
    {n : ℕ} (hn : n ≠ 0) (C : IntermediateField K ℂ) :
    (Modulus.ofNat (K := K) n hn).rayClassField ℂ ≤ C ↔ weberSet L n ⊆ (C : Set ℂ) := by
  rw [← GlobalTheory.CompanionTheory.WeberRay.adjoin_weberSet_eq_rayClassField hK hd L hL hn]
  exact IntermediateField.adjoin_le_iff

/-- The same criterion inside a fixed rational coefficient field; the quadratic base is not enlarged. -/
theorem ray_restrict_le_iff_weber (hK : finrank ℚ K = 2) (hd : discr K < -4)
    (L : PeriodPair) (hL : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, algebraMap K ℂ (a : K) = z)
    {n : ℕ} (hn : n ≠ 0) (C : IntermediateField ℚ ℂ)
    (hKC : ∀ a : K, algebraMap K ℂ a ∈ C) :
    ((Modulus.ofNat (K := K) n hn).rayClassField ℂ).restrictScalars ℚ ≤ C ↔
      weberSet L n ⊆ (C : Set ℂ) := by
  rw [← GlobalTheory.CompanionTheory.WeberRay.adjoin_weberSet_eq_rayClassField hK hd L hL hn]
  constructor
  · intro h w hw
    exact h (IntermediateField.subset_adjoin K _ hw)
  · intro h
    exact IntermediateField.adjoin_le_subfield K (weberSet L n) (K := C.toSubfield)
      (by rintro _ ⟨a, rfl⟩; exact hKC a) h

open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The actual quadratic subfield selected by the host root in the fixed complex embedding. -/
abbrev hostQuadratic (H : Host E) : IntermediateField ℚ ℂ := ℚ⟮H.rt0⟯

theorem host_root_integral (H : Host E) : IsIntegral ℚ H.rt0 := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (H.d : ℚ), ?_, ?_⟩
  · monicity!
  · simp [H.sqrt_neg_disc_sq]

instance host_finite (H : Host E) : FiniteDimensional ℚ (hostQuadratic H) :=
  IntermediateField.adjoin.finiteDimensional (host_root_integral H)

instance host_numberField (H : Host E) : NumberField (hostQuadratic H) := NumberField.mk

/-- The embedded host field has degree exactly two, not merely at most two. -/
theorem host_degree (H : Host E) : finrank ℚ (hostQuadratic H) = 2 := by
  have hi := host_root_integral H
  have hm : (Polynomial.X ^ 2 + Polynomial.C (H.d : ℚ) : Polynomial ℚ).Monic := by monicity!
  have he : Polynomial.aeval H.rt0 (Polynomial.X ^ 2 + Polynomial.C (H.d : ℚ) : Polynomial ℚ) = 0 :=
    by simp [H.sqrt_neg_disc_sq]
  rw [IntermediateField.adjoin.finrank hi]
  refine le_antisymm ((Polynomial.natDegree_le_natDegree (minpoly.min ℚ H.rt0 hm he)).trans
    (by compute_degree)) ((minpoly.two_le_natDegree_iff hi).2 ?_)
  rintro ⟨q, hq⟩
  change (q : ℂ) = H.rt0 at hq
  have hz : (((q ^ 2 + (H.d : ℚ) : ℚ)) : ℂ) = 0 := by
    push_cast
    rw [hq, H.sqrt_neg_disc_sq]
    ring
  have hzero : q ^ 2 + (H.d : ℚ) = 0 := by exact_mod_cast hz
  have hpos : (0 : ℚ) < H.d := by exact_mod_cast H.d_prime.pos
  nlinarith [sq_nonneg q]

def host_root (H : Host E) : hostQuadratic H :=
  ⟨H.rt0, IntermediateField.mem_adjoin_simple_self ℚ H.rt0⟩

theorem host_root_sq (H : Host E) : (host_root H) ^ 2 = -(H.d : hostQuadratic H) :=
  Subtype.ext (by simpa [host_root] using H.sqrt_neg_disc_sq)

instance host_totallyComplex (H : Host E) : IsTotallyComplex (hostQuadratic H) := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have hs : InfinitePlace.embedding_of_isReal hv (host_root H) ^ 2 = -(H.d : ℝ) := by
    rw [← map_pow, host_root_sq H, map_neg, map_natCast]
  have hp : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hv (host_root H))]

theorem host_discriminant (H : Host E) : discr (hostQuadratic H) = -(H.d : ℤ) :=
  GlobalTheory.discr_eq_neg_of_sq_eq (host_degree H) H.d_prime.squarefree
    (by have := H.d_mod; omega) (host_root_sq H)

/-- The host lattice is exactly the full ring-of-integers lattice of its embedded quadratic field. -/
theorem host_integer_lattice (H : Host E) (L : PeriodPair)
    (hL : ∀ z, z ∈ L.lattice ↔ ∃ s : ℤ × ℤ, z = wC H s) :
    ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 (hostQuadratic H),
      algebraMap (hostQuadratic H) ℂ (a : hostQuadratic H) = z := by
  obtain ⟨w, hw, hgen⟩ := GlobalTheory.exists_integer_generator_of_sq_eq_neg (host_degree H)
    H.d_prime.squarefree (by have := H.d_mod; omega) (host_root_sq H)
  let j : hostQuadratic H →+* ℂ := algebraMap (hostQuadratic H) ℂ
  have hw' : j w = (1 + H.rt0) / 2 := by
    have hh := congrArg j hw
    rw [map_mul, map_add, map_one, map_ofNat] at hh
    change _ = 1 + H.rt0 at hh
    linear_combination hh / 2
  have hc : ∀ a b : ℤ, j ((a : 𝓞 (hostQuadratic H)) + b * w : 𝓞 (hostQuadratic H)) =
      wC H (a, b) := fun a b => by
    rw [wC, ← hw']
    simp
  intro z
  rw [hL]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, hc s.1 s.2⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨m, k, rfl⟩ := hgen a
    exact ⟨(m, k), hc m k⟩

/-- For the actual quadratic host and any exact host period lattice, the true ray inclusion is
precisely containment of the Weber values in the original rational coefficient field. -/
theorem host_ray_le_iff_weber (H : Host E) (L : PeriodPair)
    (hL : ∀ z, z ∈ L.lattice ↔ ∃ s : ℤ × ℤ, z = wC H s)
    {n : ℕ} (hn : n ≠ 0) (C : IntermediateField ℚ ℂ) (hr : H.rt0 ∈ C) :
    ((Modulus.ofNat (K := hostQuadratic H) n hn).rayClassField ℂ).restrictScalars ℚ ≤ C ↔
      weberSet L n ⊆ (C : Set ℂ) := by
  have hd : discr (hostQuadratic H) < -4 := by
    rw [host_discriminant H]
    have hm := H.d_mod
    omega
  have hKC : ∀ a : hostQuadratic H, algebraMap (hostQuadratic H) ℂ a ∈ C := by
    intro a
    exact (IntermediateField.adjoin_simple_le_iff.mpr hr) a.property
  exact ray_restrict_le_iff_weber (host_degree H) hd L (host_integer_lattice H L hL) hn C hKC

/-- Without assuming root containment in advance, true ray inclusion requires exactly
both the host quadratic root and the Weber generators, inside the same fixed field. -/
theorem host_ray_le_iff_root_and_weber (H : Host E) (L : PeriodPair)
    (hL : ∀ z, z ∈ L.lattice ↔ ∃ s : ℤ × ℤ, z = wC H s)
    {n : ℕ} (hn : n ≠ 0) (C : IntermediateField ℚ ℂ) :
    ((Modulus.ofNat (K := hostQuadratic H) n hn).rayClassField ℂ).restrictScalars ℚ ≤ C ↔
      H.rt0 ∈ C ∧ weberSet L n ⊆ (C : Set ℂ) := by
  constructor
  · intro h
    have hr : H.rt0 ∈ C := h
      (((Modulus.ofNat (K := hostQuadratic H) n hn).rayClassField ℂ).algebraMap_mem (host_root H))
    exact ⟨hr, (host_ray_le_iff_weber H L hL hn C hr).mp h⟩
  · rintro ⟨hr, hw⟩
    exact (host_ray_le_iff_weber H L hL hn C hr).mpr hw

#print axioms host_ray_le_iff_root_and_weber

#print axioms host_degree
#print axioms host_totallyComplex
#print axioms host_discriminant
#print axioms host_integer_lattice
#print axioms host_ray_le_iff_weber

#print axioms ray_le_iff_weber
#print axioms ray_restrict_le_iff_weber

end RayCriterion
