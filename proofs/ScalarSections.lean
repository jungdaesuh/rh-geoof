import Mathlib

noncomputable section
namespace ScalarSections

variable {K L C S V W M : Type*}
variable [Field K] [Field L] [Field C]
variable [AddCommGroup S] [Module K S]
variable [AddCommGroup V] [Module L V]
variable [AddCommGroup W] [Module L W]
variable [AddCommGroup M] [Module C M]

/-- A finite linear combination with coefficients transported along a field embedding. -/
def combination {ι : Type*} [Fintype ι] (σ : L →+* C) (v : ι → M) :
    (ι → L) →ₛₗ[σ] M where
  toFun c := ∑ i, σ (c i) • v i
  map_add' c d := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [map_mul, mul_smul, Finset.smul_sum]

@[simp] theorem combination_apply {ι : Type*} [Fintype ι]
    (σ : L →+* C) (v : ι → M) (c : ι → L) :
    combination σ v c = ∑ i, σ (c i) • v i := rfl

/-- Independence after scalar extension makes transported combinations unique. -/
theorem combination_injective {ι : Type*} [Fintype ι]
    (σ : L →+* C) (v : ι → M) (hv : LinearIndependent C v) :
    Function.Injective (combination σ v) := by
  classical
  intro c d h
  have hz : ∑ i, (σ (c i) - σ (d i)) • v i = 0 := by
    simpa only [sub_smul, Finset.sum_sub_distrib, combination_apply] using sub_eq_zero.mpr h
  have hc := (linearIndependent_iff'.mp hv) Finset.univ
    (fun i => σ (c i) - σ (d i)) (by simpa using hz)
  funext i
  exact σ.injective (sub_eq_zero.mp (hc i (Finset.mem_univ i)))

/-- A section space with independent images over both extension fields has an
injective linear realization on any row spanned by its section preimages. -/
theorem exists_injective_lift [FiniteDimensional K S]
    (e : K →+* L) (σ : L →+* C)
    (φ : S →ₛₗ[σ.comp e] M) (γ : S →ₛₗ[e] W) (j : V →ₛₗ[σ] M)
    (hφ : ∀ (n : ℕ) (v : Fin n → S), LinearIndependent K v →
      LinearIndependent C (fun i => φ (v i)))
    (hγ : ∀ (n : ℕ) (v : Fin n → S), LinearIndependent K v →
      LinearIndependent L (fun i => γ (v i)))
    (hj : Function.Injective j)
    (hspan : Submodule.span L {x : V | ∃ f : S, j x = φ f} = ⊤) :
    ∃ i : V →ₗ[L] W, Function.Injective i ∧
      ∀ (f : S) (x : V), j x = φ f → i x = γ f := by
  classical
  let b := Module.finBasis K S
  let A := combination σ (fun k => φ (b k))
  let B := Fintype.linearCombination L (fun k => γ (b k))
  have hA : Function.Injective A := combination_injective σ _ (hφ _ b b.linearIndependent)
  have hB : Function.Injective B := by
    intro c d h
    apply combination_injective (RingHom.id L) (fun k => γ (b k))
      (hγ _ b b.linearIndependent)
    simpa [combination, B, Fintype.linearCombination_apply] using h
  let c₀ (f : S) : Fin (Module.finrank K S) → L := fun k => e (b.repr f k)
  have hreprA (f : S) : A (c₀ f) = φ f := by
    change (∑ k, σ (e (b.repr f k)) • φ (b k)) = φ f
    calc
      _ = φ (∑ k, b.repr f k • b k) := by
        simp only [map_sum, map_smulₛₗ, RingHom.comp_apply]
      _ = φ f := congrArg φ (b.sum_repr f)
  have hreprB (f : S) : B (c₀ f) = γ f := by
    change (∑ k, e (b.repr f k) • γ (b k)) = γ f
    calc
      _ = γ (∑ k, b.repr f k • b k) := by simp only [map_sum, map_smulₛₗ]
      _ = γ f := congrArg γ (b.sum_repr f)
  let D : Submodule L V :=
    { carrier := {x | ∃ c, A c = j x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by simp only [map_add, hc, hd]⟩
      smul_mem' := by
        rintro a x ⟨c, hc⟩
        exact ⟨a • c, by simp only [map_smulₛₗ, hc]⟩ }
  have hD : D = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨f, hf⟩
    exact ⟨c₀ f, (hreprA f).trans hf.symm⟩
  have hex (x : V) : ∃ c, A c = j x := by
    change x ∈ D
    rw [hD]
    trivial
  let coord : V →ₗ[L] (Fin (Module.finrank K S) → L) :=
    { toFun := fun x => Classical.choose (hex x)
      map_add' := by
        intro x y
        apply hA
        calc
          _ = j (x + y) := Classical.choose_spec (hex (x + y))
          _ = j x + j y := map_add j x y
          _ = _ := by
            rw [map_add, Classical.choose_spec (hex x), Classical.choose_spec (hex y)]
      map_smul' := by
        intro a x
        apply hA
        calc
          _ = j (a • x) := Classical.choose_spec (hex (a • x))
          _ = σ a • j x := map_smulₛₗ j a x
          _ = _ := by rw [map_smulₛₗ, Classical.choose_spec (hex x), RingHom.id_apply] }
  have hcoord (x : V) : A (coord x) = j x := Classical.choose_spec (hex x)
  have hcoord_inj : Function.Injective coord := by
    intro x y h
    apply hj
    rw [← hcoord x, ← hcoord y, h]
  refine ⟨B.comp coord, hB.comp hcoord_inj, ?_⟩
  intro f x hx
  have hc : coord x = c₀ f := by
    apply hA
    rw [hcoord, hreprA, hx]
  change B (coord x) = γ f
  rw [hc, hreprB]

#print axioms exists_injective_lift
end ScalarSections
