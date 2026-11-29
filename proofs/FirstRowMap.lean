import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NonzeroPlacesOverPrimes
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.QuotMeasureEqSmul
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor

noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
  Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace OriginalFirstRowMap

variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type}
  {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {T : CoreJ D}
  [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {ph : Fin D.R.m → ℂ} {F : Face D A}

/-- The original complex embedding is injective because its squared norm is a positive scale. -/
theorem eW_injective (M : MjTie R F) (i : Fin D.R.m) : Function.Injective (M.eW i) := by
  intro x y hxy
  have he : M.eW i (x - y) = 0 := by simp [map_sub, hxy]
  have hn : RealDat.nP F false * ‖x - y‖ ^ 2 = 0 := by
    rw [← M.eW_norm i, he]; simp
  have hz : ‖x - y‖ ^ 2 = 0 := (mul_eq_zero.mp hn).resolve_left (RealDat.nP_pos false).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

/-- Arithmetic coordinates of actual cusp forms, linear over the original coefficient field. -/
def coords (B : GeoHalf T R ph) (i : Fin D.R.m) :
    Cu T B.κ i →ₗ[T.Q.c.F] (Fin (R.nW i) → D.what₂.LL) :=
  (R.FW i).WK.subtype.comp (B.fw.e i).toLinearMap

/-- Actual cusp forms whose automorphic images belong to the prescribed row,
and whose arithmetic coordinates meet its exact good-form conditions. -/
def rowSpace (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m) :
    Submodule T.Q.c.F (Cu T B.κ i) :=
  (LinearMap.range (M.eW i)).comap (B.fw.jK i (sg0 D A)) ⊓
    (((R.FW i).Wgood F.P0 F.ψ0⁻¹ (fun g => (idemOf A.X).coeff g)).restrictScalars T.Q.c.F).comap
      (coords B i)

/-- Invert the original injective complex embedding on the automorphic image of a cusp form. -/
def rowMap (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m) :
    rowSpace B M i →ₛₗ[res T (sg0 D A)] D.what₂.Mj ((i : ℕ) + 1) :=
  (LinearEquiv.ofInjective (M.eW i) (eW_injective M i)).symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range (M.eW i))
      ((B.fw.jK i (sg0 D A)).comp (rowSpace B M i).subtype) (fun f => f.property.1))

theorem eW_rowMap (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m)
    (f : rowSpace B M i) : M.eW i (rowMap B M i f) = B.fw.jK i (sg0 D A) f :=
  LinearEquiv.ofInjective_symm_apply (M.eW i) (h := eW_injective M i) _

theorem rowMap_norm_sq (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m)
    (f : rowSpace B M i) :
    ‖B.fw.jK i (sg0 D A) f‖ ^ 2 = RealDat.nP F false * ‖rowMap B M i f‖ ^ 2 := by
  rw [← eW_rowMap B M i f]
  exact M.eW_norm i _

/-- Every vector of the original lattice is the image of an integral actual cusp form. -/
theorem lattice_covered (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m)
    (x : D.what₂.Mj ((i : ℕ) + 1))
    (hx : x ∈ (D.what₂.MjLat ((i : ℕ) + 1)).carrier) :
    ∃ f : rowSpace B M i, IntAll T B.κ (f : Cu T B.κ i) ∧ rowMap B M i f = x := by
  obtain ⟨y, hy, hg, he⟩ := (M.eW_lat i x).1 hx
  let f : Cu T B.κ i := (B.fw.e i).symm ⟨y, (R.FW i).MK_le_WK hy⟩
  have hf : coords B i f = y :=
    congrArg Subtype.val ((B.fw.e i).apply_symm_apply ⟨y, (R.FW i).MK_le_WK hy⟩)
  have hj : M.eW i x = B.fw.jK i (sg0 D A) f := by
    change M.eW i x = (R.FW i).j (sg0 D A) (coords B i f)
    rw [hf]; exact he
  have hs : f ∈ rowSpace B M i := by
    refine ⟨⟨x, hj⟩, ?_⟩
    change coords B i f ∈ (R.FW i).Wgood F.P0 F.ψ0⁻¹ (fun g => (idemOf A.X).coeff g)
    rw [hf]; exact hg
  refine ⟨⟨f, hs⟩, (B.fw.mem_MK i f).1 ?_, eW_injective M i ?_⟩
  · change coords B i f ∈ _
    rw [hf]; exact hy
  · exact (eW_rowMap B M i ⟨f, hs⟩).trans hj.symm

theorem jK_eq_jTop (B : GeoHalf T R ph) (hB : InGeo B) (i : Fin D.R.m) :
    B.fw.jK i (sg0 D A) = jTop T R B.κ B.v₀ i (sg0 D A) := by
  have ht : TieIn T R B.κ B.v₀ :=
    ⟨B.fw.laws, B.fw.alg_eq, B.fw.kap, B.fw.hv₀, B.fw.chiR, B.fw.x0⟩
  have hg := base_embedding_good T R ht.alg ht.laws.pins.2.2.1
  have hV := ht.laws.spaceW _ (inR i) _ hg
  exact B.fw.jK_eq (B.fw.evaluates hB.jEvExists) hB.evInj hg hV

theorem jK_independent (B : GeoHalf T R ph) (hB : InGeo B) (i : Fin D.R.m)
    {n : ℕ} (v : Fin n → Cu T B.κ i) (hv : LinearIndependent T.Q.c.F v) :
    LinearIndependent ℂ (B.fw.jK i (sg0 D A) ∘ v) := by
  rw [jK_eq_jTop B hB i]
  exact (hB.jUnif i (sg0 D A)).1 n v hv

/-- Preserving independence for finite families already forces a semilinear map to be injective. -/
theorem injective_of_independent {K L U V : Type} [Field K] [Field L]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module L V]
    {σ : K →+* L} (f : U →ₛₗ[σ] V)
    (hf : ∀ {n : ℕ} (v : Fin n → U), LinearIndependent K v → LinearIndependent L (f ∘ v)) :
    Function.Injective f := by
  intro x y he
  by_contra hne
  have hi : LinearIndependent K (fun _ : Fin 1 => x - y) :=
    linearIndependent_unique_iff.mpr (sub_ne_zero.mpr hne)
  have hz := linearIndependent_unique_iff.mp (hf _ hi)
  exact hz (by simp only [Function.comp_apply, map_sub, he, sub_self])

theorem jK_injective (B : GeoHalf T R ph) (hB : InGeo B) (i : Fin D.R.m) :
    Function.Injective (B.fw.jK i (sg0 D A)) :=
  injective_of_independent _ (jK_independent B hB i)

/-- The inverse map preserves independence even after extending scalars to the complex numbers. -/
theorem rowMap_independent (B : GeoHalf T R ph) (hB : InGeo B) (M : MjTie R F)
    (i : Fin D.R.m) {n : ℕ} (v : Fin n → rowSpace B M i)
    (hv : LinearIndependent T.Q.c.F v) : LinearIndependent ℂ (rowMap B M i ∘ v) := by
  apply LinearIndependent.of_comp (M.eW i)
  have hi := hv.map' (rowSpace B M i).subtype
    (LinearMap.ker_eq_bot.mpr (rowSpace B M i).injective_subtype)
  have hj := jK_independent B hB i _ hi
  convert hj using 1
  exact funext (fun k => eW_rowMap B M i (v k))

theorem rowMap_injective (B : GeoHalf T R ph) (hB : InGeo B) (M : MjTie R F)
    (i : Fin D.R.m) : Function.Injective (rowMap B M i) := by
  intro x y hxy
  apply Subtype.ext
  apply jK_injective B hB i
  rw [← eW_rowMap B M i x, ← eW_rowMap B M i y, hxy]

/-- On the chosen actual cusp-form subspace, integrality is exactly membership in the original lattice. -/
theorem rowMap_integral_iff (B : GeoHalf T R ph) (hB : InGeo B) (M : MjTie R F)
    (i : Fin D.R.m) (f : rowSpace B M i) :
    IntAll T B.κ (f : Cu T B.κ i) ↔ rowMap B M i f ∈ (D.what₂.MjLat ((i : ℕ) + 1)).carrier := by
  constructor
  · intro hf
    apply (M.eW_lat i _).2
    exact ⟨coords B i f, (B.fw.mem_MK i f).2 hf, f.property.2, eW_rowMap B M i f⟩
  · intro hx
    obtain ⟨y, hy, _, he⟩ := (M.eW_lat i _).1 hx
    let g : Cu T B.κ i := (B.fw.e i).symm ⟨y, (R.FW i).MK_le_WK hy⟩
    have hg : coords B i g = y :=
      congrArg Subtype.val ((B.fw.e i).apply_symm_apply ⟨y, (R.FW i).MK_le_WK hy⟩)
    have hj : B.fw.jK i (sg0 D A) g = (R.FW i).j (sg0 D A) y := by
      change (R.FW i).j (sg0 D A) (coords B i g) = _
      rw [hg]
    have hfg : (f : Cu T B.κ i) = g := jK_injective B hB i
      ((eW_rowMap B M i f).symm.trans (he.trans hj.symm))
    rw [hfg]
    apply (B.fw.mem_MK i g).1
    change coords B i g ∈ (R.FW i).MK
    rw [hg]; exact hy

/-- The map has full complex span, because it contains the original lattice generators. -/
theorem rowMap_span (B : GeoHalf T R ph) (M : MjTie R F) (i : Fin D.R.m) :
    Submodule.span ℂ (Set.range (rowMap B M i)) = ⊤ := by
  classical
  apply top_unique
  rw [← (D.what₂.MjLat ((i : ℕ) + 1)).span_top]
  apply Submodule.span_le.mpr
  intro x hx
  have hlat : x ∈ (D.what₂.MjLat ((i : ℕ) + 1)).carrier := by
    refine ⟨fun v => if v = x then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single x]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd hx h
  obtain ⟨f, _, hf⟩ := lattice_covered B M i x hlat
  exact Submodule.subset_span ⟨f, hf⟩

/-- The map has exactly the original normalized analytic norm, under the original analytic laws. -/
theorem rowMap_norm (B : GeoHalf T R ph) (hB : InGeo B) (M : MjTie R F)
    (h : LawsCore T.toCore) (hK : DV.KapDef D) (hR : PreChar R) (i : Fin D.R.m)
    (f : rowSpace B M i) :
    ‖rowMap B M i f‖ = Real.sqrt (volRec R F i * Formalism.L2.Geo.dimKap D ((i : ℕ) + 1)) *
      h.Nl ((i : ℕ) + 1) (B.κ i) T.σ₀ ((f : Cu T B.κ i) : T.R ((i : ℕ) + 1)) := by
  have ht : TieIn T R B.κ B.v₀ :=
    ⟨B.fw.laws, B.fw.alg_eq, B.fw.kap, B.fw.hv₀, B.fw.chiR, B.fw.x0⟩
  have hj : ‖B.fw.jK i (sg0 D A) (f : Cu T B.κ i)‖ =
      Real.sqrt ((R.νW i (R.fdW i)).toReal * Formalism.L2.Geo.dimKap D ((i : ℕ) + 1)) *
      h.Nl ((i : ℕ) + 1) (B.κ i) T.σ₀ ((f : Cu T B.κ i) : T.R ((i : ℕ) + 1)) := by
    rw [jK_eq_jTop B hB i]
    exact GlobalTheory.ReadingNorm.norm_jTop D G Pl0 T0 A T R B.κ B.v₀ h hK hR ht hB.jEvExists i f
  have hn : Real.sqrt (RealDat.nP F false) * ‖rowMap B M i f‖ =
      ‖B.fw.jK i (sg0 D A) (f : Cu T B.κ i)‖ := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (RealDat.nP_pos false).le]
    exact (rowMap_norm_sq B M i f).symm
  have hs : Real.sqrt (RealDat.nP F false) *
      Real.sqrt (volRec R F i * Formalism.L2.Geo.dimKap D ((i : ℕ) + 1)) =
      Real.sqrt ((R.νW i (R.fdW i)).toReal * Formalism.L2.Geo.dimKap D ((i : ℕ) + 1)) := by
    rw [← Real.sqrt_mul (RealDat.nP_pos false).le]
    congr 1
    dsimp [volRec]
    field_simp [(RealDat.nP_pos (F := F) false).ne']
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (RealDat.nP_pos (F := F) false)).ne'
  rw [hn, ← mul_assoc, hs, hj]

#print axioms rowMap_norm

#print axioms jK_independent
#print axioms jK_injective
#print axioms rowMap_injective
#print axioms rowMap_independent
#print axioms rowMap_integral_iff
#print axioms rowMap_span

#print axioms eW_injective
#print axioms rowMap
#print axioms lattice_covered
end OriginalFirstRowMap
