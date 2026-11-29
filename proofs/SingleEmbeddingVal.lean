import ValuationLift
import Formalism.LocalToGlobal.ProjectiveLattices.TowerOfAt
import Formalism.LocalToGlobal.ProjectiveLattices.OneLtAbsNormReal
import Development.AbelianVarietyTheory.Proofs.TorusSplitting.FiniteExtensionRamificationEmbedding

noncomputable section

open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.LocM.Cht
open Formalism.MainNotions.DIV.Cons (SCF intO)

namespace SingleEmbeddingVal

/-- Any field embedding on a finite CDVR extension agreeing on the base DVR with a
bounded local embedding automatically inherits both integrality and maximal-ideal bounds
on that very same embedding. -/
theorem norm_bounds_of_integral_ext {p : ℕ} {C : SCF p}
    (T₀ T₁ : CDVR) (φ : T₀.V →+* T₁.V) (hφ : Function.Injective φ) (hfin : φ.Finite)
    (eF : T₀.Fr →+* ↥C.S) (e₁ : T₁.Fr →+* ↥C.S)
    (hagree : ∀ a : T₀.V, e₁ (algebraMap T₁.V T₁.Fr (φ a)) = eF (algebraMap T₀.V T₀.Fr a))
    (hle₀ : ∀ a : T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ ≤ 1)
    (hlt₀ : ∀ a ∈ maximalIdeal T₀.V, ‖eF (algebraMap T₀.V T₀.Fr a)‖ < 1) :
    (∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1) ∧
    (∀ b ∈ maximalIdeal T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ < 1) := by
  have hint : φ.IsIntegral := hfin.to_isIntegral
  let g : T₁.V →+* ↥C.S := e₁.comp (algebraMap T₁.V T₁.Fr)
  let e₀ : T₀.V →+* ↥C.S := eF.comp (algebraMap T₀.V T₀.Fr)
  have hle₁ : ∀ b : T₁.V, ‖g b‖ ≤ 1 := by
    intro b
    let : Algebra T₀.V T₁.V := φ.toAlgebra
    let : Algebra T₀.V ↥C.S := e₀.toAlgebra
    have : Algebra.IsIntegral T₀.V T₁.V := ⟨hint⟩
    let gAlg : T₁.V →ₐ[T₀.V] ↥C.S := { g with commutes' := hagree }
    have hb : IsIntegral T₀.V (g b) := (Algebra.IsIntegral.isIntegral b).map gAlg
    let v := NormedField.valuation (K := ↥C.S)
    let e' : T₀.V →+* v.integer := e₀.codRestrict v.integer (fun a => by
      rw [Valuation.mem_integer_iff]
      exact_mod_cast hle₀ a)
    let : Algebra T₀.V v.integer := e'.toAlgebra
    have : IsScalarTower T₀.V v.integer ↥C.S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hb' : IsIntegral v.integer (g b) := hb.tower_top
    have := (Valuation.integer.integers v).isIntegral_iff_v_le_one.1 hb'
    exact_mod_cast this
  refine ⟨hle₁, ?_⟩
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible T₀.V
  obtain ⟨π₁, hπ₁⟩ := IsDiscreteValuationRing.exists_irreducible T₁.V
  have hφπ : φ π₀ ≠ 0 := fun h => hπ₀.ne_zero (hφ (h.trans (map_zero φ).symm))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hφπ hπ₁
  have hn : 0 < n := by
    have : IsLocalHom φ := hint.isLocalHom hφ
    rcases n with _ | n
    · exfalso
      apply hπ₀.not_isUnit
      refine isUnit_of_map_unit φ π₀ ?_
      rw [hu]; simp
    · omega
  have hπ₀1 : ‖g (φ π₀)‖ < 1 := by
    change ‖e₁ (algebraMap T₁.V T₁.Fr (φ π₀))‖ < 1
    rw [hagree π₀]
    exact hlt₀ π₀ ((IsLocalRing.mem_maximalIdeal π₀).2 hπ₀.not_isUnit)
  have hπ₁1 : ‖g π₁‖ < 1 := by
    have e : π₁ ^ n = (u⁻¹ : T₁.Vˣ) * φ π₀ := by rw [hu, Units.inv_mul_cancel_left]
    have hpow : ‖g π₁‖ ^ n < 1 := by
      rw [← norm_pow, ← map_pow, e, map_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hle₁ _) (norm_nonneg _) hπ₀1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 hpow
  intro b hb
  rw [hπ₁.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, rfl⟩ := hb
  change ‖g (π₁ * c)‖ < 1
  rw [map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hπ₁1 (hle₁ c)

/-- A finite injective map between CDVRs transfers OverLa along the induced fraction-field map. -/
theorem overLa_cdvr_ext {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {la : HeightOneSpectrum R} {T₀ : CDVR} {io : K →+* T₀.Fr} {e : ℕ}
    (ho : OverLa la T₀.V io e) (T₁ : CDVR) (φ : T₀.V →+* T₁.V)
    (hφ : Function.Injective φ) (hfin : φ.Finite) :
    ∃ (i : T₀.Fr →+* T₁.Fr) (ρ : ℕ), 0 < ρ ∧
      (∀ a : T₀.V, i (algebraMap T₀.V T₀.Fr a) = algebraMap T₁.V T₁.Fr (φ a)) ∧
      OverLa la T₁.V (i.comp io) (ρ * e) := by
  obtain ⟨i, ρ, hρ, hi, hv, -⟩ :=
    GlobalTheory.EtaVal.finite_extension_ramification_embedding T₀ T₁ φ hφ hfin
  exact ⟨i, ρ, hρ, hi, ho.bc i hρ hv⟩

private theorem norm_unit_eq_one_emb {p : ℕ} {C : SCF p} (T₁ : CDVR) (e₁ : T₁.Fr →+* ↥C.S)
    (hle : ∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1) (u : T₁.Vˣ) :
    ‖e₁ (algebraMap T₁.V T₁.Fr u)‖ = 1 := by
  have h1 : ‖e₁ (algebraMap T₁.V T₁.Fr u)‖ ≤ 1 := hle u
  have h2 : ‖e₁ (algebraMap T₁.V T₁.Fr (u⁻¹ : T₁.Vˣ))‖ ≤ 1 := hle (u⁻¹ : T₁.Vˣ)
  have h3 : ‖e₁ (algebraMap T₁.V T₁.Fr u)‖ * ‖e₁ (algebraMap T₁.V T₁.Fr (u⁻¹ : T₁.Vˣ))‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, norm_one]
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg (e₁ (algebraMap T₁.V T₁.Fr u))]

private theorem vV_zpow {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K'] [Algebra V K'] [IsFractionRing V K'] {x : K'} (_hx : x ≠ 0) (k : ℤ) :
    vV V (x ^ k) = k * vV V x := by
  have hpow : valV V (x ^ k) = (valV V x) ^ k := map_zpow₀ (valV V) x k
  simp only [vV, hpow, WithZero.log_zpow]
  ring

private theorem norm_eq_zpow_vV {p : ℕ} {C : SCF p} (T₁ : CDVR) (e₁ : T₁.Fr →+* ↥C.S)
    (hle : ∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1)
    {ϖ : T₁.V} (hϖ : Irreducible ϖ) {x : T₁.Fr} (hx : x ≠ 0) :
    ‖e₁ x‖ = ‖e₁ (algebraMap T₁.V T₁.Fr ϖ)‖ ^ (vV T₁.V x) := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := T₁.V) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨m, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨k, us, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  have hϖ0 : algebraMap T₁.V T₁.Fr ϖ ≠ 0 :=
    GlobalTheory.EtaVal.FiniteExt.alg_ne hϖ.ne_zero
  have hga : algebraMap T₁.V T₁.Fr (ua * ϖ ^ m) ≠ 0 :=
    GlobalTheory.EtaVal.FiniteExt.alg_ne (mul_ne_zero ua.ne_zero (pow_ne_zero m hϖ.ne_zero))
  have hgs : algebraMap T₁.V T₁.Fr (us * ϖ ^ k) ≠ 0 :=
    GlobalTheory.EtaVal.FiniteExt.alg_ne (mul_ne_zero us.ne_zero (pow_ne_zero k hϖ.ne_zero))
  have hv_div : vV T₁.V (algebraMap T₁.V T₁.Fr (ua * ϖ ^ m) / algebraMap T₁.V T₁.Fr (us * ϖ ^ k)) =
      (m : ℤ) - (k : ℤ) := by
    have hmul := vV_mul (V := T₁.V) hx hgs
    rw [div_mul_cancel₀ _ hgs] at hmul
    rw [GlobalTheory.EtaVal.FiniteExt.vV_eq hϖ ua.isUnit m,
        GlobalTheory.EtaVal.FiniteExt.vV_eq hϖ us.isUnit k] at hmul
    omega
  rw [hv_div, map_div₀, norm_div, map_mul, map_mul, map_pow, map_pow,
      map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_unit_eq_one_emb T₁ e₁ hle ua, norm_unit_eq_one_emb T₁ e₁ hle us,
      one_mul, one_mul, zpow_sub₀ (norm_ne_zero_iff.2 ((map_ne_zero e₁).2 hϖ0)),
      zpow_natCast, zpow_natCast]

private theorem vV_nonneg_iff_norm_le_one {p : ℕ} {C : SCF p} (T₁ : CDVR) (e₁ : T₁.Fr →+* ↥C.S)
    (hle : ∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1)
    (hlt : ∀ b ∈ maximalIdeal T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ < 1)
    {x : T₁.Fr} (hx : x ≠ 0) :
    0 ≤ vV T₁.V x ↔ ‖e₁ x‖ ≤ 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T₁.V
  rw [norm_eq_zpow_vV T₁ e₁ hle hϖ hx]
  have hϖ0 : 0 < ‖e₁ (algebraMap T₁.V T₁.Fr ϖ)‖ :=
    norm_pos_iff.2 ((map_ne_zero e₁).2 (GlobalTheory.EtaVal.FiniteExt.alg_ne hϖ.ne_zero))
  have hϖ1 : ‖e₁ (algebraMap T₁.V T₁.Fr ϖ)‖ < 1 :=
    hlt ϖ ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
  set r := ‖e₁ (algebraMap T₁.V T₁.Fr ϖ)‖
  constructor
  · intro hv
    lift vV T₁.V x to ℕ using hv with n
    rw [zpow_natCast]
    exact pow_le_one₀ hϖ0.le hϖ1.le
  · intro hle'
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -vV T₁.V x := by omega
    lift (-vV T₁.V x) to ℕ using hpos.le with n hn
    have hn0 : 0 < n := by omega
    have hlt1 : r ^ n < 1 := pow_lt_one₀ hϖ0.le hϖ1 hn0.ne'
    have hrz : r ^ (vV T₁.V x) = (r ^ n)⁻¹ := by
      rw [show vV T₁.V x = -(n : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hrz] at hle'
    have hge1 : (1 : ℝ) < (r ^ n)⁻¹ := one_lt_inv₀ (pow_pos hϖ0 n) |>.2 hlt1
    linarith

private theorem vV_pos_iff_norm_lt_one {p : ℕ} {C : SCF p} (T₁ : CDVR) (e₁ : T₁.Fr →+* ↥C.S)
    (hle : ∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1)
    (hlt : ∀ b ∈ maximalIdeal T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ < 1)
    {x : T₁.Fr} (hx : x ≠ 0) :
    0 < vV T₁.V x ↔ ‖e₁ x‖ < 1 := by
  have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hinv_v : vV T₁.V x⁻¹ = -vV T₁.V x := by
    have := vV_zpow (V := T₁.V) hx (-1)
    simpa using this
  have hinv_n : ‖e₁ x⁻¹‖ = ‖e₁ x‖⁻¹ := by rw [map_inv₀, norm_inv]
  have hpos : 0 < ‖e₁ x‖ := norm_pos_iff.2 ((map_ne_zero e₁).2 hx)
  have hiff := vV_nonneg_iff_norm_le_one T₁ e₁ hle hlt hxinv
  rw [hinv_v, hinv_n] at hiff
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have h1 : ‖e₁ x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have h2 : 0 ≤ -vV T₁.V x := hiff.2 h1
    omega
  · intro h
    by_contra hle0
    push Not at hle0
    have h2 : ‖e₁ x‖⁻¹ ≤ 1 := hiff.1 (by omega)
    have hgt : 1 < ‖e₁ x‖⁻¹ := (one_lt_inv₀ hpos).2 h
    linarith

/-- A bounded local embedding matching a finite place's valuation subring implies OverLa. -/
theorem overLa_of_norm_compat {F : Type} [Field F] [NumberField F]
    (la : HeightOneSpectrum (𝓞 F)) {p : ℕ} {C : SCF p}
    (T₁ : CDVR) (io : F →+* T₁.Fr) (e₁ : T₁.Fr →+* ↥C.S)
    (hle : ∀ b : T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ ≤ 1)
    (hlt : ∀ b ∈ maximalIdeal T₁.V, ‖e₁ (algebraMap T₁.V T₁.Fr b)‖ < 1)
    (hcompat : ∀ x : F, ‖e₁ (io x)‖ ≤ 1 ↔ la.valuation F x ≤ 1) :
    ∃ e : ℕ, OverLa la T₁.V io e := by
  obtain ⟨π, hπ⟩ := la.intValuation_exists_uniformizer
  have hπF : la.valuation F (π : F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have hπ0 : (π : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hπF
    cases hπF
  have hπ_lt : la.valuation F (π : F) < 1 := by
    rw [hπF]
    exact WithZero.exp_lt_exp.2 (by omega)
  have hπ_norm_lt : ‖e₁ (io (π : F))‖ < 1 := by
    have hnot : ¬ la.valuation F ((π : F)⁻¹) ≤ 1 := by
      rw [map_inv₀]
      have hpos : 0 < la.valuation F (π : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0)
      rw [inv_le_one₀ hpos]
      exact not_le.2 hπ_lt
    have hnotn : ¬ ‖e₁ (io ((π : F)⁻¹))‖ ≤ 1 := fun h => hnot ((hcompat _).1 h)
    rw [map_inv₀, map_inv₀, norm_inv] at hnotn
    have hpos : 0 < ‖e₁ (io (π : F))‖ := norm_pos_iff.2 ((map_ne_zero e₁).2 ((map_ne_zero io).2 hπ0))
    by_contra hge
    push Not at hge
    exact hnotn (inv_le_one_of_one_le₀ hge)
  have hvπ_pos : 0 < vV T₁.V (io (π : F)) :=
    (vV_pos_iff_norm_lt_one T₁ e₁ hle hlt ((map_ne_zero io).2 hπ0)).2 hπ_norm_lt
  let e : ℕ := (vV T₁.V (io (π : F))).toNat
  have he_pos : 0 < e := by omega
  have he_eq : (e : ℤ) = vV T₁.V (io (π : F)) := by omega
  refine ⟨e, he_pos, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    simp [vV, vLa]
  set k : ℤ := vLa la a
  let u : F := a * (π : F) ^ (-k)
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero (-k) hπ0)
  have hval_u : la.valuation F u = 1 := by
    have hne : la.valuation F u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
    have hne_a : la.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
    have hne_p : la.valuation F (π : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
    have hlog : WithZero.log (la.valuation F u) = 0 := by
      dsimp only [u]
      rw [map_mul, map_zpow₀, WithZero.log_mul hne_a (zpow_ne_zero (-k) hne_p),
          WithZero.log_zpow, hπF, WithZero.log_exp]
      simp [k, vLa]
    rw [← WithZero.exp_log hne, hlog, WithZero.exp_zero]
  have hu_le : la.valuation F u ≤ 1 := hval_u.le
  have huinv_le : la.valuation F u⁻¹ ≤ 1 := by rw [map_inv₀, hval_u, inv_one]
  have hv_u0 : 0 ≤ vV T₁.V (io u) :=
    (vV_nonneg_iff_norm_le_one T₁ e₁ hle hlt ((map_ne_zero io).2 hu0)).2 ((hcompat u).2 hu_le)
  have hv_uinv0 : 0 ≤ vV T₁.V (io u⁻¹) :=
    (vV_nonneg_iff_norm_le_one T₁ e₁ hle hlt ((map_ne_zero io).2 (inv_ne_zero hu0))).2
      ((hcompat u⁻¹).2 huinv_le)
  have hv_uinv : vV T₁.V (io u⁻¹) = -vV T₁.V (io u) := by
    have h1 := vV_mul (V := T₁.V) ((map_ne_zero io).2 hu0) ((map_ne_zero io).2 (inv_ne_zero hu0))
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one] at h1
    have h0 : vV T₁.V (1 : T₁.Fr) = 0 := by simp [vV]
    omega
  have hv_u : vV T₁.V (io u) = 0 := by omega
  have ha_eq : a = u * (π : F) ^ k := by
    dsimp only [u]
    rw [mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [ha_eq]
  rw [map_mul, map_zpow₀,
      vV_mul ((map_ne_zero io).2 hu0) (zpow_ne_zero k ((map_ne_zero io).2 hπ0)),
      hv_u, zero_add, vV_zpow ((map_ne_zero io).2 hπ0), ← he_eq]
  ring

/-- Extend the arithmetic coefficient embedding into `C.S`, obtaining both the finite place
`v : PlL D p` whose `placeW` matches the chart valuation ring and the corresponding prime
`la₂ : HeightOneSpectrum (𝓞 κ.c.F)` satisfying `BaseAt` and exact norm compatibility. -/
theorem exists_extension_with_place {D : D7} {A : Amb D} (κ : Lv A)
    {p : ℕ} [hp : Fact p.Prime] (C : SCF p)
    {K : IntermediateField ℚ ℂ} (hle : K ≤ κ.c.F) (f₁ : K →+* ↥C.S)
    (jC : PlL D p → (DV.KW p →+* ℂ))
    (hjC : ∀ v, JcPin D p v (jC v)) :
    ∃ (v : PlL D p) (la₂ : HeightOneSpectrum (𝓞 κ.c.F)) (f₂ : κ.c.F →+* ↥C.S),
      (∀ x : K, f₂ (IntermediateField.inclusion hle x) = f₁ x) ∧
      (∀ x : κ.c.F, ‖f₂ x‖ ≤ 1 ↔ la₂.valuation κ.c.F x ≤ 1) ∧
      (∀ x : κ.c.F, x ∈ κ.c.V (placeW D p v (jC v)) ↔ la₂.valuation κ.c.F x ≤ 1) ∧
      PointsOfFlagModel.BaseAt la₂ (κ.c.V (placeW D p v (jC v))).subtype := by
  have := κ.c.fin
  obtain ⟨f₂, hf₂⟩ := ValuationLift.extend_embedding hle f₁
  have hpC : ‖(p : ↥C.S)‖ < 1 := by
    rw [C.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  let f : D.what₂.LL →+* ↥C.S := f₂.comp κ.e.toRingHom
  let U := EmbExt.ballPre f
  have hpU : (p : D.what₂.LL) ∈ U.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, EmbExt.ballPre_lt_one]
    simpa using hpC
  obtain ⟨v, hv, heq⟩ := ValuationLift.exists_prime_eq U p hp.out hpU
  let vv : PlL D p := ⟨v, hv⟩
  let U₂ := EmbExt.ballPre f₂
  have hpU₂ : (p : κ.c.F) ∈ U₂.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, EmbExt.ballPre_lt_one]
    simpa using hpC
  obtain ⟨la₂, -, heq₂⟩ := ValuationLift.exists_prime_eq U₂ p hp.out hpU₂
  have hnorm : ∀ x : κ.c.F, ‖f₂ x‖ ≤ 1 ↔ la₂.valuation κ.c.F x ≤ 1 := by
    intro x
    change x ∈ U₂ ↔ la₂.valuation κ.c.F x ≤ 1
    rw [← heq₂, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    rfl
  have hmem : ∀ x : κ.c.F, x ∈ κ.c.V (placeW D p vv (jC vv)) ↔ la₂.valuation κ.c.F x ≤ 1 := by
    intro x
    obtain ⟨a, rfl⟩ := κ.e.surjective x
    have h1 : κ.e a ∈ κ.c.V (placeW D p vv (jC vv)) ↔ D.what₂.embLL a ∈ placeW D p vv (jC vv) := by
      change ((κ.e a : κ.c.F) : ℂ) ∈ placeW D p vv (jC vv) ↔ _
      rw [κ.e_emb a]
    have h2 : D.what₂.embLL a ∈ placeW D p vv (jC vv) ↔ v.valuation D.what₂.LL a ≤ 1 :=
      (placeW_spec D p vv (jC vv) (hjC vv)).1 a
    have h3 : v.valuation D.what₂.LL a ≤ 1 ↔ a ∈ U := by
      rw [← heq, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      rfl
    have h4 : a ∈ U ↔ ‖f₂ (κ.e a)‖ ≤ 1 := Iff.rfl
    exact h1.trans (h2.trans (h3.trans (h4.trans (hnorm (κ.e a)))))
  refine ⟨vv, la₂, f₂, hf₂, hnorm, hmem, Subtype.val_injective, fun x => ?_⟩
  constructor
  · rintro ⟨y, rfl⟩
    exact (hmem y.val).1 y.property
  · intro hx
    exact ⟨⟨x, (hmem x).2 hx⟩, rfl⟩

#print axioms norm_bounds_of_integral_ext
#print axioms overLa_cdvr_ext
#print axioms overLa_of_norm_compat
#print axioms exists_extension_with_place

end SingleEmbeddingVal
