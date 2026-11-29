import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.EmbeddingCompatHeq
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.PositionOfIntro

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Mem.Fld

namespace FirstRowObstruction

theorem zeta_lcm_mem (K : IntermediateField ℚ ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hzm : zeta m ∈ K) (hzn : zeta n ∈ K) : zeta (Nat.lcm m n) ∈ K := by
  let a : K := ⟨zeta m, hzm⟩
  let b : K := ⟨zeta n, hzn⟩
  have ha : IsPrimitiveRoot a m :=
    (Complex.isPrimitiveRoot_exp m hm).of_map_of_injective (f := K.subtype) Subtype.coe_injective
  have hb : IsPrimitiveRoot b n :=
    (Complex.isPrimitiveRoot_exp n hn).of_map_of_injective (f := K.subtype) Subtype.coe_injective
  let r := a ^ (m / m.factorizationLCMLeft n) * b ^ (n / m.factorizationLCMRight n)
  have hr : IsPrimitiveRoot r (Nat.lcm m n) := ha.pow_mul_pow_lcm hb hm hn
  have hrC := hr.map_of_injective (f := K.subtype) Subtype.coe_injective
  have hmn : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm hn
  have : NeZero (Nat.lcm m n) := ⟨hmn⟩
  obtain ⟨i, -, he⟩ := hrC.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp _ hmn).pow_eq_one
  change (r : ℂ) ^ i = zeta (Nat.lcm m n) at he
  rw [← he]
  exact K.pow_mem r.property i

theorem base_aux_roots_up_to_four (B : Base) {c : ℕ} (hc : c ≤ 4) :
    zeta (15 ^ c) ∈ B.LLC := by
  have h3 : zeta (3 ^ 4) ∈ B.KsC :=
    B.rootsField_le_KsC ((le_sup_right.trans le_sup_left : cycField (3 ^ 4) ≤ rootsField B.toPre)
      (IntermediateField.mem_adjoin_simple_self ℚ _))
  have h5 : zeta (5 ^ 4) ∈ B.KsC :=
    B.rootsField_le_KsC ((le_sup_right : cycField (5 ^ 4) ≤ rootsField B.toPre)
      (IntermediateField.mem_adjoin_simple_self ℚ _))
  have h15 : zeta (15 ^ 4) ∈ B.KsC := by
    simpa only [show Nat.lcm (3 ^ 4) (5 ^ 4) = 15 ^ 4 by decide] using
      zeta_lcm_mem B.KsC (by norm_num : 3 ^ 4 ≠ 0) (by norm_num : 5 ^ 4 ≠ 0) h3 h5
  have hsmall : zeta (15 ^ c) ∈ B.KsC :=
    (cycField_mono (by norm_num : 15 ^ 4 ≠ 0) (pow_dvd_pow 15 hc)).trans
      (cycField_le_iff.mpr h15) (IntermediateField.mem_adjoin_simple_self ℚ _)
  exact B.fixedField_le_coefficientField (B.KsC_le_LL0C hsmall)

theorem actual_aux_roots_up_to_four {B : Base} {f : Fr B.toPre} {T : TwDat B}
    (w : ColW B f T) (Z : w.Lt) {c : ℕ} (hc : c ≤ 4) :
    zeta (15 ^ c) ∈ fieldLL (w.D Z) := base_aux_roots_up_to_four B hc

theorem base_g_root (B : Base) (k : Fin 2) : zeta (B.host.g k) ∈ B.LLC := by
  have hp := B.host.g_prime k
  have hbig : cycField (B.host.g k * (B.host.g k - 1)) ≤ rootsField B.toPre := by
    fin_cases k
    · exact ((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_sup_left
    · exact (le_sup_right.trans le_sup_left).trans le_sup_left
  have hroot : zeta (B.host.g k) ∈ B.KsC :=
    ((cycField_mono (mul_ne_zero hp.ne_zero (by have := hp.two_le; omega))
      (dvd_mul_right _ _)).trans (hbig.trans B.rootsField_le_KsC))
      (IntermediateField.mem_adjoin_simple_self ℚ _)
  exact B.fixedField_le_coefficientField (B.KsC_le_LL0C hroot)

theorem actual_full_aux_roots_up_to_four {B : Base} {f : Fr B.toPre} {T : TwDat B}
    (w : ColW B f T) (Z : w.Lt) {c : ℕ} (hc : c ≤ 4) :
    zeta (Nat.lcm ((w.D Z).host.g 0 * (w.D Z).host.g 1) (15 ^ c)) ∈ fieldLL (w.D Z) := by
  have hco : Nat.Coprime (B.host.g 0) (B.host.g 1) :=
    (Nat.coprime_primes (B.host.g_prime 0) (B.host.g_prime 1)).mpr B.host.g_ne
  have hg : zeta (B.host.g 0 * B.host.g 1) ∈ B.LLC := by
    simpa only [hco.lcm_eq_mul] using zeta_lcm_mem B.LLC (B.host.g_prime 0).ne_zero
      (B.host.g_prime 1).ne_zero (base_g_root B 0) (base_g_root B 1)
  exact zeta_lcm_mem B.LLC
    (mul_ne_zero (B.host.g_prime 0).ne_zero (B.host.g_prime 1).ne_zero)
    (pow_ne_zero _ (by decide : 15 ≠ 0)) hg (base_aux_roots_up_to_four B hc)

theorem actual_isLargeFor_aux_iff_curveOver {B : Base} {f : Fr B.toPre} {T : TwDat B}
    (w : ColW B f T) (Z : w.Lt) (A : Amb (w.D Z)) {c : ℕ} (hc : c ≤ 4) :
    IsLargeFor A (Nat.lcm ((w.D Z).host.g 0 * (w.D Z).host.g 1) (15 ^ c)) ↔
      GlobalTheory.CompRat.CurveOver A.H (fieldLL (w.D Z))
        (Nat.lcm ((w.D Z).host.g 0 * (w.D Z).host.g 1) (15 ^ c)) :=
  ⟨And.right, fun hcurve => ⟨actual_full_aux_roots_up_to_four w Z hc, hcurve⟩⟩

theorem root_mem_totient_le {D : D7} {n : ℕ} (hn : n ≠ 0)
    (hz : zeta n ∈ fieldLL D) : n.totient ≤ Module.finrank ℚ D.what₂.LL := by
  obtain ⟨x, hx⟩ := hz
  have hrC : IsPrimitiveRoot (D.what₂.embLL x) n := by
    change D.what₂.embLL x = zeta n at hx
    rw [hx]
    exact Complex.isPrimitiveRoot_exp n hn
  have hr : IsPrimitiveRoot x n := hrC.of_map_of_injective D.what₂.embLL.injective
  have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm n n) ℚ) := by
    simpa only [Nat.lcm_self] using Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn)
  simpa only [Nat.lcm_self] using hr.lcm_totient_le_finrank hr hirr

theorem missing_sufficiently_high_aux_root (D : D7) :
    zeta (15 ^ (Module.finrank ℚ D.what₂.LL + 1)) ∉ fieldLL D := by
  intro hroot
  let r := Module.finrank ℚ D.what₂.LL
  have hdvd : 3 ^ (r + 1) ∣ 15 ^ (r + 1) := pow_dvd_pow_of_dvd (by decide : 3 ∣ 15) _
  have h3 : zeta (3 ^ (r + 1)) ∈ fieldLL D :=
    ((cycField_mono (pow_ne_zero _ (by decide : 15 ≠ 0)) hdvd).trans
      (cycField_le_iff.mpr hroot)) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hbound := root_mem_totient_le (pow_ne_zero _ (by decide : 3 ≠ 0)) h3
  rw [Nat.totient_prime_pow_succ Nat.prime_three] at hbound
  have hlt : r < 3 ^ r := Nat.lt_pow_self (by decide : 1 < 3)
  change 3 ^ r * (3 - 1) ≤ r at hbound
  omega

theorem famOver_aux_root {D : D7} {Q : KitClass D} {T : Top D}
    {h : LawsP T} {c : ℕ} (Φ : FamOver Q T h c) :
    zeta (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ c)) ∈ fieldLL D := by
  have hs := ((exists_lv_iff _ Φ.F.κs.l).mp ⟨Φ.F.κs, rfl⟩).2.1
  simpa only [Level.M', Φ.F.κs_M.1, Φ.F.κg_M, Φ.exp] using hs

theorem no_family_at_sufficiently_high_exponent {D : D7} {Q : KitClass D}
    {T : Top D} {h : LawsP T} :
    IsEmpty (FamOver Q T h (Module.finrank ℚ D.what₂.LL + 1)) := by
  refine ⟨fun Φ => missing_sufficiently_high_aux_root D ?_⟩
  have hr := famOver_aux_root Φ
  exact ((cycField_mono (Nat.lcm_ne_zero
      (mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero)
      (pow_ne_zero _ (by decide : 15 ≠ 0))) (Nat.dvd_lcm_right _ _)).trans
    (cycField_le_iff.mpr hr)) (IntermediateField.mem_adjoin_simple_self ℚ _)

#print axioms base_aux_roots_up_to_four
#print axioms actual_aux_roots_up_to_four
#print axioms actual_full_aux_roots_up_to_four
#print axioms actual_isLargeFor_aux_iff_curveOver
#print axioms missing_sufficiently_high_aux_root
#print axioms no_family_at_sufficiently_high_exponent

end FirstRowObstruction
