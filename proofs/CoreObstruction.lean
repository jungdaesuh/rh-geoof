import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.EmbeddingCompatHeq

/-!
Necessary conditions for the original IsGeoOf/FamOver interface.
These import the actual original compiled modules; nothing is axiomatized here.
The file deliberately does not assert that an original row core violates them.
-/

noncomputable section

set_option autoImplicit false

open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory.ShFam

namespace OriginalCoreObstruction

variable {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}

theorem famOver_base_level (Φ : FamOver Q T h c) : T.Q.l.A = 1 := by
  have hl : T.Q.l = Φ.F.κg.l := AsmCheck.level_eq (h := h) (t := Φ.t)
  exact (congrArg (fun l => l.A) hl).trans Φ.F.κg_A

theorem famOver_aux_level (Φ : FamOver Q T h c) :
    Φ.F.κs.l.A = 15 ^ c ∧ Φ.F.κs.l.M = Φ.F.κg.l.M :=
  ⟨Φ.exp, Φ.F.κs_M.1⟩

theorem famOver_positive_exponent (Φ : FamOver Q T h c) : 0 < c := by
  by_contra hn
  have hc : c = 0 := by omega
  obtain ⟨b, hb, he⟩ := Φ.F.κs_A
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hp : 0 < (15 : ℕ) ^ b := by positivity
  have he' := he.symm.trans Φ.exp
  simp only [hc, pow_zero, pow_succ] at he'
  omega

theorem famOver_largeFor (Φ : FamOver Q T h c) : LargeFor T.Q h.pins.1 c := by
  have hg := ((exists_lv_iff _ Φ.F.κg.l).mp ⟨Φ.F.κg, rfl⟩).2
  have hs := ((exists_lv_iff _ Φ.F.κs.l).mp ⟨Φ.F.κs, rfl⟩).2
  constructor
  · simpa only [Level.M', Φ.F.κg_M, Φ.F.κg_A, Nat.lcm_one_right] using hg
  · simpa only [Level.M', Φ.F.κs_M.1, Φ.F.κg_M, Φ.exp] using hs

theorem famOver_aux_root (Φ : FamOver Q T h c) :
    zeta (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ c)) ∈ fieldLL D :=
  (famOver_largeFor Φ).2.1

theorem isGeoOf_core_laws {J : Core D} {X : DivX D}
    (hx : IsGeoOf Q J c X) : LawsCore J := by
  obtain ⟨T, h, Φ, X₀, iM, hiM, hJ, hX, hR, hv⟩ := hx
  exact hJ ▸ h.toLawsCore

theorem isGeoOf_core_base_level {J : Core D} {X : DivX D}
    (hx : IsGeoOf Q J c X) : J.Q.l.A = 1 := by
  obtain ⟨T, h, Φ, X₀, iM, hiM, hJ, hX, hR, hv⟩ := hx
  exact hJ ▸ famOver_base_level Φ

theorem isGeoOf_positive_exponent {J : Core D} {X : DivX D}
    (hx : IsGeoOf Q J c X) : 0 < c := by
  obtain ⟨T, h, Φ, X₀, iM, hiM, hJ, hX, hR, hv⟩ := hx
  exact famOver_positive_exponent Φ

theorem isGeoOf_aux_root {J : Core D} {X : DivX D}
    (hx : IsGeoOf Q J c X) :
    zeta (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ c)) ∈ fieldLL D := by
  obtain ⟨T, h, Φ, X₀, iM, hiM, hJ, hX, hR, hv⟩ := hx
  exact famOver_aux_root Φ

theorem not_isGeoOf_of_base_level {J : Core D}
    (hJ : J.Q.l.A ≠ 1) (X : DivX D) : ¬ IsGeoOf Q J c X :=
  fun hx => hJ (isGeoOf_core_base_level hx)

theorem not_isGeoOf_of_missing_root {J : Core D}
    (hroot : zeta (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ c)) ∉ fieldLL D)
    (X : DivX D) : ¬ IsGeoOf Q J c X :=
  fun hx => hroot (isGeoOf_aux_root hx)

theorem not_isGeoOf_zero {J : Core D} (X : DivX D) : ¬ IsGeoOf Q J 0 X := by
  intro hx
  exact (Nat.lt_irrefl 0) (isGeoOf_positive_exponent hx)

#print axioms famOver_base_level
#print axioms famOver_largeFor
#print axioms isGeoOf_aux_root
#print axioms not_isGeoOf_of_missing_root
#print axioms not_isGeoOf_zero

end OriginalCoreObstruction
