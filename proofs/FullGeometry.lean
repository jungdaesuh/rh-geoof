import RowSections
import FamilyInvariance
import CanonicalVdd
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.CoeffZeroEqZeroIff

noncomputable section
namespace GenuineRowSections
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.GeoGraft
attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {D : D7} {Q : ∀ D : D7, KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver (Q D) T h c) (X : DivX D)
    (iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[D.what₂.LL]
      (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a))

private theorem active_mem (hr : Φ.Reads X iM) {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m)
    (a : (Φ.fam.Uw j).Comp) (x : (X.MjH j).V) :
    iM j a x ∈ (geoTrue D.what₂.LL).H0 _ ((Φ.fam.Uw j).alg.Lw a
      (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i))) := by
  obtain ⟨_, w, s, φ, _, hw, _, hlat, _, _, hagree⟩ := hr j h₁ h₂
  rw [← hw]
  let S := (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
    ((Φ.fam.Uw j).alg.Lw a (wtOfN (datW D Φ.fam.κg j).N w))
  apply of_generators X h₁ h₂ (S.comap (iM j a)) _ x
  intro y hy
  obtain ⟨f, hf⟩ := hlat hy
  change iM j a y ∈ S
  rw [hagree f y hf.symm a]
  exact Φ.P.cmp_mem j w a (f : Φ.P.Cusp j w)

/-- Exact-family comparisons on the original rows suffice for the full original
geometry with retained row data. All other required fields are constructed. -/
theorem geoOver_of_reads (hc : 0 < c) (hr : Φ.Reads X iM) :
    GeoOver (GlobalTheory.Mem.Top.Bl.geoOf Q D T.toCore) X := by
  classical
  let B := Pad.surfSt.put (ArithmeticCanonicalVdd.withCanonicalVdd X)
  let m := fun j a => if 1 ≤ j ∧ j ≤ D.R.m then iM j a else 0
  have mem : ∀ j a x, m j a x ∈ (geoTrue D.what₂.LL).H0 _ ((Φ.fam.Uw j).alg.Lw a
        (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i))) := by
    intro j a x
    by_cases hj : 1 ≤ j ∧ j ≤ D.R.m
    · simpa only [m, if_pos hj] using active_mem Φ X iM hr hj.1 hj.2 a x
    · simp [m, hj]
  have hr' : Φ.Reads B m := by
    change Φ.Reads X m
    intro j h₁ h₂
    simpa only [m, if_pos (And.intro h₁ h₂)] using hr j h₁ h₂
  let Y := GlobalTheory.VarietyModelRecord.record B Φ.fam m mem Φ.dH
  refine ⟨Y, fun κ M => κ.inK M, ⟨Y, m, mem, rfl⟩, ?_, ?_⟩
  · exact ⟨Φ.fam, fun _ _ => Equiv.refl _, fun _ _ _ => Equiv.refl _,
      GlobalTheory.VarietyModelRecord.record_tied B Φ.fam m mem Φ.dH,
      GlobalTheory.ShFam.PinPlace.pinned_tiedFor D Φ.jC Φ.pin,
      cuspTie_of_reads Φ B m mem hr', Φ.isoInv, Φ.levInTie⟩
  · exact ⟨⟨c, hc, T, h, Φ, B, m, mem, rfl, rfl, hr', rfl⟩, rfl⟩

#print axioms geoOver_of_reads
end GenuineRowSections
