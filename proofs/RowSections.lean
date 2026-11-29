import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NotLamAreShift
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.PeriodFactorisationScalarReferenceTupleEqOne

noncomputable section
namespace GenuineRowSections

open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.Cartier
attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- Preimages of the original lattice generators span each actual row over its field. -/
theorem of_generators {D : D7} (X : DivX D) {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m)
    (S : Submodule D.what₂.LL (X.MjH j).V)
    (H : ∀ x, X.jM j x ∈ (D.what₂.MjLat j).carrier → x ∈ S) (x : (X.MjH j).V) :
    x ∈ S := by
  classical
  obtain ⟨t, ht⟩ := GlobalTheory.Mem.R3.Rw.NumDef.jM_mem_rng D X j h₁ h₂ x
  have lift (v) (hv : v ∈ (D.what₂.MjLat j).gen) := X.MjLat_sub j h₁ h₂ v hv
  choose e he using lift
  let y := ∑ v ∈ (D.what₂.MjLat j).gen.attach, t v.1 • e v.1 v.2
  have hy : y = x := by
    apply Idx.jM_inj X j
    rw [ht]
    simp only [y, map_sum, map_smulₛₗ, he]
    exact Finset.sum_attach _ (fun v => D.what₂.embLL (t v) • v)
  rw [← hy]
  apply S.sum_mem
  intro v _
  apply S.smul_mem
  apply H
  rw [he]
  refine ⟨fun u => if u = v.1 then 1 else 0, ?_⟩
  simp [apply_ite, Finset.sum_ite_eq', v.2]

/-- Boundary vanishing defines a vector space for the actual projective geometry. -/
def vanishing {K : Type} [Field K] (Y : GlobalTheory.ProjVar.Var K)
    (Δ : Y.Dv) (Z : Y.Cl) : Submodule K Y.Fn where
  carrier := {f | Y.vanishOn Δ f Z}
  zero_mem' := fun z _ => Δ.vanishesAt_zero z
  add_mem' := fun hx hy z hz => (hx z hz).add (hy z hz)
  smul_mem' := by
    intro a f hf z hz
    obtain ⟨g, hg, hzero⟩ := hf z hz
    refine ⟨g, hg, ?_⟩
    rw [Algebra.smul_def, mul_assoc]
    exact (by simpa [mul_comm] using hzero.mul (Y.regAt_algebraMap z a))

/-- Once true family readings exist, they imply all the row sections vanish at the boundary. -/
theorem cuspTie_of_reads {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Q T h c) (X : DivX D)
    (iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[D.what₂.LL]
      (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a))
    (hiM : ∀ j a x, iM j a x ∈ (geoTrue D.what₂.LL).H0
      ((Φ.fam.Uw j).alg.Yv a) ((Φ.fam.Uw j).alg.Lw a
        (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i))))
    (hr : Φ.Reads X iM) :
    CuspTieX (GlobalTheory.VarietyModelRecord.record X Φ.fam iM hiM Φ.dH) := by
  intro j h₁ h₂ a x
  obtain ⟨_, w, s, φ, _, hw, _, hlat, _, _, hagree⟩ := hr j h₁ h₂
  let Y := (Φ.fam.Uw j).alg.Yv a
  let Δ := (Φ.fam.Uw j).alg.Lw a (wtOfN (datW D Φ.fam.κg j).N w)
  let Z := (Φ.fam.Uw j).alg.Ybd a
  have hvan : iM j a x ∈ vanishing Y Δ Z := by
    apply of_generators X h₁ h₂ ((vanishing Y Δ Z).comap (iM j a)) _ x
    intro y hy
    obtain ⟨f, hf⟩ := hlat hy
    change iM j a y ∈ vanishing Y Δ Z
    rw [hagree f y hf.symm a]
    exact Φ.P.cmp_cusp j w a (f : Φ.P.Cusp j w)
  change (geoTrue D.what₂.LL).vanishOn _ ((Φ.fam.Uw j).alg.Lw a
    (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i))) (iM j a x) _
  rw [← hw]
  exact hvan

#print axioms cuspTie_of_reads
end GenuineRowSections
