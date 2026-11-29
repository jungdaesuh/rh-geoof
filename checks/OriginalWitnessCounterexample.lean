import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.TupPinsOfMuIsW

/-!
The original `geoOver_stages` selects `divXFl`, and `exists_divT` grafts its
geometric model onto the arithmetic divisor. That model declares every
divisor nef. On the projective line the negative hyperplane has degree −1,
so it is not nef. This rules out both choices for every row and kit class.
-/

namespace OriginalWitnessCounterexample

open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo
open GlobalTheory.Mem.Top.Bl GlobalTheory.TrueGeo GlobalTheory.ProjVar
open GlobalTheory.ShFam.Pad

attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {D : D7} (Q : ∀ D : D7, GlobalTheory.ShFam.KitClass D) (J : Formalism.L2.Pj.Core D)

/-- The genuine geometric model has a divisor of negative degree on the projective line. -/
theorem not_geoOf_of_all_nef (X : DivX D) (all_nef : ∀ Y L, X.geo.nef Y L) :
    ¬ geoOf Q D J X := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, hX, _, _⟩ := h.1
  have model_eq : X.geo = geoTrue D.what₂.LL := congrArg (fun V : DivX D => V.geo) hX
  have all_nef_true : ∀ Y L, (geoTrue D.what₂.LL).nef Y L := model_eq ▸ all_nef
  have neg_nef := all_nef_true (proj D.what₂.LL 1) ((-1 : ℤ) • projHyp D.what₂.LL 1)
  have : (0 : ℤ) ≤ -1 := (nef_zsmul_projHyp_line D.what₂.LL (-1)).1 neg_nef
  omega

variable (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (X₀ : DivX D)

/-- The geometric witness selected by the original `geoOver_stages`. -/
theorem not_geoOf_divXFl : ¬ geoOf Q D J (divXFl D jc X₀) :=
  not_geoOf_of_all_nef Q J _ (fun _ _ => trivial)

/-- The graft used by the original divisor construction retains the same geometric model. -/
theorem not_geoOf_graft_divXFl :
    ¬ geoOf Q D J (GlobalTheory.GeoGraft.graft (divXFl D jc X₀) X₀
      (divXFl D jc X₀).iMj (divXFl D jc X₀).iMj_mem) :=
  not_geoOf_of_all_nef Q J _ (fun _ _ => trivial)

/-- Installing the canonical surface data satisfies the surface condition alone. -/
theorem graft_with_true_surfaces :
    let X := GlobalTheory.GeoGraft.graft (divXFl D jc X₀) X₀
      (divXFl D jc X₀).iMj (divXFl D jc X₀).iMj_mem
    HasTrueSurf (surfSt.put X) ∧ ¬ geoOf Q D J (surfSt.put X) := by
  dsimp only
  exact ⟨hasTrueSurf_put _, not_geoOf_of_all_nef Q J _ (fun _ _ => trivial)⟩

section OriginalInput

open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem.R3 GlobalTheory.Mem.Top.DivRec

variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat3 D A3 Ks} {F : Face3 D A3} {cG : G0 R.Pg D.R.r ≃* G0g D.nd}
  {X0 : BaseLevelRowSide D} {Y : Read (A3 := A3) R.toRealDat F.lv2 X0}

/-- The original arithmetic input `x0` has an empty surface type. -/
theorem not_geoOf_x0 (Z : ReadL R F X0 Y) (hP : Pins R F cG) (hH : Holds R F) :
    ¬ geoOf Q D J (x0 Z hP hH) := by
  intro h
  have eq : Empty = Surf := congrArg SurfSt.Surf h.2
  have inhabited : Nonempty Empty := eq ▸ (inferInstance : Nonempty Surf)
  exact inhabited.elim Empty.elim

end OriginalInput

#print axioms not_geoOf_x0
#print axioms not_geoOf_divXFl
#print axioms not_geoOf_graft_divXFl
#print axioms graft_with_true_surfaces

end OriginalWitnessCounterexample
