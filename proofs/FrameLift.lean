import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsStalkFactor
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.IsNatDiagIffIsDiag

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LocM

namespace FrameLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
  {R : Type} [CommRing R] [IsLocalRing R]

omit [IsLocalRing R] in
/-- The model eigenframe and local-system frame predicates have the same data. -/
theorem of_eigFrame {φ : c.F →+* R} {x : Sp R ⟶ Y.X} (f : EigFrame Y φ x) :
    IsFrame Y.t φ x f.v :=
  ⟨fun τ i => ⟨f.tan τ i, f.eig τ i⟩, f.basis⟩

/-- Any point over a local ring on a model's generic fibre admits a frame. -/
theorem at_gen (φ : c.F →+* R) (x : Sp R ⟶ gen Y)
    (hx : x ≫ genStr Y = spMap φ) :
    ∃ u : Vecs Dw Y.t R, IsFrame Y.t φ (x ≫ genι Y) u := by
  obtain ⟨f⟩ := GlobalTheory.ShFam.EigLoc.exists_eigFrame E H Dw l Xo c O β Y R φ x hx
  exact ⟨f.v, of_eigFrame Y f⟩

/-- A generic moduli point carries a frame on every model of that moduli space. -/
theorem at_generic_point (φ : c.F →+* R) (q : Sp R ⟶ Xo.XF c)
    (hq : q ≫ pullback.snd _ _ = spMap φ) :
    ∃ u : Vecs Dw Y.t R, IsFrame Y.t φ (q ≫ Y.j) u := by
  have hx : (q ≫ Y.jQ) ≫ genStr Y = spMap φ := by
    rw [Category.assoc, Y.jQ_over, hq]
  obtain ⟨u, hu⟩ := at_gen Y φ (q ≫ Y.jQ) hx
  exact ⟨u, by simpa only [Category.assoc, Model.j] using hu⟩

/-- The target point may be presented by a separate map identified with the generic point. -/
theorem at_target (φ : c.F →+* R) (x : Sp R ⟶ Y.X) (q : Sp R ⟶ Xo.XF c)
    (hq : q ≫ pullback.snd _ _ = spMap φ) (hx : x = q ≫ Y.j) :
    ∃ u : Vecs Dw Y.t R, IsFrame Y.t φ x u := by
  rw [hx]
  exact at_generic_point Y φ q hq

#print axioms of_eigFrame
#print axioms at_gen
#print axioms at_generic_point
#print axioms at_target
end FrameLift
