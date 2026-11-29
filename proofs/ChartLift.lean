import FrameLift
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ChartExtensionHolds
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.MultiplicationLatticeSecond

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
namespace ChartLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {H : Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l}
  {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p}

/-- A target eigenframe gives an integral chart point over the identical complete field,
with precisely the prescribed generic map into the target toroidal model. -/
theorem of_frame (Z : Mdl Y i₀) (C : SCF p)
    (f : Z.i.c.F →+* ↥C.S)
    (q : Sp ↥C.S ⟶ (Xo Z.i.l).XF Z.i.c)
    (hq : q ≫ pullback.snd _ _ = spMap f)
    (alg : Z.i.c.V W →+* ↥(intO ↥C.S))
    (hcompat : (intO ↥C.S).subtype.comp alg = f.comp (Z.i.c.V W).subtype)
    (u : Vecs Dw (Y Z.i).t ↥C.S)
    (hu : IsFrame (Y Z.i).t f (q ≫ (Y Z.i).j) u) :
    ∃ y : PtAt Z C, y.gen ≫ Z.π = q ≫ (Y Z.i).j := by
  obtain ⟨w, ⟨hw, _⟩, _⟩ := Z.bij ↥C.S f q hq u hu
  have hr : Set.range w ⊆ Z.opn := by
    rintro _ ⟨a, rfl⟩
    exact ⟨q a, (congrArg (fun z => z a) hw).symm⟩
  have hs : w ≫ Z.s = spMap ((intO ↥C.S).subtype.comp alg) := by
    calc
      w ≫ Z.s = (w ≫ Z.π) ≫ (Y Z.i).s := by rw [Category.assoc, Z.π_s]
      _ = (q ≫ (Y Z.i).j) ≫ (Y Z.i).s := by rw [hw]
      _ = spMap (f.comp (Z.i.c.V W).subtype) := by
        rw [Category.assoc, Model.j_s, ← Category.assoc, hq]
        rw [← Spec.map_comp]
        rfl
      _ = _ := congrArg spMap hcompat.symm
  obtain ⟨y, hy⟩ := GlobalTheory.LocM.Cht.exists_ptAt_gen Z C w alg hr hs
  exact ⟨y, by rw [hy, hw]⟩

/-- Integral coefficient compatibility is sufficient: the target generic frame
exists by the original smooth generic geometry, without a supplied frame. -/
theorem exists_point (Z : Mdl Y i₀) (C : SCF p)
    (f : Z.i.c.F →+* ↥C.S)
    (q : Sp ↥C.S ⟶ (Xo Z.i.l).XF Z.i.c)
    (hq : q ≫ pullback.snd _ _ = spMap f)
    (alg : Z.i.c.V W →+* ↥(intO ↥C.S))
    (hcompat : (intO ↥C.S).subtype.comp alg = f.comp (Z.i.c.V W).subtype) :
    ∃ y : PtAt Z C, y.gen ≫ Z.π = q ≫ (Y Z.i).j := by
  obtain ⟨u, hu⟩ := FrameLift.at_generic_point (Y Z.i) f q hq
  exact of_frame Z C f q hq alg hcompat u hu

/-- The chart lift retains both the prescribed moduli point and its coefficient map. -/
theorem exists_point_over (Z : Mdl Y i₀) (C : SCF p)
    (f : Z.i.c.F →+* ↥C.S)
    (q : Sp ↥C.S ⟶ (Xo Z.i.l).XF Z.i.c)
    (hq : q ≫ pullback.snd _ _ = spMap f)
    (alg : Z.i.c.V W →+* ↥(intO ↥C.S))
    (hcompat : (intO ↥C.S).subtype.comp alg = f.comp (Z.i.c.V W).subtype) :
    ∃ y : PtAt Z C, y.P.y = q ∧ y.P.fK = f := by
  obtain ⟨y, hy⟩ := exists_point Z C f q hq alg hcompat
  have he : y.P.y ≫ (Y Z.i).j = q ≫ (Y Z.i).j := by
    calc
      y.P.y ≫ (Y Z.i).j = y.gen ≫ Z.π := by
        rw [PtAt.gen, Category.assoc, y.z_π, y.P.ext]
      _ = _ := hy
  have : IsPreimmersion (spMap (Z.i.c.V W).subtype) :=
    IsPreimmersion.of_isLocalization (R := Z.i.c.V W) (S := Z.i.c.F)
      (nonZeroDivisors _)
  have : Mono (Y Z.i).j := by
    have := (Y Z.i).jQ_open
    unfold Model.j
    infer_instance
  have hqy : y.P.y = q := (cancel_mono (Y Z.i).j).1 he
  have hf : spMap y.P.fK = spMap f := by
    rw [← y.P.y_over, hqy, hq]
  have hfk : y.P.fK = f := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hf)
  exact ⟨y, hqy, hfk⟩

#print axioms exists_point_over
#print axioms exists_point
#print axioms of_frame
end ChartLift
