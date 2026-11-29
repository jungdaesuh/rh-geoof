import LatticeSaturation

noncomputable section

open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM

namespace FormsPoints

abbrev canonTop {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (_t : ParTie T.Q h.pins.1 F)
    (G : LocalKits.FamilyData st F) : Formalism.L2.Pj.Top D :=
  Provenance.canonicalTop T (shimOf (cutSt _) (resSt _) G.k) F.κg

abbrev canonLaws {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (G : LocalKits.FamilyData st F) : LawsP (canonTop h t G) :=
  LatticeSaturation.canonical_laws h t G

abbrev canonLocTie {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (G : LocalKits.FamilyData st F) : LocTie (canonLaws h t G) G.k :=
  LatticeSaturation.canonical_locTie h t G

section

variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
  {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  (G : LocalKits.FamilyData st F)

abbrev pt (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) : Type :=
  (canonTop h t G).PtA j la

def pt66 (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la) :
    ((shimOf (cutSt _) (resSt _) G.k (datW D F.κg j)).pad.loc (WeightAlgebra.resCh la)).Pt
      ((shimOf (cutSt _) (resSt _) G.k (datW D F.κg j)).pad.loc (WeightAlgebra.resCh la)).YY :=
  if hj : 1 ≤ j ∧ j < D.R.m then
    cast ((canonLocTie h t G).pts j hj.1 hj.2 (WeightAlgebra.resCh la)) (imgV y)
  else
    Formalism.L2.Geo.ptOfEx ((G.k.at (datW D F.κg j)).pad.ex (WeightAlgebra.resCh la))

theorem pt66_heq {j : ℕ} (h1 : 1 ≤ j) (hm : j < D.R.m)
    (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la) :
    HEq (pt66 h t G j la y) (imgV y) := by
  unfold pt66
  rw [dif_pos ⟨h1, hm⟩]
  exact cast_heq _ _

def vAtC (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la)
    (w : WeightFamilies.Wt D j) (f : (recB (canonLaws h t G).toLawsCore).Cusp j w) : EReal :=
  vAtV y f.1

theorem vAtC_zero (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la)
    (w : WeightFamilies.Wt D j) :
    vAtC h t G j la y w 0 = ⊤ :=
  vAtV_zero y

theorem vAtC_ne_bot (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la)
    (w : WeightFamilies.Wt D j) (f : (recB (canonLaws h t G).toLawsCore).Cusp j w) :
    vAtC h t G j la y w f ≠ ⊥ :=
  vAtV_ne_bot y f.1

theorem vAtC_add (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la)
    (w : WeightFamilies.Wt D j) (f g : (recB (canonLaws h t G).toLawsCore).Cusp j w) :
    min (vAtC h t G j la y w f) (vAtC h t G j la y w g) ≤ vAtC h t G j la y w (f + g) :=
  vAtV_add y f.1 g.1

set_option synthInstance.maxHeartbeats 200000 in
theorem vAtC_smul (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F)) (y : pt h t G j la)
    (w : WeightFamilies.Wt D j) (a : (canonTop h t G).Q.c.F)
    (f : (recB (canonLaws h t G).toLawsCore).Cusp j w) (ha : a ≠ 0) :
    vAtC h t G j la y w (a • f) = (((vAdd la a : ℤ) : ℝ) : EReal) + vAtC h t G j la y w f :=
  vAtV_smul y a f.1 ha

theorem vAtC_mul_of_val (j : ℕ) (la : HeightOneSpectrum (𝓞 (canonTop h t G).Q.c.F))
    (y : pt h t G j la) (w w' : WeightFamilies.Wt D j)
    (f : (recB (canonLaws h t G).toLawsCore).Cusp j w)
    (g : (recB (canonLaws h t G).toLawsCore).Cusp j w')
    (fg : (recB (canonLaws h t G).toLawsCore).Cusp j (WeightAlgebra.wadd w w'))
    (hfg : fg.1 = f.1 * g.1) :
    vAtC h t G j la y (WeightAlgebra.wadd w w') fg =
      vAtC h t G j la y w f + vAtC h t G j la y w' g := by
  change vAtV y fg.1 = vAtV y f.1 + vAtV y g.1
  rw [hfg]
  exact vAtV_mul y f.1 g.1

theorem mem_mlat_iff (j : ℕ) (w : WeightFamilies.Wt D j)
    (f : (recB (canonLaws h t G).toLawsCore).Cusp j w) :
    (∀ la (y : pt h t G j la), 0 ≤ vAtC h t G j la y w f) ↔
      f ∈ (recB (canonLaws h t G).toLawsCore).Mlat j w := by
  by_cases hj : InR D j
  · exact (nonneg_iff_of_liesTotal
      ((canonTop h t G).G.liesTotal (canonLaws h t G).points_condition (canonLaws h t G).bc66 hj)
      f.1).symm
  · have hf0 : f = 0 := cutR_zero (canonTop h t G).C hj f
    subst hf0
    exact ⟨fun _ => Submodule.zero_mem _, fun _ la y => by rw [vAtC_zero]; exact le_top⟩

theorem mlat_eq (j : ℕ) (w : WeightFamilies.Wt D j) :
    ({ f : (recB (canonLaws h t G).toLawsCore).Cusp j w |
        ∀ la (y : pt h t G j la), 0 ≤ vAtC h t G j la y w f } :
      Set ((recB (canonLaws h t G).toLawsCore).Cusp j w)) =
    ((recB (canonLaws h t G).toLawsCore).Mlat j w :
      Set ((recB (canonLaws h t G).toLawsCore).Cusp j w)) :=
  Set.ext (mem_mlat_iff h t G j w)

def thAll (j : ℕ) (w : WeightFamilies.Wt D j) :
    Submodule (𝓞 (canonTop h t G).Q.c.F) ((recB (canonLaws h t G).toLawsCore).Cusp j w) :=
  spanIn (canonTop h t G).C j w ((canonTop h t G).th j w)

def shortTh (j : ℕ) (w : WeightFamilies.Wt D j) :
    Submodule (𝓞 (canonTop h t G).Q.c.F) ((recB (canonLaws h t G).toLawsCore).Cusp j w) :=
  spanIn (canonTop h t G).C j w ((canonTop h t G).sh j w)

theorem th_heq {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    HEq (thAll h t G j w) ((recPJ (canonLaws h t G) j hj).thAll w) ∧
      HEq (shortTh h t G j w) ((recPJ (canonLaws h t G) j hj).shortTh w) :=
  ⟨HEq.rfl, HEq.rfl⟩

end

#print axioms pt66_heq
#print axioms vAtC_zero
#print axioms vAtC_ne_bot
#print axioms vAtC_add
#print axioms vAtC_smul
#print axioms vAtC_mul_of_val
#print axioms mem_mlat_iff
#print axioms mlat_eq
#print axioms th_heq

end FormsPoints
