import FormsAlgebra
import FormsPoints
import Realization

noncomputable section

open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ProjVar

namespace FormsPackage

private theorem geo_smul_heq {F : Type} [Field F] [NumberField F] [StarRing F]
    {C : CxSt F} {K : CutSt C} {R : ResSt C}
    {G : DV.Geo F} (hG : G = geoOf C K R)
    (Y : G.Var) (Y' : Var F) (hY : HEq Y Y')
    (a : F) (x : G.Fn Y) (x' : Y'.Fn) (hx : HEq x x') :
    HEq (a • x) (a • x') := by
  subst hG
  obtain rfl := eq_of_heq hY
  obtain rfl := eq_of_heq hx
  rfl

private theorem geo_span {F : Type} [Field F] [NumberField F] [StarRing F]
    {C : CxSt F} {K : CutSt C} {R : ResSt C}
    {G : DV.Geo F} (hG : G = geoOf C K R)
    {ι : Type} (Y : ι → G.Var) (Y' : ι → Var F) (hY : HEq Y Y')
    (S : Set (∀ i, G.Fn (Y i))) (S' : Set (∀ i, (Y' i).Fn)) (hS : HEq S S')
    (s : ∀ i, G.Fn (Y i)) (s' : ∀ i, (Y' i).Fn) (hs : HEq s s')
    (hmem : s' ∈ Submodule.span F S') :
    s ∈ Submodule.span F S := by
  subst hG
  obtain rfl := eq_of_heq hY
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hs
  exact hmem

private theorem geo_indep {F : Type} [Field F] [NumberField F] [StarRing F]
    {C : CxSt F} {K : CutSt C} {R : ResSt C}
    {G : DV.Geo F} (hG : G = geoOf C K R)
    {ι : Type} (Y : ι → G.Var) (Y' : ι → Var F) (hY : HEq Y Y')
    {n : ℕ} (v : Fin n → ∀ i, G.Fn (Y i)) (v' : Fin n → ∀ i, (Y' i).Fn) (hv : HEq v v')
    (hi : LinearIndependent F v') :
    LinearIndependent F v := by
  subst hG
  obtain rfl := eq_of_heq hY
  obtain rfl := eq_of_heq hv
  exact hi

section

variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
  {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  (G : LocalKits.FamilyData st F)

private def formsOverKR (K : CutSt (cxSt D.what₂.LL)) (R : ResSt (cxSt D.what₂.LL)) :
    FormsOver K R G.k where
  KO := (recB h.toLawsCore).KO
  fKO := (recB h.toLawsCore).fKO
  nfKO := (recB h.toLawsCore).nfKO
  eO := (recB h.toLawsCore).eO
  kL := FormsAlgebra.kL t
  kL_eO := FormsAlgebra.kL_eO h t
  Cusp := (recB h.toLawsCore).Cusp
  acgC := (recB h.toLawsCore).acgC
  modC := (recB h.toLawsCore).modC
  fdC := (recB h.toLawsCore).fdC
  modOC := (recB h.toLawsCore).modOC
  towC := (recB h.toLawsCore).towC
  cmp := fun j w c =>
    { toFun := FormsBridge.rawCmp h t G.k j w c
      map_add' := FormsAlgebra.rawCmp_add h t G.k j w c
      map_smul' := fun a f =>
        (FormsAlgebra.rawCmp_smul h t G.k j w c a f).trans
          (eq_of_heq (geo_smul_heq (G := geoOf (cxSt D.what₂.LL) K R) rfl
            ((shimOf K R G.k (datW D F.κg j)).alg.Yv c)
            ((G.k.at (datW D F.κg j)).Φ.C c).Y HEq.rfl
            (FormsAlgebra.kL t a) _ _ HEq.rfl)).symm }
  cmp_mem := FormsAlgebra.cmpMap_mem h t G.k
  cmp_cusp := FormsAlgebra.cmpMap_cusp h t G.k
  cmp_span := fun j hj₁ hj₂ w s hs =>
    geo_span (G := geoOf (cxSt D.what₂.LL) K R) rfl
      (fun c => (shimOf K R G.k (datW D F.κg j)).alg.Yv c)
      (fun c => ((G.k.at (datW D F.κg j)).Φ.C c).Y) HEq.rfl
      _ _ HEq.rfl s s HEq.rfl
      (FormsAlgebra.cmpMap_span h t G.k j hj₁ hj₂ w s hs)
  cmp_indep := fun j w _ v hv =>
    geo_indep (G := geoOf (cxSt D.what₂.LL) K R) rfl
      (fun c => (shimOf K R G.k (datW D F.κg j)).alg.Yv c)
      (fun c => ((G.k.at (datW D F.κg j)).Φ.C c).Y) HEq.rfl
      _ _ HEq.rfl
      (FormsAlgebra.cmpMap_indep h t G.k j w v hv)
  mulC := FormsAlgebra.mulC h
  cmp_mul := FormsAlgebra.cmpMap_mul h t G.k
  supN := (recB h.toLawsCore).supN
  supN_nonneg := (recB h.toLawsCore).supN_nonneg
  supN_eq_zero := (recB h.toLawsCore).supN_eq_zero
  supN_smul := (recB h.toLawsCore).supN_smul
  supN_add := (recB h.toLawsCore).supN_add
  l2NormAlt := (recB h.toLawsCore).l2NormAlt
  l2Norm_nonneg_bis := (recB h.toLawsCore).l2Norm_nonneg_bis
  l2Norm_eq_zero_iff := (recB h.toLawsCore).l2Norm_eq_zero_iff
  l2Norm_smul_alt := (recB h.toLawsCore).l2Norm_smul_alt
  l2Norm_add_le' := (recB h.toLawsCore).l2Norm_add_le'
  l2Norm_le_supNorm_alt := (recB h.toLawsCore).l2Norm_le_supNorm_alt
  Cu := (recB h.toLawsCore).Cu
  Xc := (recB h.toLawsCore).Xc
  Xc_lat := (recB h.toLawsCore).Xc_lat
  FJt := (recB h.toLawsCore).FJt
  acgF := (recB h.toLawsCore).acgF
  modF := (recB h.toLawsCore).modF
  sg := (recB h.toLawsCore).sg
  Pt := FormsPoints.pt h t G
  pt66 := FormsPoints.pt66 h t G
  vAtC := FormsPoints.vAtC h t G
  vAtC_zero := FormsPoints.vAtC_zero h t G
  vAtC_ne_bot := FormsPoints.vAtC_ne_bot h t G
  vAtC_add := FormsPoints.vAtC_add h t G
  vAtC_smul := FormsPoints.vAtC_smul h t G
  vAtC_mul := fun j la y w w' f g =>
    FormsPoints.vAtC_mul_of_val h t G j la y w w' f g
      (FormsAlgebra.mulC h j w w' f g)
      (FormsAlgebra.mulC_val h j w w' f g)
  thAll := FormsPoints.thAll h t G
  shortTh := FormsPoints.shortTh h t G

/-- Complete `FormsOver` package on the genuine kit family `G`, pairing the canonical
arithmetic cusp spaces, norms, test points, valuations, and theta lattices with the
key-normalized geometric section comparison. -/
def formsOver : FormsOver (cutSt _) (resSt _) G.k :=
  formsOverKR h t G (cutSt _) (resSt _)

/-- The derived integral-form lattice of `formsOver` coincides with `recB.Mlat` on every row. -/
theorem mlat_eq :
    (formsOver h t G).Mlat = (recB h.toLawsCore).Mlat := by
  funext j w
  exact Submodule.ext (FormsPoints.mem_mlat_iff h t G j w)

/-- `formsOver` satisfies every field of the release `FormsAre` contract on the canonical
provenance `Provenance.canonicalTop`, including test-point and form-valuation matching. -/
theorem formsAre :
    FormsAre (FormsPoints.canonLaws h t G) t (cutSt _) (resSt _) G.k (formsOver h t G) where
  base := by
    let B := recB h.toLawsCore
    change { B with Mlat := (formsOver h t G).Mlat } = B
    rw [mlat_eq h t G]
  kL := fun x x' hx => by
    obtain rfl := eq_of_heq hx
    exact FormsAlgebra.embLL_kL t x
  cmp := fun j hj w i f f' hf => by
    obtain rfl := eq_of_heq hf
    exact FormsAlgebra.cmpMap_in h t G.k hj w i f
  pts := fun j hj la la' hla => by
    obtain rfl := eq_of_heq hla
    refine ⟨Equiv.refl _, fun y hm => FormsPoints.pt66_heq h t G hj.1 hm la y,
      fun y w f f' hf => ?_⟩
    obtain rfl := eq_of_heq hf
    rfl
  th := fun _ hj w => FormsPoints.th_heq h t G hj w

end

/-- Combining `LatticeSaturation.saturated` and `formsAre` yields a genuine `Realization.HasFamily`
witness on the unchanged arithmetic core `T.toCore`. -/
theorem hasFamily {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (G : LocalKits.FamilyData st F) :
    Realization.HasFamily (IsKitOf st) T.toCore :=
  Realization.family_of_points_forms h t G (LatticeSaturation.saturated t G T.G h.tower)
    (formsOver h t G) (formsAre h t G)

#print axioms mlat_eq
#print axioms formsAre
#print axioms hasFamily

end FormsPackage
