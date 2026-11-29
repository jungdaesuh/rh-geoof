import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.TiedColumnData

/-!
Constructive normalization of the discriminant field.  This supplies only the
vdd condition: it does not construct the genuine FamOver data required by IsGeoOf.
-/

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.TrueGeo GlobalTheory.LocM Formalism.L2.Pj

namespace ArithmeticCanonicalVdd

def withCanonicalVdd {D : D7} (X : DivX D) : DivX D :=
  { X with
    vdd := fun p _ => vDiff D.host.E p
    vdd_unram := fun p _ hu => by
      unfold vDiff
      rw [padicValNat.eq_zero_of_not_dvd hu]
      simp
    vdd_nonneg := fun _ _ => by unfold vDiff; positivity }

theorem withCanonicalVdd_vdd {D : D7} (X : DivX D) :
    (withCanonicalVdd X).vdd = fun p _ => vDiff D.host.E p := rfl

theorem withCanonicalVdd_keeps {D : D7} (X : DivX D) :
    GlobalTheory.GeoGraft.Keeps (withCanonicalVdd X) X :=
  ⟨withCanonicalVdd X, X.iMj, X.iMj_mem, rfl⟩

theorem withCanonicalVdd_geoTiedP {D : D7} (X : DivX D) (inK : X.Lev → ℕ → Prop)
    (h : GeoTiedP X inK) : GeoTiedP (withCanonicalVdd X) inK := by
  obtain ⟨F, ePl, eC, hT, hCx, hCusp, hIso, hLev⟩ := h
  exact ⟨F, ePl, eC,
    ⟨⟨hT.shv.lev, hT.shv.shv⟩,
     ⟨hT.pl.wt, hT.pl.jc, hT.pl.mp, hT.pl.md, hT.pl.curveM, hT.pl.degM,
      hT.pl.htMdl, hT.pl.htCurve⟩,
     ⟨hT.geo.yv, hT.geo.ybd, hT.geo.lw⟩, hT.lev_κg⟩,
    hCx, hCusp, hIso, hLev⟩

theorem withCanonicalVdd_reads_iff {D : D7} {Q : KitClass D} {T : Top D}
    {h : LawsP T} {c : ℕ} (Φ : FamOver Q T h c) (X₀ : DivX D)
    (iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X₀.MjH j).V →ₗ[D.what₂.LL]
      (GlobalTheory.TrueGeo.geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a)) :
    Φ.Reads (withCanonicalVdd X₀) iM ↔ Φ.Reads X₀ iM := Iff.rfl

theorem record_withCanonicalVdd {D : D7} {Q : KitClass D} {T : Top D}
    {h : LawsP T} {c : ℕ} (Φ : FamOver Q T h c) (X₀ : DivX D)
    (iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X₀.MjH j).V →ₗ[D.what₂.LL]
      (GlobalTheory.TrueGeo.geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a))
    (hiM : ∀ j a x, iM j a x ∈ (GlobalTheory.TrueGeo.geoTrue D.what₂.LL).H0
      ((Φ.fam.Uw j).alg.Yv a) ((Φ.fam.Uw j).alg.Lw a
        (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))) :
    GlobalTheory.VarietyModelRecord.record (withCanonicalVdd X₀) Φ.fam iM hiM Φ.dH =
      withCanonicalVdd (GlobalTheory.VarietyModelRecord.record X₀ Φ.fam iM hiM Φ.dH) := rfl

open Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting

def withCanonicalVdd_divT {B : Base} {f : GlobalTheory.Mem.Top.Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {nch : NChoice (w.D Z)}
    {n : NchT w Z Wt nch} {X : DivX (w.D Z)} (d : DivT n X) :
    DivT n (withCanonicalVdd X) where
  Qp := d.Qp
  chr := ⟨d.chr.Qp_iff, d.chr.eQPl, d.chr.qv_eq⟩
  loc := ⟨d.loc.1, ⟨d.loc.2.qv_eq, d.loc.2.deg1, d.loc.2.ram, d.loc.2.off_g,
    d.loc.2.nu_eq, d.loc.2.typeDim_eq, d.loc.2.ZQ_eq, d.loc.2.quotientLocalValueFirst_eq⟩⟩
  inK := d.inK
  geo := withCanonicalVdd_geoTiedP X d.inK d.geo

#print axioms withCanonicalVdd
#print axioms withCanonicalVdd_keeps
#print axioms withCanonicalVdd_geoTiedP
#print axioms withCanonicalVdd_reads_iff
#print axioms record_withCanonicalVdd
#print axioms withCanonicalVdd_divT

end ArithmeticCanonicalVdd
