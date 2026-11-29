import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.IsKitWithKitWith

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.LocM

namespace Provenance

variable {D : D7} {Lev : Type}

/-- The original coverage clause asks for triples, not equality of bundled spaces. -/
abbrev TripleIndex (D : D7) (Lev : Type) :=
  {x : ℕ × ℕ × Lev // ∃ w : Dat D Lev, w.Indef ∧ (w.N, w.j, w.κ) = x}

/-- Natural labels retain the exact row spaces; triples keep the index in Type. -/
abbrev Index (D : D7) (Lev : Type) := ℕ ⊕ TripleIndex D Lev

def safeRow (κ : Lev) (j : ℕ) : {w : Dat D Lev // w.Indef} :=
  if h : 1 ≤ j ∧ j < D.R.m then ⟨datW D κ j, datW_indef D κ h.1 h.2⟩
  else ⟨datW D κ 1, datW_indef D κ le_rfl (by have := D.R.two_le_m; omega)⟩

def datum (κ : Lev) : Index D Lev → Dat D Lev
  | .inl j => (safeRow κ j).val
  | .inr i => Classical.choose i.property

theorem datum_indef (κ : Lev) (i : Index D Lev) : (datum κ i).Indef := by
  cases i with
  | inl j => exact (safeRow κ j).property
  | inr i => exact (Classical.choose_spec i.property).1

def rowIndex (_κ : Lev) (j : ℕ) : Index D Lev := .inl j

theorem rowIndex_val (κ : Lev) {j : ℕ} (h1 : 1 ≤ j) (hm : j < D.R.m) :
    datum κ (rowIndex (D := D) κ j) = datW D κ j := by
  change (safeRow κ j).val = _
  rw [safeRow, dif_pos (show 1 ≤ j ∧ j < D.R.m from ⟨h1, hm⟩)]

theorem datum_covers (κ : Lev) (w : Dat D Lev) (hw : w.Indef) :
    ∃ i : Index D Lev, (datum κ i).N = w.N ∧ (datum κ i).j = w.j ∧ (datum κ i).κ = w.κ := by
  let i : TripleIndex D Lev := ⟨(w.N, w.j, w.κ), w, hw, rfl⟩
  have he := (Classical.choose_spec i.property).2
  exact ⟨Sum.inr i, congrArg Prod.fst he,
    congrArg (fun x : ℕ × ℕ × Lev => x.2.1) he,
    congrArg (fun x : ℕ × ℕ × Lev => x.2.2) he⟩

variable {Q : Par D} {geo : DV.Geo D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}

def family (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) : ModuliIntegralCharts.Prov D :=
  indefiniteDataFamily U (Index D Lev) (datum κ) (datum_indef κ)

/-- A local point matches the actual residue field and every integral degeneration lattice. -/
def Matches (G : In66 Q) (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat)
    (j p : ℕ) (η : (P.loc (dat j) p).Pt (P.loc (dat j) p).YY)
    (z : PointsOfFlagModel.Pt (G.Tw j p) .yy) : Prop :=
  (P.loc (dat j) p).fld η = PointsOfFlagModel.fld z ∧
    ∀ A : DatAt ((G.Tw j p).Y z.1) z.2.2.1,
      ∃ e : (P.loc (dat j) p).Ylat η ≃ₗ[𝓞 D.host.E] A.Ylat,
        ∀ a b, A.beta (e a) (e b) = (P.loc (dat j) p).be η a b

/-- Saturation is a concrete existence claim about flag points and integral lattices. -/
def Saturated (G : In66 Q) (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat) : Prop :=
  ∀ j, 1 ≤ j → j < D.R.m → ∀ la z, G.IsAlgPt j la z →
    ∃ η, Matches G P dat j (WeightAlgebra.resCh la) η z

abbrev Relation (G : In66 Q) (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat) :=
  ∀ j p, (P.loc (dat j) p).Pt (P.loc (dat j) p).YY →
    PointsOfFlagModel.Pt (G.Tw j p) .yy → Prop

def realize (G : In66 Q) (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat)
    (rel : Relation G P dat) : In66 Q := ⟨P, dat, G.Tw, rel⟩

/-- Eliminating the freely chosen relation leaves exactly the geometric existence problem. -/
theorem relation_exists_iff (G : In66 Q) (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat) :
    (∃ rel : Relation G P dat, (realize G P dat rel).PinPts ∧ (realize G P dat rel).PinLat) ↔
      Saturated G P dat := by
  constructor
  · rintro ⟨rel, hp, hl⟩ j h1 hm la z hz
    obtain ⟨η, hη⟩ := (hp j h1 hm la z hz).1
    exact ⟨η, (hp j h1 hm la z hz).2 η hη, hl j h1 hm la z hz η hη⟩
  · intro hs
    exact ⟨Matches G P dat, fun j h1 hm la z hz =>
      ⟨hs j h1 hm la z hz, fun _ hη => hη.1⟩,
      fun _ _ _ _ _ _ _ hη => hη.2⟩

/-- A single unmatched residue field obstructs every possible choice of relation. -/
theorem no_relation_of_field_obstruction (G : In66 Q) (P : ModuliIntegralCharts.Prov D)
    (dat : ℕ → P.Dat) {j : ℕ} (h1 : 1 ≤ j) (hm : j < D.R.m)
    (la : HeightOneSpectrum (𝓞 Q.c.F))
    (z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy) (hz : G.IsAlgPt j la z)
    (hne : ∀ η : (P.loc (dat j) (WeightAlgebra.resCh la)).Pt (P.loc (dat j) (WeightAlgebra.resCh la)).YY,
      (P.loc (dat j) (WeightAlgebra.resCh la)).fld η ≠ PointsOfFlagModel.fld z) :
    ¬ ∃ rel : Relation G P dat, (realize G P dat rel).PinPts ∧ (realize G P dat rel).PinLat := by
  intro h
  obtain ⟨η, hη⟩ := ((relation_exists_iff G P dat).1 h) j h1 hm la z hz
  exact hne η hη.1

def canonicalG (G : In66 Q) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) : In66 Q where
  P := family U κ
  dat := rowIndex κ
  Tw := G.Tw
  rel := Matches G (family U κ) (rowIndex κ)

theorem canonicalG_pinDat (G : In66 Q) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    (canonicalG G U κ).PinDat := by
  intro j h1 hm
  change (datum κ (rowIndex κ j)).N = D.R.r ∧ (datum κ (rowIndex κ j)).j = (D.R.sigW j).1
  rw [rowIndex_val κ h1 hm, datW_N, datW_j D κ h1 hm.le]
  exact ⟨rfl, rfl⟩

theorem canonicalG_pinLat (G : In66 Q) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    (canonicalG G U κ).PinLat := by
  intro j _ _ la z _ η h
  exact h.2

theorem canonicalG_pinPts_iff (G : In66 Q) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    (canonicalG G U κ).PinPts ↔ Saturated G (family U κ) (rowIndex κ) := by
  constructor
  · intro h j h1 hm la z hz
    exact (h j h1 hm la z hz).1
  · intro h j h1 hm la z hz
    exact ⟨h j h1 hm la z hz, fun _ hη => hη.1⟩

/-- Any relation satisfying the original point and lattice laws implies saturation. -/
theorem saturated_of_laws (G : In66 Q) (hp : G.PinPts) (hl : G.PinLat) :
    Saturated G G.P G.dat := by
  intro j h1 hm la z hz
  obtain ⟨η, hη⟩ := (hp j h1 hm la z hz).1
  exact ⟨η, (hp j h1 hm la z hz).2 η hη, hl j h1 hm la z hz η hη⟩

/-- Changing the geometric extension retains the exact prescribed arithmetic core. -/
def retop (T : Top D) (G : In66 T.Q) : Top D := {T with G := G}

theorem retop_core (T : Top D) (G : In66 T.Q) : (retop T G).toCore = T.toCore := rfl

def canonicalTop (T : Top D) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) : Top D :=
  retop T (canonicalG T.G U κ)

theorem canonicalTop_core (T : Top D) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    (canonicalTop T U κ).toCore = T.toCore := rfl

/-- All previous laws transfer except the precise geometric saturation requirement. -/
theorem canonicalLaws {T : Top D} (h : LawsP T) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev)
    (hs : Saturated T.G (family U κ) (rowIndex κ)) : LawsP (canonicalTop T U κ) where
  toLawsCore := h.toLawsCore
  allTest := h.allTest
  reg := h.reg
  datum_condition := canonicalG_pinDat T.G U κ
  tower := h.tower
  hasData_condition := h.hasData_condition
  points_condition := (canonicalG_pinPts_iff T.G U κ).2 hs
  lattice_condition := canonicalG_pinLat T.G U κ
  bc66 := h.bc66
  datIndep := h.datIndep
  nabPin := h.nabPin
  nabUniq := h.nabUniq
  thTot := h.thTot
  thCusp := h.thCusp
  thNe := h.thNe
  kPsi := h.kPsi

theorem canonicalLaws_iff {T : Top D} (h : LawsP T)
    (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    LawsP (canonicalTop T U κ) ↔ Saturated T.G (family U κ) (rowIndex κ) := by
  exact ⟨fun h' => (canonicalG_pinPts_iff T.G U κ).1 h'.points_condition,
    fun hs => canonicalLaws h U κ hs⟩

/-- The entire indexing and equality portion of the original FamOver.prov is automatic. -/
theorem canonical_prov (G : In66 Q) (U : ∀ w : Dat D Lev, ShimU D geo jC ng w) (κ : Lev) :
    ∃ (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I),
      (∀ w : Dat D Lev, w.Indef → ∃ i, (dat i).N = w.N ∧ (dat i).j = w.j ∧ (dat i).κ = w.κ) ∧
      (∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D κ j) ∧
      (canonicalG G U κ).P = indefiniteDataFamily U I dat hI ∧
      ∀ j, 1 ≤ j → j < D.R.m → HEq ((canonicalG G U κ).dat j) (iW j) := by
  exact ⟨Index D Lev, datum κ, datum_indef κ, rowIndex κ,
    datum_covers κ,
    fun _ h1 hm => rowIndex_val κ h1 hm, rfl, fun _ _ _ => HEq.rfl⟩

/-- Specialization gives the original local-comparison interface on the unchanged core. -/
theorem canonical_locTie {T : Top D} (h : LawsP T)
    {F : SrcFam (ambOf T.Q h.pins.1)} {L : CmList (ambOf T.Q h.pins.1)} {jC : JC D}
    (k : Kits F L (cxSt D.what₂.LL) jC ngTrue)
    (hs : Saturated T.G (family (shimOf (cutSt _) (resSt _) k) F.κg) (rowIndex F.κg)) :
    LocTie (canonicalLaws h (shimOf (cutSt _) (resSt _) k) F.κg hs) k := by
  intro j h1 hm p
  change HEq ((k.at (datum F.κg (rowIndex F.κg j))).pad.loc p)
    ((k.at (datW D F.κg j)).pad.loc p)
  rw [rowIndex_val F.κg h1 hm]

/-- Every original FamOver necessarily realizes all actual algebraic flag points in its kit pad. -/
theorem famOver_point_matching {Qc : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Qc T h c) {j : ℕ} (h1 : 1 ≤ j) (hm : j < D.R.m)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F))
    (z : PointsOfFlagModel.Pt (T.G.Tw j (WeightAlgebra.resCh la)) .yy) (hz : T.G.IsAlgPt j la z) :
    ∃ η : ((Φ.k.at (datW D Φ.F.κg j)).pad.loc (WeightAlgebra.resCh la)).Pt
        ((Φ.k.at (datW D Φ.F.κg j)).pad.loc (WeightAlgebra.resCh la)).YY,
      ((Φ.k.at (datW D Φ.F.κg j)).pad.loc (WeightAlgebra.resCh la)).fld η = PointsOfFlagModel.fld z ∧
      ∀ A : DatAt ((T.G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1,
        ∃ e : ((Φ.k.at (datW D Φ.F.κg j)).pad.loc (WeightAlgebra.resCh la)).Ylat η ≃ₗ[𝓞 D.host.E] A.Ylat,
          ∀ a b, A.beta (e a) (e b) = ((Φ.k.at (datW D Φ.F.κg j)).pad.loc (WeightAlgebra.resCh la)).be η a b := by
  obtain ⟨η, hη⟩ := (h.points_condition j h1 hm la z hz).1
  let η' := cast (Φ.locTie.pts j h1 hm (WeightAlgebra.resCh la)) η
  have he : HEq η η' := (cast_heq _ _).symm
  have hf := (Φ.locTie.samePt h1 hm he).1
  exact ⟨η', hf.symm.trans ((h.points_condition j h1 hm la z hz).2 η hη),
    fun A => Φ.locTie.lat h1 hm hz hη he A⟩

/-- This is exactly the local information required by PinPts and PinLat. -/
structure PointLatticeView (D : D7) (p : ℕ) where
  Pt : Type
  fld : Pt → ModuliIntegralCharts.CF p
  Ylat : Pt → Type
  ylAdd : ∀ y, AddCommGroup (Ylat y)
  ylMod : ∀ y, @Module (𝓞 D.host.E) (Ylat y) _ (ylAdd y).toAddCommMonoid
  be : ∀ y, Ylat y → Ylat y → ℝ

def localView {N j p : ℕ} (L : ModuliIntegralCharts.Loc D N j p) : PointLatticeView D p where
  Pt := L.Pt L.YY
  fld := L.fld
  Ylat := L.Ylat
  ylAdd := L.ylAdd
  ylMod := L.ylMod
  be := fun y a b => L.be y a b

open GlobalTheory.LocM in
/-- Stage-family freedom cannot change points, fields, lattices or their forms. -/
theorem stage_view_independent {A : Amb D} {N j p : ℕ} {S : Sig A N j} {κ : Lv A}
    (F F' : StFam S κ) (cts : Ats S κ) [Fact p.Prime] :
    localView ((locStOf F cts).loc p) = localView ((locStOf F' cts).loc p) := by
  rw [locStOf_loc, locStOf_loc]
  rfl

open GlobalTheory.LocM in
/-- Genuine kits inherit this fixed point-lattice geometry from their local choices. -/
theorem genuine_kit_view {st : StFams D} {A : Amb D} {N j : ℕ} {S : Sig A N j}
    {κ : Lv A} {s : FinalTheorems S κ} {L : CmList A} {jC : JC D}
    {k : KitT s L jC} {d : s.Comp → D.what₂.Tau → ℝ}
    (h : IsKitOf st A N j S κ s L jC k d) :
    ∃ cts : Ats S κ, cts.Over jC ∧ ∀ p (_hp : Fact p.Prime),
      localView (k.pad.loc p) = localView ((locStOf (st A N j S κ) cts).loc p) := by
  obtain ⟨x, P, cts, hj, hA, hh⟩ := h
  refine ⟨cts, hh.ats, fun p _ => ?_⟩
  rw [hh.pad]
  rfl

#print axioms canonical_prov
#print axioms canonical_locTie
#print axioms famOver_point_matching
#print axioms canonicalTop_core
#print axioms canonicalLaws
#print axioms canonicalLaws_iff
#print axioms saturated_of_laws
#print axioms stage_view_independent
#print axioms genuine_kit_view
#print axioms relation_exists_iff
#print axioms no_relation_of_field_obstruction

end Provenance
