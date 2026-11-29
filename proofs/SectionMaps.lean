import FirstRowComparison
import ScalarSections
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.PeriodFactorisationScalarReferenceTupleEqOne

noncomputable section
namespace SectionMaps

open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}

/-- The unchanged single-row body of the original FamOver.Reads predicate. -/
def RowReads (Φ : FamOver Q T h c) (X : DivX D) (j : ℕ)
    (iM : ∀ a : (Φ.fam.Uw j).Comp, (X.MjH j).V →ₗ[D.what₂.LL]
      (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a)) : Prop :=
  (∀ x, (∀ a, iM a x = 0) → x = 0) ∧
    ∃ (w : WeightFamilies.Wt D j) (s : Submodule Φ.P.KO (Φ.P.Cusp j w))
      (φ : s →ₛₗ[Φ.P.sig0] D.what₂.Mj j),
      w.n = D.R.nV ∧ wtOf w = DV.kapW D j ∧ Submodule.span ℂ (Set.range φ) = ⊤ ∧
      (D.what₂.MjLat j).carrier ⊆ Set.range φ ∧
      (∀ x : s, (x : Φ.P.Cusp j w) ∈ Φ.P.Mlat j w ↔ φ x ∈ (D.what₂.MjLat j).carrier) ∧
      (∃ vol : ℝ, ∀ x : s, ‖φ x‖ = Real.sqrt (vol * dimKap D j) * Φ.P.l2NormAlt j w Φ.P.sig0 x) ∧
      ∀ (f : s) x, X.jM j x = φ f → ∀ a, iM a x = Φ.P.cmp j w a f

theorem reads_iff_rows (Φ : FamOver Q T h c) (X : DivX D)
    (iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[D.what₂.LL]
      (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a)) :
    Φ.Reads X iM ↔ ∀ j, 1 ≤ j → j ≤ D.R.m → RowReads Φ X j (iM j) := Iff.rfl

/-- All components of the genuine package's comparison, kept together. -/
def cmp (Φ : FamOver Q T h c) (j : ℕ) (w : WeightFamilies.Wt D j) :
    Φ.P.Cusp j w →ₛₗ[Φ.P.kL]
      (∀ a : (Φ.fam.Uw j).Comp, (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a)) where
  toFun f a := Φ.P.cmp j w a f
  map_add' f g := funext fun a => map_add (Φ.P.cmp j w a) f g
  map_smul' z f := funext fun a => map_smulₛₗ (Φ.P.cmp j w a) z f

/-- Joint comparison preserves independence over the larger original coefficient field. -/
theorem cmp_independent (Φ : FamOver Q T h c) (j : ℕ) (w : WeightFamilies.Wt D j)
    {n : ℕ} (v : Fin n → Φ.P.Cusp j w) (hv : LinearIndependent Φ.P.KO v) :
    LinearIndependent D.what₂.LL (cmp Φ j w ∘ v) :=
  Φ.P.cmp_indep j w v hv

/-- A genuine package already makes componentwise comparison jointly injective. -/
theorem cmp_injective (Φ : FamOver Q T h c) (j : ℕ) (w : WeightFamilies.Wt D j) :
    Function.Injective (cmp Φ j w) :=
  OriginalFirstRowMap.injective_of_independent _ (cmp_independent Φ j w)

/-- Restricting to the saturation subspace keeps the same independence property. -/
theorem cmp_subspace_independent (Φ : FamOver Q T h c) (j : ℕ)
    (w : WeightFamilies.Wt D j) (s : Submodule Φ.P.KO (Φ.P.Cusp j w))
    {n : ℕ} (v : Fin n → s) (hv : LinearIndependent Φ.P.KO v) :
    LinearIndependent D.what₂.LL
      ((cmp Φ j w).comp s.subtype ∘ v) := by
  apply cmp_independent Φ j w
  exact hv.map' s.subtype (LinearMap.ker_eq_bot.mpr s.injective_subtype)

/-- Every original row is spanned over its own field by preimages of MjLat generators.
This is the original jM_mem_rng argument, with no geometric realization assumption. -/
theorem row_spanned_by_lattice {D : D7} (X : DivX D) {j : ℕ}
    (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m) (S : Submodule D.what₂.LL (X.MjH j).V)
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

/-- Saturation's lattice coverage supplies the entire scalar-extension domain:
the vectors shared by the original row and the cusp subspace span the row over LL. -/
theorem shared_vectors_span (Φ : FamOver Q T h c) (X : DivX D) {j : ℕ}
    (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m) (w : WeightFamilies.Wt D j)
    (s : Submodule Φ.P.KO (Φ.P.Cusp j w))
    (φ : s →ₛₗ[Φ.P.sig0] D.what₂.Mj j)
    (hlat : (D.what₂.MjLat j).carrier ⊆ Set.range φ) :
    Submodule.span D.what₂.LL {x : (X.MjH j).V | ∃ f : s, X.jM j x = φ f} = ⊤ := by
  apply top_unique
  intro x _
  apply row_spanned_by_lattice X h₁ h₂ _ _ x
  intro y hy
  obtain ⟨f, hf⟩ := hlat hy
  exact Submodule.subset_span ⟨f, hf.symm⟩

/-- Exact agreement on the saturated lattice forces the sections of the entire row
to be sections of the original prescribed line bundle. -/
theorem section_mem_of_agree (Φ : FamOver Q T h c) (X : DivX D) {j : ℕ}
    (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m) (w : WeightFamilies.Wt D j)
    (hw : wtOf w = DV.kapW D j) (s : Submodule Φ.P.KO (Φ.P.Cusp j w))
    (φ : s →ₛₗ[Φ.P.sig0] D.what₂.Mj j)
    (hlat : (D.what₂.MjLat j).carrier ⊆ Set.range φ)
    (iM : ∀ a : (Φ.fam.Uw j).Comp, (X.MjH j).V →ₗ[D.what₂.LL]
      (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a))
    (hagree : ∀ (f : s) x, X.jM j x = φ f → ∀ a, iM a x = Φ.P.cmp j w a f)
    (a : (Φ.fam.Uw j).Comp) (x : (X.MjH j).V) :
    iM a x ∈ (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
      ((Φ.fam.Uw j).alg.Lw a
        (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i))) := by
  apply row_spanned_by_lattice X h₁ h₂
    (((geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
      ((Φ.fam.Uw j).alg.Lw a
        (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))).comap (iM a)) _ x
  intro y hy
  obtain ⟨f, hf⟩ := hlat hy
  change iM a y ∈ (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
    ((Φ.fam.Uw j).alg.Lw a
      (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))
  rw [hagree f y hf.symm a, ← hw]
  exact Φ.P.cmp_mem j w a f

/-- A saturated genuine package supplies compatible jointly injective section maps
on the original divisor row. The maps, including exact agreement, are constructed. -/
theorem row_sections_of_mjSat (Φ : FamOver Q T h c) (X : DivX D) {j : ℕ}
    (h₁ : 1 ≤ j) (h₂ : j ≤ D.R.m) {vol : ℝ} (hsat : Φ.P.MjSat j vol) :
    ∃ iM : ∀ a : (Φ.fam.Uw j).Comp, (X.MjH j).V →ₗ[D.what₂.LL]
        (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a),
      (∀ a x, iM a x ∈ (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
        ((Φ.fam.Uw j).alg.Lw a
          (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))) ∧
      RowReads Φ X j iM := by
  obtain ⟨w, hn, hw, s, φ, hφ, hspan, hlat, hint, hnorm⟩ := hsat
  obtain ⟨i, hi, hcomp⟩ := ScalarSections.exists_injective_lift Φ.P.kL D.what₂.embLL
    φ ((cmp Φ j w).comp s.subtype) (X.jM j)
    (fun n v hv => hφ v hv) (fun n v hv => cmp_subspace_independent Φ j w s v hv)
    (Idx.jM_inj X j) (shared_vectors_span Φ X h₁ h₂ w s φ hlat)
  let iM (a : (Φ.fam.Uw j).Comp) := (LinearMap.proj a).comp i
  have hagree : ∀ (f : s) x, X.jM j x = φ f → ∀ a, iM a x = Φ.P.cmp j w a f := by
    intro f x hx a
    exact congrFun (hcomp f x hx) a
  refine ⟨iM, section_mem_of_agree Φ X h₁ h₂ w hw s φ hlat iM hagree, ?_⟩
  refine ⟨?_, w, s, φ, hn, hw, hspan, hlat, hint, ⟨vol, hnorm⟩, hagree⟩
  intro x hx
  apply hi
  have he : i x = 0 := funext hx
  simpa using he

/-- Every valid saturated row provides all the original Reads clauses and all H0
section memberships; outside the valid row range the constructed maps are zero. -/
theorem reads_of_mjSat_all (Φ : FamOver Q T h c) (X : DivX D)
    (hsat : ∀ j, 1 ≤ j → j ≤ D.R.m → ∃ vol, Φ.P.MjSat j vol) :
    ∃ iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[D.what₂.LL]
        (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a),
      (∀ j a x, iM j a x ∈ (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
        ((Φ.fam.Uw j).alg.Lw a
          (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))) ∧
      Φ.Reads X iM := by
  classical
  have hex (j : ℕ) : ∃ iM : ∀ a : (Φ.fam.Uw j).Comp,
      (X.MjH j).V →ₗ[D.what₂.LL] (geoTrue D.what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a),
      (∀ a x, iM a x ∈ (geoTrue D.what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
        ((Φ.fam.Uw j).alg.Lw a
          (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D Φ.fam.κg j) i)))) ∧
      (1 ≤ j → j ≤ D.R.m → RowReads Φ X j iM) := by
    by_cases hj : 1 ≤ j ∧ j ≤ D.R.m
    · obtain ⟨vol, hm⟩ := hsat j hj.1 hj.2
      obtain ⟨iM, hmem, hread⟩ := row_sections_of_mjSat Φ X hj.1 hj.2 hm
      exact ⟨iM, hmem, fun _ _ => hread⟩
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro a x
        exact Submodule.zero_mem _
      · intro h₁ h₂
        exact False.elim (hj ⟨h₁, h₂⟩)
  choose iM hmem hread using hex
  exact ⟨iM, hmem, (reads_iff_rows Φ X iM).2 hread⟩

section ActualRows

open GlobalTheory.RealGeo Formalism.L2.Host
open GlobalTheory.Mem.Top GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl

/-- The earlier exact arithmetic comparison supplies saturation at every valid row,
for any genuine geometric family on that same prescribed original core. -/
theorem actual_mjSat_all {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) (rx : RXs t)
    {q : KitClass (w.D Z)} {U : Formalism.L2.Pj.Top (w.D Z)} {hU : LawsP U} {c : ℕ}
    (Φ : FamOver q U hU c) (e : t.r.z.core.toCore = U.toCore) :
    ∀ j, 1 ≤ j → j ≤ (w.D Z).R.m → ∃ vol, Φ.P.MjSat j vol := by
  intro j h₁ h₂
  let i : Fin (w.D Z).R.m := ⟨j - 1, by omega⟩
  have hi : (i : ℕ) + 1 = j := by dsimp [i]; omega
  refine ⟨volRec t.r.z.R.toRealDat t.r.z.F.lv2 i, ?_⟩
  simpa only [hi] using FirstRowComparison.saturation_on_same_core t rx Φ e i

/-- On the unchanged original arithmetic core, genuine FamOver supplies full Reads
for any supplied original divisor. No section agreement or injectivity is assumed. -/
theorem actual_reads {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) (rx : RXs t)
    {q : KitClass (w.D Z)} {U : Formalism.L2.Pj.Top (w.D Z)} {hU : LawsP U} {c : ℕ}
    (Φ : FamOver q U hU c) (e : t.r.z.core.toCore = U.toCore) (X : DivX (w.D Z)) :
    ∃ iM : ∀ j (a : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[(w.D Z).what₂.LL]
        (geoTrue (w.D Z).what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv a),
      (∀ j a x, iM j a x ∈ (geoTrue (w.D Z).what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv a)
        ((Φ.fam.Uw j).alg.Lw a
          (fun τ i => DV.kapW (w.D Z) j τ (Fin.cast (datW_N (w.D Z) Φ.fam.κg j) i)))) ∧
      Φ.Reads X iM :=
  reads_of_mjSat_all Φ X (actual_mjSat_all t rx Φ e)

/-- The actual selected production branch supplies RXs, so the same full Reads
construction works on its prescribed core and any original divisor. -/
theorem selected_reads {hL : GlobalTheory.Published.LocalLanglandsGL}
    {N : NExt hL} {Γ : GeoP} {p : Prm hL} (hp : p = prmR N SExt.none Γ)
    {K : Ctx} (a : WPt p.s K) {q : KitClass (a.w.D a.Z)}
    {U : Formalism.L2.Pj.Top (a.w.D a.Z)} {hU : LawsP U} {c : ℕ}
    (Φ : FamOver q U hU c) (e : a.x.what₂.r.z.core.toCore = U.toCore)
    (X : DivX (a.w.D a.Z)) :
    ∃ iM : ∀ j (b : (Φ.fam.Uw j).Comp), (X.MjH j).V →ₗ[(a.w.D a.Z).what₂.LL]
        (geoTrue (a.w.D a.Z).what₂.LL).Fn ((Φ.fam.Uw j).alg.Yv b),
      (∀ j b x, iM j b x ∈ (geoTrue (a.w.D a.Z).what₂.LL).H0 ((Φ.fam.Uw j).alg.Yv b)
        ((Φ.fam.Uw j).alg.Lw b
          (fun τ i => DV.kapW (a.w.D a.Z) j τ (Fin.cast (datW_N (a.w.D a.Z) Φ.fam.κg j) i)))) ∧
      Φ.Reads X iM := by
  obtain ⟨rx⟩ := R3.SelectionPairing.rx_at hp a
  exact actual_reads a.x.what₂ rx Φ e X

end ActualRows

#print axioms cmp_injective
#print axioms cmp_subspace_independent
#print axioms row_spanned_by_lattice
#print axioms shared_vectors_span
#print axioms section_mem_of_agree
#print axioms actual_mjSat_all
#print axioms row_sections_of_mjSat
#print axioms reads_of_mjSat_all
#print axioms actual_reads
#print axioms selected_reads

end SectionMaps
