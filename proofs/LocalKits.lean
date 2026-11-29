import ExactSelection
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NotMemPlaceholder
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.FiniteTwistingNotIsGenerator
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.AdmEx
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.NonemptyPolarizationDataStatement

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.L2.Pj Formalism.L2.Geo Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.LocM
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LocalKits

variable {D : D7}

theorem exists_pinned (D : D7) : ∃ jC : JC D, jC.Pinned := by
  let jC : JC D := fun p _ la => (GlobalTheory.WittFracPlace.exists_jcPin D p la).choose
  exact ⟨jC, fun p _ la => (GlobalTheory.WittFracPlace.exists_jcPin D p la).choose_spec⟩

/-- Existence for the substantive original kit class, not an arbitrary predicate. -/
theorem genuine_ex (st : StFams D) : KitClass.Ex (IsKitOf st) := by
  intro A N j S κ s L jC hj
  apply KitCheck.exists_mem st s L hj (Pad.admEx S κ)
  intro Φ x
  exact GlobalTheory.T.nonempty_polarization_data D A N j S κ s Φ (metsOf x Φ) (refMet x Φ)

theorem genuine_loc (st : StFams D) : KitClass.Loc (IsKitOf st) := by
  intro A N j S κ s L jC k d _ hm
  obtain ⟨x, P, cts, hj, hA, hm⟩ := hm
  refine ⟨st A N j S κ, cts, hm.ats, ?_⟩
  rw [hm.pad]
  rfl

/-- Precisely the kit and degree portion of FamOver, with ngTrue fixed. -/
structure FamilyData {A : Amb D} (st : StFams D) (F : SrcFam A) : Type 1 where
  L : CmList A
  jC : JC D
  pin : jC.Pinned
  k : Kits F L (cxSt D.what₂.LL) jC ngTrue
  d : ∀ N j hN hj κ, (F.src N j hN hj κ).Comp → D.what₂.Tau → ℝ
  mem : ∀ N j hN hj κ,
    IsKitOf st A N j (F.sig N j hN hj) κ (F.src N j hN hj κ) L jC
      (k N j hN hj κ) (d N j hN hj κ)

theorem familyData_nonempty {A : Amb D} (st : StFams D) (F : SrcFam A) :
    Nonempty (FamilyData st F) := by
  obtain ⟨L⟩ := AsmCheck.nonempty_cmList A
  obtain ⟨jC, hj⟩ := exists_pinned D
  have H := fun N j hN hj' κ => genuine_ex st A N j (F.sig N j hN hj') κ
    (F.src N j hN hj' κ) L jC hj
  choose k d hm using H
  exact ⟨⟨L, jC, hj, k, d, hm⟩⟩

/-- Membership records actual local systems over the pinned local embeddings. -/
theorem familyData_local {A : Amb D} {st : StFams D} {F : SrcFam A}
    (G : FamilyData st F) (N j : ℕ) (hN : 2 ≤ N) (hj : j ≤ N) (κ : Lv A) :
    ∃ (S : StFam (F.sig N j hN hj) κ) (cts : Ats (F.sig N j hN hj) κ),
      cts.Over G.jC ∧ LocSt.ofPkg (G.k N j hN hj κ).pad = locStOf S cts :=
  genuine_loc st _ _ _ _ _ _ _ _ _ _ G.pin (G.mem N j hN hj κ)

/-- The degree field is constrained by genuine membership; it cannot be shifted freely. -/
theorem familyData_not_add_one {A : Amb D} {st : StFams D} {F : SrcFam A}
    (G : FamilyData st F) (N j : ℕ) (hN : 2 ≤ N) (hj : j ≤ N) (κ : Lv A) (τ : D.what₂.Tau) :
    ¬ IsKitOf st A N j (F.sig N j hN hj) κ (F.src N j hN hj κ) G.L G.jC
      (G.k N j hN hj κ) (G.d N j hN hj κ + 1) :=
  KitCheck.not_mem_add_one (G.mem N j hN hj κ) τ

/-- The production choice supplies a real matching family and all its genuine kits. -/
theorem selected_row {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (hv : CompatibleBase.ContainsValues B) (t : RowsT K w Z Wt p0) (st : StFams (w.D Z)) :
    ∃ F : SrcFam (ambOf t.r.z.core.Q t.r.z.geo.fw.laws.pins.1),
      ParTie t.r.z.core.Q t.r.z.geo.fw.laws.pins.1 F ∧ Nonempty (FamilyData st F) := by
  obtain ⟨F, hf⟩ := ExactSelection.selected_rows hv t
  exact ⟨F, hf, familyData_nonempty st F⟩

/-- No extra local-system existence premise is needed at the selected row. -/
theorem selected_row_closed {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (hv : CompatibleBase.ContainsValues B) (t : RowsT K w Z Wt p0) :
    ∃ (F : SrcFam (ambOf t.r.z.core.Q t.r.z.geo.fw.laws.pins.1)) (st : StFams (w.D Z)),
      ParTie t.r.z.core.Q t.r.z.geo.fw.laws.pins.1 F ∧ Nonempty (FamilyData st F) := by
  obtain ⟨st⟩ := KitCheck.nonempty_stFams (w.D Z)
  obtain ⟨F, hf, hk⟩ := selected_row hv t st
  exact ⟨F, st, hf, hk⟩

#print axioms exists_pinned
#print axioms genuine_ex
#print axioms genuine_loc
#print axioms familyData_nonempty
#print axioms familyData_local
#print axioms familyData_not_add_one
#print axioms selected_row
#print axioms selected_row_closed
end LocalKits
