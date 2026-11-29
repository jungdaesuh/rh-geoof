import CanonicalWeber
import CurveWeber
import SelectedFields
import Development.AbelianVarietyTheory.Proofs.HeightProofs.ExistsBaseOfRich
import Development.AutomorphicSpectrum.Proofs.GlobalProofs.DiagonalMulMemCongruenceSubgroup

noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.Inhab Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
open GlobalTheory.FieldSize GlobalTheory.Mem.Fld
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace CompatibleBase

def level (P : Pre) : ℕ := Nat.lcm (P.host.g 0 * P.host.g 1) 15
theorem level_pos (P : Pre) : 0 < level P :=
  Nat.lcm_pos (Nat.mul_pos (P.host.g_prime 0).pos (P.host.g_prime 1).pos) (by decide)

def values (P : Pre) : Finset ℂ :=
  CanonicalWeber.values P.host.d (level P) P.host.hyp.2.1.pos (level_pos P)

theorem values_algebraic (P : Pre) : ∀ z ∈ values P, IsAlgebraic ℚ z :=
  fun z h => ((CanonicalWeber.mem_values _ _ z).1 h).2

def ContainsValues (B : Base) : Prop := ∀ z ∈ values B.toPre, z ∈ B.LLC

variable {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B} {w : ColW B f Tw}
  {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}

theorem rows_iff (t : RowsT K w Z Wt p0) :
    (∃ F : SrcFam (ambOf t.r.z.core.Q t.r.z.geo.fw.laws.pins.1),
      ParTie t.r.z.core.Q t.r.z.geo.fw.laws.pins.1 F) ↔ ContainsValues B := by
  apply (FirstRowCriterion.matched_iff_curve t).trans
  apply (CanonicalWeber.curve_iff t.r.z.core.Q.H _ _ (level_pos B.toPre) (CurveWeber.actual_root_mem t)).trans
  have hd : t.r.z.core.Q.H.d = B.host.d := t.r.z.geo.fw.laws.pins.1.1
  have hv : CanonicalWeber.values t.r.z.core.Q.H.d (level B.toPre) t.r.z.core.Q.H.d_prime.pos (level_pos B.toPre)
        = values B.toPre := by unfold values; simp only [hd]
  constructor
  · intro h z hz
    exact h ((CanonicalWeber.mem_all_values _ _ _).1 (hv.symm ▸ hz))
  · intro h z hz
    exact h z (hv ▸ (CanonicalWeber.mem_all_values _ _ _).2 hz)

/-- At the original base choice the input field F and both supplied finite sets are preserved.
    The resulting single LL works for every later row supported on this B. -/
theorem exists_base_of_rich_values
    (P : Pre) (F : IntermediateField ℚ ℂ) (hfd : FiniteDimensional ℚ F) (hR : Rich P F)
    (S₁ S₂ : Finset ℂ) (h₁ : ∀ z ∈ S₁, IsAlgebraic ℚ z) (h₂ : ∀ z ∈ S₂, IsAlgebraic ℚ z) :
    ∃ B : Base, B.toPre = P ∧ (∀ z, z ∈ F ↔ ∃ x ∈ B.Ks, B.embLL x = z) ∧
      (∀ z ∈ S₁, ∃ x ∈ B.LL0, B.embLL x = z) ∧ (∀ z ∈ S₂, ∃ x : B.LL, B.embLL x = z) ∧
      ContainsValues B := by
  obtain ⟨B, e, hK, hS, hU⟩ := exists_base_of_rich P F hfd hR S₁ (S₂ ∪ values P)
    h₁ (fun z hz => (Finset.mem_union.1 hz).elim (h₂ z) (values_algebraic P z))
  exact ⟨B, e, hK, hS, fun z hz => hU z (Finset.mem_union_left _ hz), fun z hz =>
    hU z (Finset.mem_union_right _ (e ▸ hz))⟩

theorem original_ray : GlobalTheory.NT.RayField :=
  GlobalTheory.Published.GlobalArtinReciprocity.rayClassFieldSt
    GlobalTheory.CompanionTheory.Hypotheses₂.globalArtinReciprocity

/-- The independent original FieldsOK constructor can likewise retain all its given data. -/
theorem exists_base_fieldsOK_values (P : Pre) (D : FieldDat P) (C : Chars P) (c M : ℕ)
    (S₁ S₂ : Finset ℂ) (h₁ : ∀ z ∈ S₁, IsAlgebraic ℚ z) (h₂ : ∀ z ∈ S₂, IsAlgebraic ℚ z) :
    ∃ (B : Base) (h : B.toPre = P), B.FieldsOK (h ▸ D) (h ▸ C) c M ∧ B.KsC = D.Om ∧
      (∀ z ∈ S₁, z ∈ B.fixedCoefficientFieldInComplex) ∧ (∀ z ∈ S₂, z ∈ B.LLC) ∧ ContainsValues B := by
  obtain ⟨B, e, ho, hK, hS, hU⟩ := GlobalTheory.Mem.FieldsEx.exists_base_fieldsOK original_ray P D C c M
    S₁ (S₂ ∪ values P) h₁ (fun z hz => (Finset.mem_union.1 hz).elim (h₂ z) (values_algebraic P z))
  exact ⟨B, e, ho, hK, hS, fun z hz => hU z (Finset.mem_union_left _ hz), fun z hz =>
    hU z (Finset.mem_union_right _ (e ▸ hz))⟩

#print axioms rows_iff
#print axioms exists_base_of_rich_values
#print axioms original_ray
#print axioms exists_base_fieldsOK_values
end CompatibleBase
