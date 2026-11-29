import CoreBoundary
import EveryKey

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.LocM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace FullSections

variable {D : D7} {T : Core D} (h : LawsM T)
  {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- Every permitted normalization factor works on the original arithmetic rows. -/
theorem sections : CoreBoundary.Sections h t k := by
  apply CoreBoundary.sections_of_keys
  intro j hj
  have hdim := (GlobalTheory.ShFam.CmDim.cm_dim D (ambOf T.Q h.pins.1)).2.1
  exact EveryKey.preserves (by omega) (CoreInputs.arithmetic_inputs h t hj).1
    (CoreInputs.arithmetic_inputs h t hj).2.2.2.1 _

/-- The component tuple and coefficient field are those of the release spanning clause. -/
def Spans : Prop :=
  ∀ (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ (w : WeightFamilies.Wt D j)
    (s : ∀ i : (F.at (datW D F.κg j)).Comp, ((k.at (datW D F.κg j)).Φ.C i).Y.Fn),
    (∀ i, s i ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w)) ∧
      ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w))
      (s i) ((k.at (datW D F.κg j)).Φ.C i).Ybd) →
    s ∈ Submodule.span D.what₂.LL (Set.range fun (f : cutR T.C j w) i => CoreBoundary.raw h t k j w i f)

/-- The active-row raw tuple is the original normalized comparison tuple. -/
theorem raw_tuple {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    (fun (f : cutR T.C j w) i => CoreBoundary.raw h t k j w i f) =
    (fun (f : cutR T.C j w) i => CoreBoundary.compare h t k hj w i f) := by
  funext f i
  exact dif_pos hj

/-- A finite sum of the single-component tuples recovers the simultaneous section tuple. -/
theorem sum_single_mem {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (P : Submodule K (∀ i, V i)) (v : ∀ i, V i)
    (hv : ∀ i, Pi.single (M := V) i (v i) ∈ P) : v ∈ P := by
  have hs : (∑ i, Pi.single (M := V) i (v i)) ∈ P :=
    Submodule.sum_mem P (fun i _ => hv i)
  rwa [Finset.univ_sum_single] at hs

open Classical in
/-- Spanning on each component in the full tuple space suffices for the release clause. -/
theorem spans_of_single
    (single : ∀ (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j)
      (i : (F.at (datW D F.κg j)).Comp) (v : ((k.at (datW D F.κg j)).Φ.C i).Y.Fn),
      (v ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w)) ∧
        ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i (wtOfN (datW D F.κg j).N w))
        v ((k.at (datW D F.κg j)).Φ.C i).Ybd) →
      Pi.single (M := fun i => ((k.at (datW D F.κg j)).Φ.C i).Y.Fn) i v ∈
        Submodule.span D.what₂.LL (Set.range fun (f : cutR T.C j w) i => CoreBoundary.compare h t k hj w i f)) :
    Spans h t k := by
  classical
  intro j hj₁ hj₂ w s hs
  have hj : InR D j := ⟨hj₁, hj₂⟩
  rw [raw_tuple h t k hj w]
  exact sum_single_mem _ s fun i => single j hj w i (s i) (hs i)

#print axioms spans_of_single
#print axioms sections
#print axioms raw_tuple
#print axioms sum_single_mem
end FullSections
