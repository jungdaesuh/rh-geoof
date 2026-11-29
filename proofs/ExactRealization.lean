import FullGeometry
import CoreObstruction

noncomputable section
namespace GenuineRowSections
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.GeoGraft

/-- Only the arithmetic row spaces and their embeddings are used by Reads. -/
private theorem transfer_readings {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T}
    {c : ℕ} (Φ : FamOver Q T h c) {B X : DivX D}
    (e : B.MjH = X.MjH) (f : HEq B.jM X.jM) (hr : ∃ iM, Φ.Reads B iM) :
    ∃ iM, Φ.Reads X iM := by
  cases B
  cases X
  dsimp only at e f
  cases e
  cases f
  exact hr

/-- A characterization for fixed original arithmetic rows, with the package
predicate and the core fixed on both sides. -/
theorem geoOver_iff_realization {D : D7} (Q : ∀ D : D7, KitClass D)
    (J : Core D) (X : DivX D) :
    GeoOver (GlobalTheory.Mem.Top.Bl.geoOf Q D J) X ↔
      ∃ (c : ℕ) (T : Top D) (h : LawsP T) (Φ : FamOver (Q D) T h c),
        T.toCore = J ∧ ∃ iM, Φ.Reads X iM := by
  constructor
  · rintro ⟨Y, _, kept, _, ⟨c, _, T, h, Φ, B, iM, hiM, hJ, eY, hr, _⟩, _⟩
    obtain ⟨e, f⟩ := kept.mjH
    subst Y
    exact ⟨c, T, h, Φ, hJ, transfer_readings Φ (B := B) (X := X) e f ⟨iM, hr⟩⟩
  · rintro ⟨c, T, h, Φ, rfl, iM, hr⟩
    exact geoOver_of_reads Φ X iM (OriginalCoreObstruction.famOver_positive_exponent Φ) hr

#print axioms geoOver_iff_realization
end GenuineRowSections
