import SectionMaps
import ExactRealization
import LocalKits
import Provenance

noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open Formalism.L2.Host GlobalTheory.TrueGeo GlobalTheory.GeoGraft GlobalTheory.ShFam
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.GroupRetwisting
attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace Realization

/-- Existence on the specified arithmetic core, independent of the divisor. -/
def HasFamily {D : D7} (q : KitClass D) (J : Core D) : Prop :=
  ∃ (c : ℕ) (U : Formalism.L2.Pj.Top D) (h : LawsP U), U.toCore = J ∧ Nonempty (FamOver q U h c)

theorem rows_iff {K : Ctx} {B : Base} {f : Fr B.toPre} {Tw : TwDat B}
    {w : ColW B f Tw} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) (rx : RXs t) (q : ∀ D : D7, KitClass D) (X : DivX (w.D Z)) :
    GeoOver (geoOf q (w.D Z) t.r.z.core.toCore) X ↔
      HasFamily (q _) t.r.z.core.toCore := by
  refine (GenuineRowSections.geoOver_iff_realization q t.r.z.core.toCore X).trans ?_
  constructor
  · rintro ⟨c, U, h, Φ, he, _⟩
    exact ⟨c, U, h, he, ⟨Φ⟩⟩
  · rintro ⟨c, U, h, he, ⟨Φ⟩⟩
    obtain ⟨iM, _, hr⟩ := SectionMaps.actual_reads t rx Φ he.symm X
    exact ⟨c, U, h, Φ, he, iM, hr⟩

theorem selected_iff {hL : GlobalTheory.Published.LocalLanglandsGL}
    {N : NExt hL} {Γ : GeoP} {p : Prm hL} (hp : p = prmR N SExt.none Γ)
    {K : Ctx} (a : WPt p.s K) (q : ∀ D : D7, KitClass D) (X : DivX (a.w.D a.Z)) :
    GeoOver (geoOf q (a.w.D a.Z) a.x.what₂.r.z.core.toCore) X ↔
      HasFamily (q _) a.x.what₂.r.z.core.toCore := by
  obtain ⟨rx⟩ := R3.SelectionPairing.rx_at hp a
  exact rows_iff a.x.what₂ rx q X

/-- Assemble the genuine original family once the local points and the global forms
are identified on the canonical geometry. Every other field is supplied by the construction. -/
theorem family_of_points_forms {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)
    {st : StFams D} {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (G : LocalKits.FamilyData st F)
    (points : Provenance.Saturated T.G (Provenance.family (shimOf (cutSt _) (resSt _) G.k) F.κg)
      (Provenance.rowIndex F.κg))
    (P : FormsOver (cutSt _) (resSt _) G.k)
    (forms : FormsAre (Provenance.canonicalLaws h _ _ points) t (cutSt _) (resSt _) G.k P) :
    HasFamily (IsKitOf st) T.toCore := by
  obtain ⟨c, _, hc⟩ := F.κs_A
  refine ⟨c, _, Provenance.canonicalLaws h _ _ points, rfl,
    ⟨{ F := F, t := t, exp := hc, L := G.L, jC := G.jC, pin := G.pin, k := G.k,
       d := G.d, mem := G.mem, hg := AsmCheck.primes_first F, P := P, forms := forms,
       prov := Provenance.canonical_prov T.G _ _ }⟩⟩

#print axioms rows_iff
#print axioms selected_iff
#print axioms family_of_points_forms
end Realization
