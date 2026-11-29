import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.EmbeddingCompatHeq

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.TrueGeo

namespace FormsBridge

variable {D : D7} {T : Top D} (h : LawsP T)

/-- Original arithmetic cusp spaces vanish outside the valid row range. -/
theorem cusp_out {j : ℕ} (hj : ¬ InR D j) (w : WeightFamilies.Wt D j)
    (f : (recB h.toLawsCore).Cusp j w) : f = 0 :=
  cutR_zero T.C hj f

theorem cusp_zero_row (w : WeightFamilies.Wt D 0)
    (f : (recB h.toLawsCore).Cusp 0 w) : f = 0 :=
  cusp_out h (by simp [InR]) w f

theorem weight_even {j : ℕ} (w : WeightFamilies.Wt D j) : Even w.n := w.n_even

theorem trRul_add {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {m m' : MD H}
    (e : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    (f g : Rul m.2.2 c) :
    trRul e hle (f + g) = trRul e hle f + trRul e hle g := by
  cases e
  funext p y
  let : Algebra c.F p.R := GlobalTheory.FieldBC.resAlg hle p.R
  exact evalAt_add _ _ f g _

variable {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL}
  (K : CutSt C) (R : ResSt C)
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)

/-- A raw comparison exists on every row, extended by zero outside the arithmetic range.
    This claims no section membership, spanning, or local-point compatibility. -/
def rawCmp (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp)
    (f : (recB h.toLawsCore).Cusp j w) :
    ((k.at (datW D F.κg j)).Φ.C i).Y.Fn := by
  classical
  exact if hj : InR D j then cmpAt h t k hj w.n i f.1 else 0

theorem rawCmp_in {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp)
    (f : (recB h.toLawsCore).Cusp j w) :
    rawCmp h t k j w i f = cmpAt h t k hj w.n i f.1 := by
  simp only [rawCmp, dif_pos hj]

theorem rawCmp_out {j : ℕ} (hj : ¬ InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp)
    (f : (recB h.toLawsCore).Cusp j w) : rawCmp h t k j w i f = 0 := by
  simp only [rawCmp, dif_neg hj]

#print axioms cusp_out
#print axioms rawCmp_in
#print axioms trRul_add

end FormsBridge
