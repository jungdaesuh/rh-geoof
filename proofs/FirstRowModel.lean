import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.NotLamAreShift
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.CmHostRootComplexEqPmSqrt

noncomputable section
namespace FirstRowModel

open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar

/-- Extend the prescribed moduli scheme to all levels, keeping its value at the prescribed level. -/
def extendLevel {D : D7} (Q : Par D) {j : ℕ} (hpq : 1 ≤ (Q.Dw j).p + (Q.Dw j).q) :
    ∀ l : Level Q.H, Moduli (Q.Dw j) l := by
  classical
  exact Function.update (fun l => (GlobalTheory.Moduli.moduli_scheme_exists _ Q.H (Q.Dw j) l hpq).some)
    Q.l (Q.Xo j)

@[simp] theorem extendLevel_self {D : D7} (Q : Par D) {j : ℕ} (hpq : 1 ≤ (Q.Dw j).p + (Q.Dw j).q) :
    extendLevel Q hpq Q.l = Q.Xo j := by classical simp [extendLevel]

variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0)

/-- Actual rows already satisfy the level prerequisite for integral descent. -/
theorem base_level : t.r.z.core.Q.l.A = 1 := t.r.z.geo.fw.laws.pins.2.1.2

/-- A compatible system of local models admits a descending global integral model at the original input's exact first row. -/
theorem model_system :
    let Q := t.r.z.core.Q
    ∃ (X : ∀ l : Level Q.H, Moduli (Q.Dw 1) l) (s : Sys X),
      X Q.l = Q.Xo 1 ∧ N6 s.Y ∧
      ∃ M : Model (X Q.l) Q.c (algebraMap (𝓞 Q.c.F) Q.c.F), M.Descends := by
  dsimp only
  let Q := t.r.z.core.Q
  have hr : InR (w.D Z) 1 := ⟨le_rfl, one_le_two.trans (w.D Z).R.two_le_m⟩
  have hd := t.r.z.geo.fw.laws.pins.2.2.2 1 hr
  have hsig := Formalism.L2.Geo.sigW_sum (w.D Z) hr.1 hr.2
  have htwo := Formalism.L2.Geo.two_le_r (w.D Z)
  have hpq : 1 ≤ (Q.Dw 1).p + (Q.Dw 1).q := by
    rw [hd.1, hd.2.1]
    exact hsig.ge.trans' (one_le_two.trans htwo)
  let X := extendLevel Q hpq
  obtain ⟨Y, hs, h6⟩ := GlobalTheory.T.compactifiedModuli_partOne.2 _ Q.H (Q.Dw 1) hpq X
  let s : Sys X := ⟨Y, hs⟩
  have hg : ∀ p : ℕ, p.Prime → Q.l.GoodAt p := fun p _ =>
    GlobalTheory.PinNum.goodAt_of_two_primes Q.l ((w.D Z).host.g_prime 0) ((w.D Z).host.g_prime 1)
      (w.D Z).host.g_ne t.r.z.geo.fw.laws.pins.2.1.1 p
  obtain ⟨M, hm, _⟩ := h6 Q.l Q.c hg (base_level t)
  exact ⟨X, s, extendLevel_self Q hpq, h6, M, hm⟩

/-- The global model lives on the actual original moduli object, including its original coefficient ring. -/
theorem original_integral_model :
    let Q := t.r.z.core.Q
    ∃ M : Model (Q.Xo 1) Q.c (algebraMap (𝓞 Q.c.F) Q.c.F), M.Descends := by
  obtain ⟨X, _, hx, _, M, hm⟩ := model_system t
  dsimp only
  rw [← hx]
  exact ⟨M, hm⟩

#print axioms base_level
#print axioms model_system
#print axioms original_integral_model
end FirstRowModel
