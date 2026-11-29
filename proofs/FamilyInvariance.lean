import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.LargeFor
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ToShimXEqShimXOfPkg

noncomputable section

namespace GlobalTheory.ShFam.FamOver

open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar

variable {D : D7} {Q : KitClass D} {T : Top D} {h : LawsP T} {c : ℕ}
    (Φ : FamOver Q T h c)

/-- The underlying Shimura object depends only on rank, signature index and level. -/
theorem toShimX_eq_parameters (w : Dat D (GlobalTheory.ShFam.Lv
    (ambOf T.Q h.pins.1))) (hw : w.Indef) :
    toShimX (Φ.fam.U w) hw (Φ.fam.levPr w.κ) (Φ.fam.levPr_prime w.κ) =
      shimXAt (cutSt _) (resSt _) Φ.k w.N w.j w.two_le w.j_le w.κ hw := rfl

private theorem parameters_congr {N j N' j' : ℕ}
    (hN : 2 ≤ N) (hj : j ≤ N) (hN' : 2 ≤ N') (hj' : j' ≤ N')
    (κ κ' : GlobalTheory.ShFam.Lv (ambOf T.Q h.pins.1))
    (hi : 1 ≤ j ∧ j < N) (hi' : 1 ≤ j' ∧ j' < N')
    (eN : N = N') (ej : j = j') (eκ : κ = κ') :
    shimXAt (cutSt _) (resSt _) Φ.k N j hN hj κ hi =
      shimXAt (cutSt _) (resSt _) Φ.k N' j' hN' hj' κ' hi' := by
  cases eN
  cases ej
  cases eκ
  rfl

theorem isoInv : IsoInv Φ.fam := by
  intro w w' hS hκ hj hw hw'
  rw [toShimX_eq_parameters Φ w hw, toShimX_eq_parameters Φ w' hw']
  exact parameters_congr Φ w.two_le w.j_le w'.two_le w'.j_le w.κ w'.κ hw hw'
    (IsoSp.rank_eq hS) hj hκ

theorem levInTie : LevInTie Φ.fam (fun κ M => κ.inK M) := by
  intro w M
  exact (Φ.k w.N w.j w.two_le w.j_le w.κ).levIn M

end GlobalTheory.ShFam.FamOver

end
