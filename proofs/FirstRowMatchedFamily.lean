import FirstRowTower

noncomputable section
namespace FirstRowMatchedFamily

open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory.ShFam
open Formalism.L2.Geo (datW datW_N datW_j)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

private theorem datum_of_triple {D : D7} {Q : Par D} {S : Datum Q.H}
    {X : Moduli S Q.l} {j : ℕ}
    (h : (⟨Q.l, S, X⟩ : MD Q.H) = ⟨Q.l, Q.Dw j, Q.Xo j⟩) : S = Q.Dw j :=
  (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1

/-- Preserve all required original row triples and the original base level.
The two largeness conditions are explicit premises; the coefficient field is not replaced. -/
theorem exists_matched_family {D : D7} (Q : Par D) (hp : Q.Pins) (c : ℕ) (hc : 0 < c)
    (hL : LargeFor Q hp.1 c) :
    ∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F ∧ F.κs.l.A = 15 ^ c := by
  let A := ambOf Q hp.1
  have good : ∀ l : Level A.H, l.M = D.host.g 0 * D.host.g 1 → ∀ p : ℕ, p.Prime → l.GoodAt p :=
    fun l h p _ => GlobalTheory.PinNum.goodAt_of_two_primes l (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne h p
  have hM' : Q.l.M' = D.host.g 0 * D.host.g 1 := by
    rw [Level.M', hp.2.1.1, hp.2.1.2, Nat.lcm_one_right]
  obtain ⟨κg, hκg⟩ := (exists_lv_iff A Q.l).2 ⟨good Q.l hp.2.1.1, hM'.symm ▸ hL.1⟩
  rcases κg with ⟨lg, gg, cg, eg, heg, hcg⟩
  change lg = Q.l at hκg
  subst lg
  let κg : Lv A := ⟨Q.l, gg, cg, eg, heg, hcg⟩
  let ls : Level A.H := { Q.l with A := 15 ^ c, A_pos := by positivity }
  obtain ⟨κs, hκs⟩ := (exists_lv_iff A ls).2
    ⟨good ls hp.2.1.1, by change IsLargeFor A (Nat.lcm Q.l.M (15 ^ c)); rw [hp.2.1.1]; exact hL.2⟩
  have hsig : ∀ N i : ℕ, 2 ≤ N → i ≤ N → ∃ S : Sig A N i,
      ∀ j, InR D j → N = D.R.r → i = (D.R.sigW j).1 →
        (⟨Q.l, S.Dw, S.Xo Q.l⟩ : MD Q.H) = ⟨Q.l, Q.Dw j, Q.Xo j⟩ := by
    intro N i hN hi
    by_cases h : ∃ j, InR D j ∧ N = D.R.r ∧ i = (D.R.sigW j).1
    · obtain ⟨j, hj, rfl, rfl⟩ := h
      obtain ⟨S, hS⟩ := FirstRowTower.exact_signature Q hp hj
      refine ⟨S, fun j' hj' _ he => ?_⟩
      have hjlo := hj.1
      have hj'lo := hj'.1
      have : j = j' := by simp only [Ranks.sigW] at he; omega
      subst j'
      exact hS
    · obtain ⟨Dw, h1, h2, _⟩ := exists_datum_tied A hi
      obtain ⟨S, _⟩ := exists_sig A hN Dw h1 h2
        (FirstRowToroidalProbe.system _ A.H Dw (by omega))
      exact ⟨S, fun j hj hn hi => (h ⟨j, hj, hn, hi⟩).elim⟩
  choose sig hsig using hsig
  let F : SrcFam A :=
    { sig := sig
      src := fun N j hN hj κ => (nonempty_src_of_sig _ κ).some
      κg := κg
      κg_M := hp.2.1.1
      κg_A := hp.2.1.2
      κs := κs
      κs_M := by rw [hκs]; exact ⟨rfl, rfl⟩
      κs_A := ⟨c, hc, by rw [hκs]⟩
      dat := fun j hj => by
        have he := hsig (datW D κg j).N (datW D κg j).j (datW D κg j).two_le (datW D κg j).j_le j hj (datW_N D κg j) (datW_j D κg hj.1 hj.2)
        exact (datum_of_triple he).symm ▸ hp.2.2.2 j hj
      cs := Q.c
      eO := Q.eO
      eO_emb := hp.2.2.1
      Us := fun j => (A.nonempty_unfFam _ Q.c
        ((sig _ _ _ _).rank_eq.trans (datW_N D κg j))
        (one_le_two.trans (Formalism.L2.Geo.two_le_r D))).some }
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    exact (hsig (datW D κg j).N (datW D κg j).j (datW D κg j).two_le (datW D κg j).j_le j hj (datW_N D κg j) (datW_j D κg hj.1 hj.2)).symm
  · exact F.cs_le F.κg
  · change κs.l.A = 15 ^ c
    rw [hκs]

/-- For a fixed positive auxiliary exponent, matched-family existence is exactly the two largeness conditions.
This is a criterion, not an unconditional assertion of largeness. -/
theorem matched_family_iff {D : D7} (Q : Par D) (hp : Q.Pins) (c : ℕ) (hc : 0 < c) :
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F ∧ F.κs.l.A = 15 ^ c) ↔
      LargeFor Q hp.1 c := by
  constructor
  · rintro ⟨F, _, hA⟩
    have hg := ((exists_lv_iff _ F.κg.l).1 ⟨F.κg, rfl⟩).2
    have hs := ((exists_lv_iff _ F.κs.l).1 ⟨F.κs, rfl⟩).2
    have hmg : F.κg.l.M' = D.host.g 0 * D.host.g 1 := by
      rw [Level.M', F.κg_M, F.κg_A, Nat.lcm_one_right]
    have hms : F.κs.l.M' = Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ c) := by
      rw [Level.M', F.κs_M.1, F.κg_M, hA]
    exact ⟨hmg ▸ hg, hms ▸ hs⟩
  · exact exists_matched_family Q hp c hc

/-- Without fixing the auxiliary exponent, existence is equivalent to the same two conditions for some positive exponent. -/
theorem some_matched_family_iff {D : D7} (Q : Par D) (hp : Q.Pins) :
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F) ↔
      ∃ c : ℕ, 0 < c ∧ LargeFor Q hp.1 c := by
  constructor
  · rintro ⟨F, ht⟩
    obtain ⟨c, hc, hA⟩ := F.κs_A
    exact ⟨c, hc, (matched_family_iff Q hp c hc).1 ⟨F, ht, hA⟩⟩
  · rintro ⟨c, hc, hL⟩
    obtain ⟨F, ht, _⟩ := exists_matched_family Q hp c hc hL
    exact ⟨F, ht⟩

open Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl

/-- The criterion applies directly to the original arithmetic rows, using their existing LawsJ pins. -/
theorem actual_rows_iff {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
    {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
    (t : RowsT K w Z Wt p0) :
    let Q := t.r.z.core.Q
    let hp := t.r.z.geo.fw.laws.pins
    (∃ F : SrcFam (ambOf Q hp.1), ParTie Q hp.1 F) ↔
      ∃ c : ℕ, 0 < c ∧ LargeFor Q hp.1 c :=
  some_matched_family_iff t.r.z.core.Q t.r.z.geo.fw.laws.pins

#print axioms exists_matched_family
#print axioms matched_family_iff
#print axioms some_matched_family_iff
#print axioms actual_rows_iff
end FirstRowMatchedFamily
