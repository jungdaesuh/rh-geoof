import FormsBridge
import FullSections
import SpanBridge
import SingleSpan
import ProductionSpan

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.AllWt GlobalTheory.ShFam GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LocM

attribute [local instance] Formalism.BasicNotions.Host.cmStar

namespace FormsAlgebra

section FieldMap

variable {D : D7} {Q : Par D} {hQ : Q.PinHost} {F : SrcFam (ambOf Q hQ)}
  (t : ParTie Q hQ F)

/-- Coefficient-field homomorphism from the arithmetic field into `D.what₂.LL` via the matched
source level. -/
def kL : Q.c.F →+* D.what₂.LL :=
  F.κg.e.symm.toRingHom.comp (IntermediateField.inclusion t.le).toRingHom

/-- Compatibility of `kL` with the fixed complex embedding `D.what₂.embLL`. -/
theorem embLL_kL (x : Q.c.F) : D.what₂.embLL (kL t x) = (x : ℂ) := by
  rw [← F.κg.e_emb (kL t x)]
  change ((F.κg.e (F.κg.e.symm (IntermediateField.inclusion t.le x)) : F.κg.c.F) : ℂ) = (x : ℂ)
  rw [F.κg.e.apply_symm_apply]
  rfl

end FieldMap

section TransportHelpers

private theorem trRul_smul {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {m m' : MD H}
    (e : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    (a : c.F) (f : Rul m.2.2 c) :
    trRul e hle (a • f) = IntermediateField.inclusion hle a • trRul e hle f := by
  cases e
  funext p y
  let : Algebra c.F p.R := GlobalTheory.FieldBC.resAlg hle p.R
  refine (evalAt_smul _ _ a f (y.res hle (fun _ => rfl))).trans ?_
  show _ = (IntermediateField.inclusion hle).toRingHom a • GlobalTheory.FieldBC.rulBC hle f p y
  rw [Algebra.smul_def]
  rfl

private theorem trRul_mul {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {m m' : MD H}
    (e : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    (f g : Rul m.2.2 c) :
    trRul e hle (f * g) = trRul e hle f * trRul e hle g := by
  cases e
  funext p y
  let : Algebra c.F p.R := GlobalTheory.FieldBC.resAlg hle p.R
  exact evalAt_mul _ _ f g (y.res hle (fun _ => rfl))

private theorem trRul_mem_sec {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {m m' : MD H}
    (e : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    {a : (E →+* ℂ) × ℕ → ℕ} {wN : ℕ} {f : Rul m.2.2 c}
    (hf : f ∈ sec m.2.2 c a wN) :
    trRul e hle f ∈ sec m'.2.2 c' a wN := by
  cases e
  exact ((GlobalTheory.FieldBC.rulBC_sec_val_linear E H m.2.1 m.1 m.2.2 c c' hle).1 a wN f hf).1

private theorem linearIndependent_trRul {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {m m' : MD H}
    (e : m = m') {c : Coeff m.1} {c' : Coeff m'.1} (hle : c.F ≤ c'.F)
    {a : (E →+* ℂ) × ℕ → ℕ} {wN n : ℕ} {v : Fin n → Rul m.2.2 c}
    (hsec : ∀ r, v r ∈ sec m.2.2 c a wN) (hi : LinearIndependent c.F v) :
    LinearIndependent c'.F (fun r => trRul e hle (v r)) := by
  cases e
  exact GlobalTheory.CuspFieldChange.linearIndependent_rulBC hle hsec hi

private theorem val_mul {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O]
    {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
    (C : FlagCpt Z e) (a b : Rul Xo c) :
    C.val (a * b) = C.val a * C.val b := by
  let : Algebra c.F C.Y.Fn := (constF e C.Y).toAlgebra
  exact evalAt_mul (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) a b C.y0

private theorem val_smul {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O]
    {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
    (C : FlagCpt Z e) (a : c.F) (g : Rul Xo c) :
    C.val (a • g) = algebraMap F C.Y.Fn (e.symm a) * C.val g := by
  let : Algebra c.F C.Y.Fn := (constF e C.Y).toAlgebra
  exact evalAt_smul (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) a g C.y0

private theorem linearIndependent_coe {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) {n : ℕ} (v : Fin n → S) (hv : LinearIndependent R v) :
    LinearIndependent R (fun a => (v a : M)) :=
  hv.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

private theorem coe_smul_sub {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (a : R) (f : S) : (a • f : S).1 = a • f.1 := rfl

end TransportHelpers

section AlgebraLayer

variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T)

/-- Integral compatibility of `kL` with `T.Q.eO` and `D.what₂.OtoLL`. -/
theorem kL_eO {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
    (x : 𝓞 T.Q.c.F) :
    kL t (x : T.Q.c.F) = D.what₂.OtoLL (T.Q.eO x) := by
  apply D.what₂.embLL.injective
  rw [embLL_kL, h.pins.2.2.1 x]

/-- Graded multiplication on the arithmetic cusp spaces `(recB h.toLawsCore).Cusp`. -/
def mulC (j : ℕ) (w w' : WeightFamilies.Wt D j)
    (f : (recB h.toLawsCore).Cusp j w) (g : (recB h.toLawsCore).Cusp j w') :
    (recB h.toLawsCore).Cusp j (WeightAlgebra.wadd w w') :=
  ⟨f.1 * g.1, by
    by_cases hj : InR D j
    · rw [cutR_eq T.C hj]
      exact h.toLawsCore.mul j hj w w' f.1 (cutR_le T.C j w f.2) g.1 (cutR_le T.C j w' g.2)
    · have hf : f.1 = 0 := congrArg Subtype.val (FormsBridge.cusp_out h hj w f)
      rw [hf, zero_mul]
      exact Submodule.zero_mem _⟩

theorem mulC_val (j : ℕ) (w w' : WeightFamilies.Wt D j)
    (f : (recB h.toLawsCore).Cusp j w) (g : (recB h.toLawsCore).Cusp j w') :
    (mulC h j w w' f g).1 = f.1 * g.1 := rfl

variable {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F)
  {L : CmList (ambOf T.Q h.pins.1)} {jC : JC D}
  (k : Kits F L (cxSt D.what₂.LL) jC ngTrue)

theorem rawCmp_add (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f g : cutR T.C j w) :
    FormsBridge.rawCmp h t k j w i (f + g) =
      FormsBridge.rawCmp h t k j w i f + FormsBridge.rawCmp h t k j w i g := by
  by_cases hj : InR D j
  · rw [FormsBridge.rawCmp_in h t k hj, FormsBridge.rawCmp_in h t k hj,
      FormsBridge.rawCmp_in h t k hj]
    let tf : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1
    let tg : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le g.1
    have htr : (trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le (f.1 + g.1) :
        Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c) = tf + tg :=
      FormsBridge.trRul_add (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1 g.1
    exact (congrFun (congrArg (SpanBridge.normalizedTuple k j w.n) htr) i).trans
      (congrFun (SpanBridge.normalizedTuple_add k j w.n tf tg) i)
  · rw [FormsBridge.rawCmp_out h t k hj, FormsBridge.rawCmp_out h t k hj,
      FormsBridge.rawCmp_out h t k hj, add_zero]

set_option synthInstance.maxHeartbeats 200000 in
theorem rawCmp_smul (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (a : T.Q.c.F) (f : cutR T.C j w) :
    FormsBridge.rawCmp h t k j w i ((a • f : cutR T.C j w)) =
      kL t a • FormsBridge.rawCmp h t k j w i f := by
  by_cases hj : InR D j
  · rw [FormsBridge.rawCmp_in h t k hj, FormsBridge.rawCmp_in h t k hj,
      coe_smul_sub (cutR T.C j w) a f]
    let tf : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1
    let taf : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le (a • f.1)
    let a' : (datW D F.κg j).κ.c.F := IntermediateField.inclusion t.le a
    have htr : taf = a' • tf :=
      trRul_smul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le a f.1
    have hmul :
        taf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2) =
        a' • (tf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)) := by
      rw [htr, smul_mul_assoc]
    have h1 :
        ((k.at (datW D F.κg j)).Φ.C i).val (taf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)) =
        algebraMap D.what₂.LL ((k.at (datW D F.κg j)).Φ.C i).Y.Fn (kL t a) *
          ((k.at (datW D F.κg j)).Φ.C i).val (tf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)) :=
      (congrArg ((k.at (datW D F.κg j)).Φ.C i).val hmul).trans
        (val_smul ((k.at (datW D F.κg j)).Φ.C i) a' _)
    exact h1.trans (Algebra.smul_def (kL t a) _).symm
  · rw [FormsBridge.rawCmp_out h t k hj, FormsBridge.rawCmp_out h t k hj, smul_zero]

private def cmpMapCut (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) :
    cutR T.C j w →ₛₗ[kL t] ((k.at (datW D F.κg j)).Φ.C i).Y.Fn where
  toFun := FormsBridge.rawCmp h t k j w i
  map_add' := rawCmp_add h t k j w i
  map_smul' := rawCmp_smul h t k j w i

/-- Semilinear comparison map on every row and flag component. -/
def cmpMap (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) :
    (recB h.toLawsCore).Cusp j w →ₛₗ[kL t] ((k.at (datW D F.κg j)).Φ.C i).Y.Fn :=
  cmpMapCut h t k j w i

theorem cmpMap_in {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w) :
    cmpMap h t k j w i f = cmpAt h t k hj w.n i f.1 :=
  FormsBridge.rawCmp_in h t k hj w i f

theorem cmpMap_mem (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w) :
    cmpMap h t k j w i f ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
        (wtOfN (datW D F.κg j).N w)) :=
  (FullSections.sections h.toLawsM t k j w i f).1

theorem cmpMap_cusp (j : ℕ) (w : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp) (f : (recB h.toLawsCore).Cusp j w) :
    ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
      ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
        (wtOfN (datW D F.κg j).N w))
      (cmpMap h t k j w i f) ((k.at (datW D F.κg j)).Φ.C i).Ybd :=
  (FullSections.sections h.toLawsM t k j w i f).2

theorem cmpMap_span (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ D.R.m)
    (w : WeightFamilies.Wt D j)
    (s : ∀ i : (F.at (datW D F.κg j)).Comp, ((k.at (datW D F.κg j)).Φ.C i).Y.Fn)
    (hs : ∀ i,
      s i ∈ ((k.at (datW D F.κg j)).Φ.C i).Y.H0
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
          (wtOfN (datW D F.κg j).N w)) ∧
      ((k.at (datW D F.κg j)).Φ.C i).Y.vanishOn
        ((F.at (datW D F.κg j)).Lw L (k.at (datW D F.κg j)).Φ i
          (wtOfN (datW D F.κg j).N w))
        (s i) ((k.at (datW D F.κg j)).Φ.C i).Ybd) :
    s ∈ Submodule.span D.what₂.LL
      (Set.range fun (f : (recB h.toLawsCore).Cusp j w)
        (i : (F.at (datW D F.κg j)).Comp) => cmpMap h t k j w i f) :=
  ProductionSpan.spans h.toLawsM t k j hj₁ hj₂ w s hs

theorem cmpMap_mul (j : ℕ) (w w' : WeightFamilies.Wt D j)
    (i : (F.at (datW D F.κg j)).Comp)
    (f : (recB h.toLawsCore).Cusp j w) (g : (recB h.toLawsCore).Cusp j w') :
    cmpMap h t k j (WeightAlgebra.wadd w w') i (mulC h j w w' f g) =
      cmpMap h t k j w i f * cmpMap h t k j w' i g := by
  by_cases hj : InR D j
  · simp only [cmpMap_in h t k hj, mulC_val]
    have hdiv : (WeightAlgebra.wadd w w').n / 2 = w.n / 2 + w'.n / 2 := by
      obtain ⟨m, hm⟩ := w.n_even
      obtain ⟨m', hm'⟩ := w'.n_even
      show (w.n + w'.n) / 2 = w.n / 2 + w'.n / 2
      omega
    let tf : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1
    let tg : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le g.1
    let tfg : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le (f.1 * g.1)
    have htr : tfg = tf * tg :=
      trRul_mul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le f.1 g.1
    have hprod :
        tfg * (k.at (datW D F.κg j)).key.ρ.val ^ ((WeightAlgebra.wadd w w').n / 2) =
        (tf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)) *
        (tg * (k.at (datW D F.κg j)).key.ρ.val ^ (w'.n / 2)) := by
      rw [htr, hdiv, pow_add]
      exact mul_mul_mul_comm _ _ _ _
    exact (congrArg ((k.at (datW D F.κg j)).Φ.C i).val hprod).trans
      (val_mul ((k.at (datW D F.κg j)).Φ.C i)
        (tf * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2))
        (tg * (k.at (datW D F.κg j)).key.ρ.val ^ (w'.n / 2)))
  · change FormsBridge.rawCmp h t k j (WeightAlgebra.wadd w w') i (mulC h j w w' f g) =
      FormsBridge.rawCmp h t k j w i f * FormsBridge.rawCmp h t k j w' i g
    rw [FormsBridge.rawCmp_out h t k hj, FormsBridge.rawCmp_out h t k hj,
      FormsBridge.rawCmp_out h t k hj, mul_zero]

private theorem cmpMap_indep_cut (j : ℕ) (w : WeightFamilies.Wt D j) {n : ℕ}
    (v : Fin n → cutR T.C j w)
    (hv : LinearIndependent T.Q.c.F v) :
    LinearIndependent D.what₂.LL (fun a i => cmpMap h t k j w i (v a)) := by
  by_cases hj : InR D j
  · have hv1 : LinearIndependent T.Q.c.F (fun a => (v a).1) :=
      linearIndependent_coe (cutR T.C j w) v hv
    have hsec0 : ∀ a, (v a).1 ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n := fun a =>
      cusp_le_sec _ _ _ _ _ (cutR_le T.C j w (v a).2)
    let u : Fin n → Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      fun a => trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le (v a).1
    have hu_ind : LinearIndependent (datW D F.κg j).κ.c.F u :=
      linearIndependent_trRul (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le hsec0 hv1
    have hu_sec : ∀ a, u a ∈ sec (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c (wtA w) w.n :=
      fun a => trRul_mem_sec (t.same j hj) (c := T.Q.c) (c' := F.κg.c) t.le (hsec0 a)
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let g : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      ∑ b : Fin n, (datW D F.κg j).κ.e (c b) • u b
    have hsum_norm : ∀ s : Finset (Fin n),
        SpanBridge.normalizedTuple k j w.n (∑ b ∈ s, (datW D F.κg j).κ.e (c b) • u b) =
          ∑ b ∈ s, c b • SpanBridge.normalizedTuple k j w.n (u b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact SpanBridge.normalizedTuple_zero k j w.n
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx,
          SpanBridge.normalizedTuple_add, ih, SpanBridge.normalizedTuple_smul,
          (datW D F.κg j).κ.e.symm_apply_apply]
    have htu : ∀ b, SpanBridge.normalizedTuple k j w.n (u b) =
        fun i => cmpMap h t k j w i (v b) := fun b =>
      funext fun i => (cmpMap_in h t k hj w i (v b)).symm
    have hg_norm : SpanBridge.normalizedTuple k j w.n g = 0 := by
      rw [hsum_norm]
      simp only [htu]
      exact hc
    have hg_sec : g ∈ sec (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c (wtA w) w.n :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hu_sec b)
    let q : Rul (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c :=
      g * (k.at (datW D F.κg j)).key.ρ.val ^ (w.n / 2)
    have hq_sec : q ∈ GlobalTheory.AllWt.secZ (F.at (datW D F.κg j)).Xo (datW D F.κg j).κ.c
        (exKey (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtA w) w.n) :=
      (k.at (datW D F.κg j)).key.mul_pow_mem hg_sec
    have hex : exKey (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw
        (wtA w) w.n none = 0 := by
      obtain ⟨m, hm⟩ := w.n_even
      have h2m : w.n = 2 * m := by omega
      rw [h2m, exKey_two_mul]
      show (wtOf _ _ 0).2 = 0
      rw [wtOf_snd, mul_zero]
    obtain ⟨f0, -, hf0⟩ :=
      GlobalTheory.ShFam.existsUnique_rule_of_regular _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (k.at (datW D F.κg j)).Φ
        (exKey (F.sig _ _ (datW D F.κg j).two_le (datW D F.κg j).j_le).Dw (wtA w) w.n)
        hex (fun _ => 0) fun i y _ =>
          Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (Submodule.zero_mem _) y
    have hq_val : ∀ i, ((k.at (datW D F.κg j)).Φ.C i).val q = 0 := fun i =>
      congrFun hg_norm i
    have h0_val : ∀ i, ((k.at (datW D F.κg j)).Φ.C i).val 0 = 0 := fun i => by
      have hz := congrFun (SpanBridge.normalizedTuple_zero k j w.n) i
      dsimp only [SpanBridge.normalizedTuple] at hz
      rw [zero_mul] at hz
      exact hz
    have hq0 : q = 0 :=
      (hf0 q ⟨hq_sec, hq_val⟩).trans (hf0 0 ⟨Submodule.zero_mem _, h0_val⟩).symm
    have hg0 : g = 0 := by
      have hcancel := SingleSpan.cancel_unit_power g ((k.at (datW D F.κg j)).key.ρ⁻¹) (w.n / 2)
      rw [inv_inv] at hcancel
      change q * ((k.at (datW D F.κg j)).key.ρ⁻¹).val ^ (w.n / 2) = g at hcancel
      rw [hq0, zero_mul] at hcancel
      exact hcancel.symm
    exact (datW D F.κg j).κ.e.injective
      ((Fintype.linearIndependent_iff.1 hu_ind (fun b => (datW D F.κg j).κ.e (c b)) hg0 a).trans
        (map_zero (datW D F.κg j).κ.e).symm)
  · rw [Fintype.linearIndependent_iff]
    intro _ _ a
    exact False.elim (hv.ne_zero a (FormsBridge.cusp_out h hj w (v a)))

theorem cmpMap_indep (j : ℕ) (w : WeightFamilies.Wt D j) {n : ℕ}
    (v : Fin n → (recB h.toLawsCore).Cusp j w)
    (hv : LinearIndependent T.Q.c.F v) :
    LinearIndependent D.what₂.LL (fun a i => cmpMap h t k j w i (v a)) :=
  cmpMap_indep_cut h t k j w v hv

end AlgebraLayer

#print axioms kL_eO
#print axioms cmpMap_mem
#print axioms cmpMap_cusp
#print axioms cmpMap_span
#print axioms cmpMap_mul
#print axioms cmpMap_indep

end FormsAlgebra
