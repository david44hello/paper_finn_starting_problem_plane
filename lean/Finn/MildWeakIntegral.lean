-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakData
public import Finn.MildWeakTriangle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! Apply the triangle lemma directly to the two pairings in Duhamel.
No representative of the evolution family is required to be jointly
measurable as a function of the data and both times. -/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {Q : Window.Projection} {s b : ℝ} {φ g : Flow}

private theorem row_bound {D : ℝ≥0∞} (hD : D < ⊤) (hD' : D ≠ 0)
    {v : Field} (hv : eLpNorm v (ENNReal.ofReal (Real.conjExponent 4)) (dx Ω) ≤ D)
    (U : Flow) (μ : Measure ℝ) :
    (∫⁻ r, ‖pairing Ω (U r) v‖ₑ ∂μ) ≤
      (∫⁻ r, eLpNorm (U r) (ENNReal.ofReal 4) (dx Ω) ∂μ) * D := by
  rw [← lintegral_mul_const' _ _ hD.ne]
  refine lintegral_mono fun r => ?_
  rcases lt_or_eq_of_le (le_top : eLpNorm (U r) (ENNReal.ofReal 4) (dx Ω) ≤ ⊤) with h | h
  · have hu := (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr h
    exact (Window.pairing_le (Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4))
      hu (hv.trans_lt hD)).trans (mul_le_mul_right hv _)
  · rw [h, ENNReal.top_mul hD']
    exact le_top

private theorem integrate {μ : Measure ℝ} [SFinite μ] {U : ℝ → Flow} {c : ℝ → ℝ}
    {C : ℝ≥0∞} (hC : C < ⊤) (hg : Probe Ω (Ioo s b) g)
    (hi : ∀ t ∈ Ioo s b, IntegrableOn (kernel Ω g U t) (Ioo s t) μ)
    (hu : ∀ t ∈ Ioo s b, (∫⁻ r in Ioo s t,
      eLpNorm (U t r) (ENNReal.ofReal 4) (dx Ω) ∂μ) ≤ C)
    (hr : ∀ᵐ r ∂μ.restrict (Ioo s b),
      Response r b (fun t => kernel Ω g U t r) (c r)) :
    IntegrableOn (fun t => ∫ r in Ioo s t, kernel Ω g U t r ∂μ) (Ioo s b) ∧
    (∫ t in Ioo s b, ∫ r in Ioo s t, kernel Ω g U t r ∂μ) =
      ∫ r in Ioo s b, c r ∂μ := by
  obtain ⟨D,hD,hd⟩ := hg.uniform (ENNReal.ofReal (Real.conjExponent 4))
  have hD' : D + 1 < ⊤ := by finiteness
  have H (t : ℝ) (ht : t ∈ Ioo s b) :
      (∫⁻ r in Ioo s t, ‖kernel Ω g U t r‖ₑ ∂μ) ≤ C * (D + 1) :=
    (row_bound hD' (by simp) ((hd t).trans le_self_add) (U t) _).trans
      (mul_le_mul_left (hu t ht) _)
  obtain ⟨ha,he⟩ := triangle (ENNReal.mul_lt_top hC hD') hi H (hr.mono fun _ h => h.1)
  exact ⟨ha, he.trans (integral_congr_ae (hr.mono fun _ h => h.2.2))⟩

/-- Integrating (9) gives the distributional formula for z, retaining
both lift contributions with their respective measures. -/
theorem duhamel (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Smoothing.Projected K T Q) (hl : Laws K T) (hE : Lift E)
    (hp : P.Solution K T E) (hs : s ∈ P.I) (hb : b ∈ P.I) (hsb : s < b)
    (hφ : Test (exterior K P.a) (Ioo s b) φ) :
    let Ω := exterior K P.a
    (∫ t in Ioo s b, pairing Ω (P.z E t) (adj P.h φ t)) =
      (∫ r in Ioo s b, stress Ω (P.F r) (φ r) - pairing Ω (Weak.source P E r) (φ r)) -
      ∫ r in Ioo s b, pairing Ω (P.lam • E) (φ r) ∂P.h.measure := by
  let Ω := exterior K P.a
  let g := adj P.h φ
  let d := kernel Ω g (bulk T E P)
  let e := kernel Ω g (impulse T E P)
  let w := fun t => pairing Ω (initial T E P s t) (g t)
  have hg : Probe Ω (Ioo s b) g :=
    (smooth_of_test hφ).adj (FreeLift.continuous_speed hp.2.2.1)
  have hd (t : ℝ) (ht : t ∈ Ioo s b) :
      IntegrableOn (d t) (Ioo s t) ∧ IntegrableOn (e t) (Ioo s t) P.h.measure ∧
      pairing Ω (P.z E t) (g t) =
        w t + (∫ r in Ioo s t, d t r) + ∫ r in Ioo s t, e t r ∂P.h.measure :=
    hp.2.2.2.2.2.2.2.2 s hs t (Tested.earlier hp.2.2.1 hb ht.2) ht.1 (g t) (hg.slice t)
  obtain ⟨B⟩ := Smoothing.bounds hw hq hid (sub_pos.mpr hsb) (le_refl 4)
  have hZ := hp.2.2.2.2.2.2.2.1
  have hC := ENNReal.mul_lt_top (B.constant_lt_top hE)
    (ENNReal.add_lt_top.mpr ⟨hZ, ENNReal.ofReal_lt_top (r := P.lam)⟩)
  have hu (t : ℝ) (ht : t ∈ Ioo s b) :=
    B.integrated le_rfl hE hp (Tested.earlier hp.2.2.1 hb ht.2)
      (s := s) ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2.le s⟩
  obtain ⟨id',ed⟩ := integrate (U := bulk T E P) hC hg (fun t ht => (hd t ht).1)
    (fun t ht => le_self_add.trans (hu t ht)) (bulk_law hw hq hid hl hE hp hb hφ)
  obtain ⟨ie,ee⟩ := integrate (μ := P.h.measure) (U := impulse T E P)
    (c := fun r => -pairing Ω (P.lam • E) (φ r)) hC hg (fun t ht => (hd t ht).2.1)
    (fun t ht => le_add_self.trans (hu t ht))
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hr => impulse_law hl hE hp hφ hr.2))
  have hi := initial_law hl hE hp hs hsb hφ
  have he := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioo (fun t ht => (hd t ht).2.2)
  refine (integral_congr_ae he).trans ?_
  erw [integral_add (hi.2.1.add id') ie, integral_add hi.2.1 id',
    hi.2.2, ed, ee, integral_neg, zero_add, sub_eq_add_neg]

end Finn.MildWeak
