-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamBuild

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StreamPrimitive

open StreamBuild Vorticity

/-! Centering makes the integral along each horizontal line vanish.
The horizontal primitive of a centered test is therefore again a test. -/

variable {g : Scalar} {ρ : ℝ → ℝ}

/-- Outside the vertical projection of the support, the entire line is zero. -/
theorem tsupport_mean (hg : SmoothTest univ g) :
    tsupport (mean g) ⊆ Prod.snd '' tsupport g := by
  refine closure_minimal ?_ (hg.2.1.image continuous_snd).isClosed
  intro y hy
  by_contra he
  have hz (x : ℝ) : g (x,y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => he ⟨(x,y), h, rfl⟩
  exact hy (by simp [mean, hz])

theorem compact_mean (hg : SmoothTest univ g) : HasCompactSupport (mean g) :=
  (hg.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (tsupport_mean hg)

theorem mean_restrict {s : Set ℝ} (hs : Prod.fst '' tsupport g ⊆ s) :
    mean g = fun y => ∫ x in s, g (x,y) := by
  funext y
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hs ⟨(x,y), h, rfl⟩)).symm

theorem smooth_mean (hg : SmoothTest univ g) : ContDiff ℝ ∞ (mean g) := by
  have hk := hg.2.1.image continuous_fst
  rw [mean_restrict (g := g) Subset.rfl]
  apply ContDiff.parametric_integral hk Subset.rfl hk.measure_lt_top.ne
  exact hg.1.comp (contDiff_snd.prodMk contDiff_fst)

/-- Vertical differentiation commutes with horizontal integration. Both
integrands can be restricted to the same compact set, independently of y. -/
theorem mean_Dx (hg : SmoothTest univ g) :
    ∀ y, HasDerivAt (mean g) (mean (Dx 1 g) y) y := by
  intro y
  have hk := hg.2.1.image continuous_fst
  have hs : tsupport (Dx 1 g) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ (axis 1)
  have hc : ContDiff ℝ 1 (fun p : Plane => g (p.2,p.1)) :=
    (hg.1.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst)
  have hd := hasFDerivAt_integral_of_contDiffOn (f := fun y x => g (x,y)) (𝕜 := ℝ)
    (μ := volume) (univ_mem (α := ℝ) (f := 𝓝 y)) hk hk.measure_lt_top.ne Subset.rfl
    hc.contDiffOn
  have he (x : ℝ) : fderiv ℝ (fun t => g (x,t)) y =
      (fderiv ℝ g (x,y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (((hg.1.differentiable (by simp)) (x,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
  have hD : Continuous (fun x => fderiv ℝ (fun t => g (x,t)) y) := by
    simp_rw [he]
    exact ((hg.1.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  rw [mean_restrict (g := g) Subset.rfl, mean_restrict (image_mono hs)]
  have h := hd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply (hD.continuousOn.integrableOn_compact hk)] at h
  simpa only [he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    Dx, axis, one_ne_zero, ite_false] using h

theorem integrable_slice (hg : SmoothTest univ g) (y : ℝ) :
    Integrable (fun x => g (x,y)) := by
  have hc : Continuous (fun x => g (x,y)) :=
    hg.1.continuous.comp (continuous_id.prodMk continuous_const)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hg.2.1.image continuous_fst)
  exact fun x hx => ⟨(x,y), subset_tsupport g hx, rfl⟩

theorem centered_test (hρ : Weight ρ) (hg : SmoothTest univ g) :
    SmoothTest univ (centered ρ g) := by
  refine ⟨hg.1.sub ((hρ.smooth.comp contDiff_fst).mul ((smooth_mean hg).comp contDiff_snd)),
    hg.2.1.sub ?_, subset_univ _⟩
  apply HasCompactSupport.of_support_subset_isCompact (hρ.compact.prod (compact_mean hg))
  intro p hp
  change ρ p.1 * mean g p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem mean_centered (hρ : Weight ρ) (hg : SmoothTest univ g) :
    mean (centered ρ g) = 0 := by
  funext y
  have hi := hρ.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) hρ.compact
  change (∫ x, g (x,y) - ρ x * mean g y) = 0
  rw [integral_sub (integrable_slice hg y) (hi.mul_const _), integral_mul_const,
    hρ.mass, one_mul]
  exact sub_self _

/-- Integrate a load from a common lower limit along each horizontal line. -/
def horizontalPrimitive (a : ℝ) (g : Scalar) (p : Plane) : ℝ :=
  ∫ x in a..p.1, g (x,p.2)

/-- Reparametrization on the fixed unit interval also covers x ≤ a. -/
theorem smooth_horizontalPrimitive (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (horizontalPrimitive a g) := by
  have he : horizontalPrimitive a g = fun p : Plane =>
      ∫ t in Ioc (0 : ℝ) 1, (p.1 - a) • g (a + (p.1 - a) * t,p.2) := by
    funext p
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_smul]
    simpa only [horizontalPrimitive, mul_zero, add_zero, mul_one,
      show a + (p.1 - a) = p.1 by abel] using
      (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
        (fun x => g (x,p.2)) (p.1 - a) a).symm
  rw [he]
  apply ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by finiteness)
  change ContDiff ℝ ∞ (fun q : Plane × ℝ =>
    (q.1.1 - a) • g (a + (q.1.1 - a) * q.2,q.1.2))
  have hc : ContDiff ℝ ∞ (fun q : Plane × ℝ => (a + (q.1.1 - a) * q.2,q.1.2)) := by
    fun_prop
  exact (contDiff_fst.fst.sub contDiff_const).smul (hg.comp hc)

theorem Dx_horizontalPrimitive (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    Dx 0 (horizontalPrimitive a g) = g := by
  funext ⟨x,y⟩
  have hd := ((smooth_horizontalPrimitive hg a).differentiable (by simp) (x,y)).hasFDerivAt
  have hx := hd.comp_hasDerivAt_of_eq x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) rfl
  have hc : Continuous (fun t => g (t,y)) :=
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  exact hx.unique (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)

/-- The primitive vanishes before the support and, by cancellation, after it. -/
theorem tsupport_horizontalPrimitive (hg : SmoothTest univ g) (hm : mean g = 0)
    {a b : ℝ} (hs : Prod.fst '' tsupport g ⊆ Ioc a b) :
    tsupport (horizontalPrimitive a g) ⊆ Icc a b ×ˢ (Prod.snd '' tsupport g) := by
  refine closure_minimal ?_ (isClosed_Icc.prod (hg.2.1.image continuous_snd).isClosed)
  rintro ⟨x,y⟩ hp
  change (∫ t in a..x, g (t,y)) ≠ 0 at hp
  have hax : a ≤ x := by
    by_contra! hx
    apply hp
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le, neg_eq_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact image_eq_zero_of_notMem_tsupport fun h => ht.2.not_gt (hs ⟨(t,y), h, rfl⟩).1
  have hxb : x ≤ b := by
    by_contra! hx
    apply hp
    rw [intervalIntegral.integral_of_le hax]
    have he := mean_restrict (g := g) (hs.trans (Ioc_subset_Ioc_right hx.le))
    exact (congrFun he y).symm.trans (congrFun hm y)
  refine ⟨⟨hax, hxb⟩, ?_⟩
  by_contra hy
  have hz (t : ℝ) : g (t,y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy ⟨(t,y), h, rfl⟩
  exact hp (by simp [hz])

/-- Choose a common lower limit strictly to the left of the support. -/
theorem exists_primitive (hg : SmoothTest univ g) (hm : mean g = 0) :
    ∃ G, SmoothTest univ G ∧ Dx 0 G = g := by
  have hk := hg.2.1.image continuous_fst
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨b, hb⟩ := hk.bddAbove
  obtain ⟨a, ha⟩ := exists_lt l
  have hs : Prod.fst '' tsupport g ⊆ Ioc a b :=
    fun _ hx => ⟨ha.trans_le (hl hx), hb hx⟩
  refine ⟨horizontalPrimitive a g, ⟨smooth_horizontalPrimitive hg.1 a, ?_, subset_univ _⟩,
    Dx_horizontalPrimitive hg.1 a⟩
  exact (isCompact_Icc.prod (hg.2.1.image continuous_snd)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_horizontalPrimitive hg hm hs)

theorem testPrimitive : TestPrimitive := by
  intro ρ hρ g hg
  exact exists_primitive (centered_test hρ hg) (mean_centered hρ hg)

end Finn.StreamPrimitive
