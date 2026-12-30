-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest MildWeak

/-! Superposition for an arbitrary atomless subprobability on positive
times. There is no time density in this argument. -/

variable {Ω : Set Plane} {h : Speed} {e g : Field} {U : ℝ → Flow} {D : ℝ → Stress}
  {s t k : ℝ} {μ : Measure ℝ}

namespace Kernel

variable (hu : Kernel Ω h e U D) (he : MemLp e 2 (dx Ω))

include hu he in
theorem pair_bound (hg : MemLp g 2 (dx Ω)) (r t : ℝ) :
    ‖pairing Ω (U r t) g‖ ≤ (eLpNorm e 2 (dx Ω)).toReal * (eLpNorm g 2 (dx Ω)).toReal := by
  have hr := hu.mem r t he
  have hq : pairing Ω (U r t) g = inner ℝ (hr.toLp _) (hg.toLp _) := by
    rw [pairing,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp,hg.coeFn_toLp] with y hy hy'
    rw [hy,hy']
  rw [hq]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono he.eLpNorm_lt_top.ne (hu.bound r t)) ENNReal.toReal_nonneg

include hu in
theorem continuous_pair (hg : MemLp g 2 (dx Ω)) {r : ℝ} (hr : r ≠ t) :
    ContinuousAt (fun x => pairing Ω (U r x) g) t := by
  rcases hr.lt_or_gt with hrt|htr
  · exact (hu.weak r g hg).continuousAt (isOpen_Ioi.mem_nhds hrt)
  · apply (continuousAt_const (y := pairing Ω 0 g)).congr
    filter_upwards [gt_mem_nhds htr] with x hx
    rw [hu.causal r x hx.le]

include hu in
theorem response_zero (hs : ∀ᵐ r ∂μ, s ≤ r) (ht : t ≤ s) : response μ U t = 0 := by
  funext y
  exact (integral_congr_ae (hs.mono fun r hr =>
    show U r t y = (0 : Vec) by rw [hu.causal _ _ (ht.trans hr)]; rfl)).trans (integral_zero _ _)

variable [IsFiniteMeasure μ] (hμ : μ univ ≤ 1)

include hu he hμ in
theorem pairing_response (hg : MemLp g 2 (dx Ω)) (t : ℝ) :
    Integrable (fun r => pairing Ω (U r t) g) μ ∧
      pairing Ω (response μ U t) g = ∫ r, pairing Ω (U r t) g ∂μ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact mean_pair (slice_meas hu.joint t) (hu.slice_fin he hμ t) hg

include hu he hμ in
theorem regular [NullSingletonClass μ] (hp : ∀ᵐ r ∂μ, 0 ≤ r) :
    Regular Ω (response μ U) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨fun _ ht => hu.response_zero hp ht, (avg_meas (μ := μ) hu.joint).aestronglyMeasurable,
    ⟨fun t _ => hu.response_mem he hμ t, ?_⟩, fun t =>
      avg_sol (slice_meas hu.joint t) (hu.slice_fin he hμ t) (ae_of_all _ fun r => hu.sol r t),
    fun _ hk => hu.energy he hμ hk⟩
  intro g hg
  change ContinuousOn (fun t => pairing Ω (response μ U t) g) _
  simp_rw [fun t => (hu.pairing_response he hμ hg t).2]
  refine Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t => ?_)
  refine continuousAt_of_dominated (bound := fun _ =>
    (eLpNorm e 2 (dx Ω)).toReal * (eLpNorm g 2 (dx Ω)).toReal)
    (Eventually.of_forall fun x => (hu.pairing_response he hμ hg x).1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun r => hu.pair_bound he hg r x)
    (integrable_const _) ?_
  exact (μ.ae_ne t).mono fun _ hr => hu.continuous_pair hg hr

omit [IsFiniteMeasure μ] in
include hu he hμ in
theorem full_mass (k : ℝ) :
    mass (μ.prod (cylinder Ω k)) (Function.uncurry (row U)) < ⊤ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact ((mass_prod_le hu.joint (fun r => hu.cylinder_mass he r k)).trans
    (mul_le_of_le_one_right' hμ)).trans_lt (ENNReal.mul_lt_top (mass_fin he) ENNReal.ofReal_lt_top)

theorem on_cylinder {f : ℝ × Plane → ℝ} {c : ℝ}
    (hs : ∀ p, p.1 ∉ Ioo 0 k → f p = 0)
    (hi : Integrable f (cylinder Ω k)) (heq : (∫ p, f p ∂cylinder Ω k) = c) :
    Work Ω f c := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let S : Set (ℝ × Plane) := Ioo 0 k ×ˢ univ
  have hm : (volume.prod (dx Ω)).restrict S = cylinder Ω k := by
    rw [show S = _ from rfl, ← Measure.prod_restrict, Measure.restrict_univ]
  have hS : Function.support f ⊆ S := fun p hp => ⟨by_contra fun h => hp (hs p h),mem_univ _⟩
  refine ⟨(integrableOn_iff_integrable_of_support_subset hS).mp ?_, ?_⟩
  · rwa [IntegrableOn,hm]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun p hp => hs p (fun h => hp ⟨h,mem_univ _⟩)),hm,heq]

include hu he hμ in
/-- The integrated response has exactly the tested measure forcing.
Fubini is applied on a bounded time cylinder enclosing the test. -/
theorem work (hc : Continuous h) (hp : ∀ᵐ r ∂μ, 0 ≤ r)
    (φ : Flow) (hφ : Test Ω (Ioi 0) φ) :
    Work Ω (density h (response μ U) 0 0 φ) (jump Ω μ e φ) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  obtain ⟨b,hb,ht⟩ := window_pos hφ
  have hq := (smooth_of_test ht).adj hc
  have hg : MemLp (Function.uncurry (adj h φ)) 2 (cylinder Ω b) := by
    rw [EnergyTest.cylinder, dx, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hq.cont.memLp_of_hasCompactSupport hq.compact).restrict _
  have hu' := avg_mem hμ hu.joint (hu.full_mass he hμ b)
  have hd : density h (response μ U) 0 0 φ = fun p =>
      inner ℝ (avg μ (row U) p) (Function.uncurry (adj h φ) p) := by
    funext p
    simp [density, pair]
    rfl
  rw [hd]
  apply on_cylinder (k := b)
  · intro p ht'
    change inner ℝ _ (adj h φ p.1 p.2) = 0
    rw [hq.zero ht', Pi.zero_apply, inner_zero_right]
  · exact (hu'.norm.integrable_mul hg.norm).mono'
      (hu'.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  · rw [(mean_pair hu.joint (hu.full_mass he hμ b) hg).2, jump, ← integral_neg]
    exact integral_congr_ae (hp.mono fun r hr => hu.initial r hr b hb φ ht)

end Kernel
end Finn.LiftMild
